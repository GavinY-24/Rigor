use rigor_front::protocol::{Command, Machine};
use rigor_front::{compile, compile_with};
use rigor_runtime::{verify_bundle, VerifyOptions};
use rigor_spec::{Policy, VerifyVerdict};

fn verify_ok(src: &str) -> rigor_front::CompiledModule {
    let m = compile(src).unwrap_or_else(|e| panic!("compile failed: {e}"));
    let receipt = verify_bundle(
        &m.bundle_bytes,
        None,
        &Policy::constructive(),
        &VerifyOptions::default(),
        None,
    );
    assert!(
        receipt.verdict.is_verified(),
        "expected verified, got {:?}: {:?}",
        receipt.verdict,
        receipt
            .roots
            .iter()
            .map(|r| &r.diagnostic)
            .collect::<Vec<_>>()
    );
    m
}

#[test]
fn exact_and_solve_poly() {
    verify_ok(
        r#"
module Demo
theorem add_zero_r (given n : Nat) : n + 0 = n := by
  exact Nat.add_zero n
theorem add_comm2 (given a b : Nat) : a + b = b + a := by
  solve poly
theorem square_id (given x : Nat) : (x + 1) * (x + 1) = x * x + (x + x) + 1 := by
  solve poly
"#,
    );
}

#[test]
fn solve_rational_ring() {
    verify_ok(
        r#"
module Demo
theorem rat_add_comm (given x y : Rat) : Rat.eqv (x + y) (y + x) := by
  solve rat
theorem rat_half_lt_one : Rat.lt ((Rat.ofNat 1) / (Rat.ofNat 2)) (Rat.ofNat 1) := by
  solve rat
theorem z_distrib (given x y z : Z) : Z.eqv (x * (y + z)) ((x * y) + (x * z)) := by
  solve z
"#,
    );
}

#[test]
fn induction_nat() {
    verify_ok(
        r#"
module Demo
theorem zero_add (given n : Nat) : 0 + n = n := by
  induction n
  case zero
    trivial
  case succ
    trivial
"#,
    );
}

#[test]
fn farkas_surface() {
    verify_ok(
        r#"
module Demo
theorem farkas_ex (given x y : Nat) (assuming h1 : 2 <= x) (assuming h2 : 2 <= x + y) : 4 <= x + (x + y) := by
  solve farkas 1 1
"#,
    );
}

#[test]
fn sat_surface() {
    verify_ok(
        r#"
module Demo
theorem sat_ex (given v0 v1 : Bool) : ((v0 && v1) && !v0) = Bool.false := by
  solve sat
"#,
    );
}

#[test]
fn rewrite_surface() {
    verify_ok(
        r#"
module Demo
theorem rw_ex (given a b : Nat) (assuming h : a = b) : a + 0 = b := by
  rewrite h
  exact Nat.add_zero b
"#,
    );
}

#[test]
fn strict_division_obligations() {
    // Literal denominator: no obligation.
    verify_ok(
        r#"
module Demo
theorem div_lit (given n : Nat) : n / 2 = n / 2 := by
  trivial
"#,
    );
    // Non-literal denominator: an obligation goal appears; ignoring it fails.
    let bad = compile(
        r#"
module Demo
theorem div_bad (given n : Nat) : n / n = n / n := by
  trivial
"#,
    );
    assert!(
        bad.is_err(),
        "expected unresolved denominator obligation, got Ok"
    );
    let msg = bad.err().unwrap();
    assert!(
        msg.contains("denominator_nonzero"),
        "unexpected error: {msg}"
    );
    // Discharging the obligation from a hypothesis works.
    verify_ok(
        r#"
module Demo
theorem div_ok (given n : Nat) (assuming h : n != 0) : n / n = n / n := by
  case denominator_nonzero
    exact h
  case denominator_nonzero
    exact h
  case main
    trivial
"#,
    );
}

#[test]
fn have_and_calc() {
    verify_ok(
        r#"
module Demo
theorem have_ex (given a b : Nat) (assuming h : a = b) : a + 0 = b + 0 := by
  have h2 : a + 0 = a := Nat.add_zero a
  calc
    a + 0 = a := h2
    _ = b := h
    _ = b + 0 := Eq.symm Nat (b + 0) b (Nat.add_zero b)
"#,
    );
}

#[test]
fn defs_and_challenge_match() {
    let src = r#"
module Demo2
def double (given n : Nat) : Nat := n + n
theorem double_zero : double 0 = 0 := by
  trivial
challenge main := double_zero
"#;
    let m = compile_with(src, "constructive").expect("compile");
    assert_eq!(m.challenges.len(), 1);
    let receipt = verify_bundle(
        &m.bundle_bytes,
        Some(&m.challenges[0]),
        &Policy::constructive(),
        &VerifyOptions::default(),
        None,
    );
    assert_eq!(
        receipt.verdict,
        VerifyVerdict::VerifiedMatched,
        "roots: {:?}",
        receipt.roots
    );
}

#[test]
fn inductive_surface() {
    verify_ok(
        r#"
module Demo
inductive Pair2 : Type :=
  | mk (given a : Nat) (given b : Nat) : Pair2
def getA (given p : Pair2) : Nat := p.a
theorem getA_ex : getA (Pair2.mk 3 4) = 3 := by
  trivial
inductive SVec : Nat -> Type :=
  | nil : SVec 0
  | cons (given n : Nat) (given x : Nat) (given t : SVec n) : SVec (n + 1)
theorem svec_ok (given n : Nat) (given v : SVec n) : True := by
  induction v
  case nil
    trivial
  case cons
    trivial
"#,
    );
}

#[test]
fn protocol_open_apply_seal() {
    let mut machine = Machine::new();
    let r = machine.execute(Command::Open {
        source: r#"
theorem zero_add (given n : Nat) : 0 + n = n := by
  trivial
"#
        .to_string(),
    });
    assert!(r.ok, "open failed: {}", r.message);
    // The dummy tactic in the source is not run by OPEN; the state is fresh.
    let r = machine.execute(Command::Inspect);
    assert!(r.ok);
    assert_eq!(r.goals.len(), 1);
    let id1 = r.state_id.clone();
    let r = machine.execute(Command::Apply {
        tactic: "induction n".into(),
    });
    assert!(r.ok, "induction failed: {}", r.message);
    assert_ne!(id1, r.state_id, "state ids must be immutable snapshots");
    let r = machine.execute(Command::Apply {
        tactic: "trivial".into(),
    });
    assert!(r.ok, "trivial zero failed: {}", r.message);
    let r = machine.execute(Command::Apply {
        tactic: "trivial".into(),
    });
    assert!(r.ok, "trivial succ failed: {}", r.message);
    let r = machine.execute(Command::Seal);
    assert!(r.ok, "seal failed: {}", r.message);
    let sealed = r.sealed.expect("sealed bundle");
    let receipt = verify_bundle(
        &sealed.bundle_bytes,
        None,
        &Policy::constructive(),
        &VerifyOptions::default(),
        None,
    );
    assert!(
        receipt.verdict.is_verified(),
        "sealed bundle must verify: {:?}",
        receipt.roots
    );
}

#[test]
fn rational_solver_edge_regressions() {
    verify_ok(
        r#"
module Demo
def half : Rat := (Rat.ofNat 1) / (Rat.ofNat 2)
theorem wide_order : Rat.lt Rat.zero (Rat.ofNat 100000) := by
  solve rat
theorem inv_unreduced : Rat.eqv (Rat.inv (Rat.mk (Z.ofNat 2) 4)) (Rat.ofNat 2) := by
  solve rat
theorem inv_unreduced_order : Rat.lt (Rat.inv (Rat.mk (Z.ofNat 2) 4)) (Rat.ofNat 3) := by
  solve rat
theorem succ_same (given n : Nat) : Rat.eqv (Rat.ofNat (Nat.succ n)) (Rat.ofNat (Nat.succ n)) := by
  solve rat
theorem named_closed : Rat.lt half (Rat.ofNat 1) := by
  solve rat
theorem named_eq : Rat.eqv (half + half) (Rat.ofNat 1) := by
  solve rat
theorem open_le_add_one (given x : Rat) : Rat.le x (x + Rat.one) := by
  solve rat
theorem opaque_abs_div_add_zero (given x y : Rat) : Rat.eqv (Rat.abs (Rat.div x y) + Rat.zero) (Rat.abs (Rat.div x y)) := by
  solve rat
theorem square_nonneg (given x : Rat) : Rat.le Rat.zero (x * x) := by
  solve rat
theorem noncanonical_zero_square_nonneg (given x : Rat) : Rat.le ((Rat.ofNat 0) / (Rat.ofNat 2)) (x * x) := by
  solve rat
theorem neg_square_nonneg (given x : Rat) : Rat.le Rat.zero ((Rat.neg x) * (Rat.neg x)) := by
  solve rat
theorem sum_square_nonneg (given x y : Rat) : Rat.le Rat.zero ((x + y) * (x + y)) := by
  solve rat
theorem sub_square_nonneg (given x y : Rat) : Rat.le Rat.zero ((x - y) * (x - y)) := by
  solve rat
theorem abs_square_nonneg (given x : Rat) : Rat.le Rat.zero ((Rat.abs x) * (Rat.abs x)) := by
  solve rat
theorem nat_add_cancel_right_ex (given a b c : Nat) (assuming h : (a + c) = (b + c)) : a = b := by
  exact Nat.add_cancel_right a b c h
theorem nat_add_le_cancel_right_ex (given a b c : Nat) (assuming h : Nat.le (a + c) (b + c)) : Nat.le a b := by
  exact Nat.add_le_cancel_right a b c h
theorem z_abs_neg (given x : Z) : Z.abs (Z.neg x) = Z.abs x := by
  exact Z.abs_neg x
theorem rat_abs_neg (given x : Rat) : Rat.eqv (Rat.abs (Rat.neg x)) (Rat.abs x) := by
  exact Rat.abs_neg x
theorem symbolic_div_is_mul_inv (given x y : Rat) : Rat.eqv (Rat.div x y) (x * Rat.inv y) := by
  solve rat
theorem shadowed_order_binder (given __nle_m : Nat) : Rat.le (Rat.ofNat __nle_m) (Rat.ofNat (__nle_m + 1)) := by
  solve rat
theorem div_nonzero_setoid (given x : Rat) (assuming h : (Rat.eqv x Rat.zero) -> False) : Rat.eqv ((Rat.ofNat 1) / x) ((Rat.ofNat 1) / x) := by
  case denominator_nonzero
    exact h
  case denominator_nonzero
    exact h
  case main
    solve rat
"#,
    );
}

#[test]
fn shared_definitions_and_cross_product_bounds() {
    let mut lines = vec!["module Demo".to_string(), "def a0 : Nat := 1".to_string()];
    for i in 1..=24 {
        lines.push(format!("def a{i} : Nat := a{} + a{}", i - 1, i - 1));
    }
    lines.push(
        "theorem shared_same : Rat.eqv (Rat.ofNat a24) (Rat.ofNat a24) := by
  solve rat"
            .to_string(),
    );
    verify_ok(&lines.join(
        "
",
    ));

    let mut factor = "x".to_string();
    for _ in 1..15 {
        factor = format!("({factor} * x)");
    }
    let src = format!(
        "module Demo
theorem cross_too_large (given x : Z) : Rat.eqv (Rat.mk {factor} 1) Rat.one := by
  solve rat
"
    );
    let err = match compile(&src) {
        Ok(_) => panic!("oversized rational cross product unexpectedly succeeded"),
        Err(err) => err,
    };
    assert!(
        err.contains("cross-product expansion is too large"),
        "unexpected error: {err}"
    );

    let mut factor = "x".to_string();
    for _ in 1..25 {
        factor = format!("({factor} * x)");
    }
    let src = format!(
        "module Demo
theorem abs_oversized (given x : Z) : Rat.eqv (Rat.abs (Rat.mk {factor} 1) + Rat.zero) (Rat.abs (Rat.mk {factor} 1)) := by
  solve rat
"
    );
    let err = match compile(&src) {
        Ok(_) => panic!("oversized absolute-value expansion unexpectedly succeeded"),
        Err(err) => err,
    };
    assert!(
        err.contains("raw product expansion is too large"),
        "unexpected error: {err}"
    );

    let src = format!(
        "module Demo
theorem inv_oversized (given x : Z) : Rat.eqv (Rat.inv (Rat.mk {factor} 1) + Rat.zero) (Rat.inv (Rat.mk {factor} 1)) := by
  solve rat
"
    );
    let err = match compile(&src) {
        Ok(_) => panic!("oversized reciprocal expansion unexpectedly succeeded"),
        Err(err) => err,
    };
    assert!(
        err.contains("raw product expansion is too large"),
        "unexpected error: {err}"
    );
}

#[test]
fn symbolic_order_normal_form_is_bounded() {
    let binders = (0..24)
        .map(|i| format!("(given x{i} : Nat)"))
        .collect::<Vec<_>>()
        .join(" ");
    let mut factor = "(x0 + x1)".to_string();
    for i in (2..24).step_by(2) {
        factor = format!("({factor} * (x{i} + x{}))", i + 1);
    }
    let src = format!(
        "module Demo
theorem normal_form_blowup {binders} : Rat.le (Rat.ofNat {factor}) (Rat.ofNat ({factor} + 1)) := by
  solve rat
"
    );
    let err = match compile(&src) {
        Ok(_) => panic!("exponential polynomial normal form unexpectedly succeeded"),
        Err(err) => err,
    };
    assert!(
        err.contains("polynomial normal form exceeds expansion limit"),
        "unexpected error: {err}"
    );
}

#[test]
fn integer_product_chain_scaling() {
    let mut factor = "x".to_string();
    for _ in 1..24 {
        factor = format!("({factor} * x)");
    }
    let src = format!(
        "module Demo
theorem pow_same (given x : Z) : Z.eqv {factor} {factor} := by
  solve z
"
    );
    verify_ok(&src);

    let mut right = "x".to_string();
    for _ in 1..24 {
        right = format!("(x * {right})");
    }
    let src = format!(
        "module Demo
theorem pow_reassociated (given x : Z) : Z.eqv {factor} {right} := by
  solve z
"
    );
    let err = match compile(&src) {
        Ok(_) => panic!("oversized raw expansion unexpectedly succeeded"),
        Err(err) => err,
    };
    assert!(
        err.contains("raw product expansion is too large"),
        "unexpected error: {err}"
    );
}

#[test]
fn in_can_be_used_as_an_argument_outside_let() {
    verify_ok(
        r#"
module Demo
def id_nat (given x : Nat) : Nat := x
def use_in (given f : Nat -> Nat) (given in : Nat) : Nat := f in
theorem use_in_ex : use_in id_nat 3 = 3 := by
  trivial
"#,
    );
}

#[test]
fn concrete_universe_levels_enable_large_elimination() {
    verify_ok(
        r#"
module Demo
def nat_is_zero (given n : Nat) : Prop := Nat.rec.{1} (fun (x : Nat) => Prop) True (fun (k : Nat) (ih : Prop) => False) n
theorem zero_case : nat_is_zero 0 := by
  exact True.intro
"#,
    );
}

#[test]
fn universe_inference_covers_full_application_spine() {
    verify_ok(
        r#"
module Demo
def pairtype : Type := Prod Nat Nat
theorem tt : True := by
  trivial
"#,
    );
}

#[test]
fn explicit_zero_universe_is_not_overwritten() {
    let err = match compile(
        r#"
module Demo
def bad : Prop := Eq.{0} Nat Nat Nat
"#,
    ) {
        Ok(_) => panic!("ill-typed explicit zero universe unexpectedly succeeded"),
        Err(err) => err,
    };
    assert!(err.contains("type mismatch"), "unexpected error: {err}");
}

#[test]
fn oversized_concrete_universe_is_a_diagnostic() {
    let err = match compile(
        r#"
module Demo
def bad : Type.{1000000} := Nat
"#,
    ) {
        Ok(_) => panic!("oversized universe unexpectedly succeeded"),
        Err(err) => err,
    };
    assert!(
        err.contains("exceeds the supported maximum"),
        "unexpected error: {err}"
    );
}

#[test]
fn apply_alpha_renaming_handles_collisions_and_lets() {
    verify_ok(
        r#"
module Demo
theorem coll (given x : Nat) (given x_x1 : Nat) : x = x_x1 -> x = x_x1 := by
  intro h
  exact h
theorem use_coll (given x : Nat) (given y : Nat) : x = y -> x = y := by
  intro h
  apply coll
  exact h
theorem depcoll (given x : Nat) : (let x_x1 := x in x_x1 = x) -> x = x := by
  intro h
  exact Eq.refl Nat x
theorem use_depcoll (given x : Nat) : (let x_x1 := x in x_x1 = x) -> x = x := by
  intro h
  apply depcoll
  exact h
theorem letconcl (given x : Nat) : (let x_x1 := x in x_x1 = x) := by
  exact Eq.refl Nat x
theorem uselet (given x : Nat) (given x_x1 : Nat) : (let x_x1 := x in x_x1 = x) := by
  apply letconcl
theorem needs (given z : Nat) : z = z := by
  exact Eq.refl Nat z
theorem usebound (given x : Nat) : (let x_x1 := x in x_x1 = x_x1) := by
  apply needs
theorem usenested (given x : Nat) : (let x_x1 := x in let x := 0 in x_x1 = x_x1) := by
  apply needs
theorem clue (given z : Nat) : (let w := z in True) := by
  exact True.intro
theorem useclue : (let w := 7 in True) := by
  apply clue
"#,
    );
}

#[test]
fn apply_ignores_unused_nested_lets() {
    let mut target = "x = x".to_string();
    for i in (0..14).rev() {
        let name = format!("a{i}");
        let prev = if i == 0 {
            "x".to_string()
        } else {
            format!("a{}", i - 1)
        };
        target = format!("let {name} := {prev} * {prev} in {target}");
    }
    let src = format!(
        r#"
module Demo
theorem needs (given z : Nat) : z = z := by
  exact Eq.refl Nat z
theorem useunused (given x : Nat) : ({target}) := by
  apply needs
"#
    );
    verify_ok(&src);
}

#[test]
fn universe_defaults_cover_aliases_and_eq_recursion() {
    verify_ok(
        r#"
module Demo
def equality := Eq
def nat_is_zero (given n : Nat) : Prop := Nat.rec.{1} (fun (x : Nat) => Prop) True (fun (k : Nat) (ih : Prop) => False) n
theorem nat_succ_neq_zero_test (given n : Nat) : Nat.succ n = 0 -> False := by
  intro h
  exact Eq.rec Nat 0 (fun (m : Nat) (hh : 0 = m) => nat_is_zero m) True.intro (Nat.succ n) (Eq.symm Nat (Nat.succ n) 0 h)
"#,
    );
}

#[test]
fn protocol_suggest_and_restore() {
    let mut machine = Machine::new();
    let r = machine.execute(Command::Open {
        source: r#"
theorem zero_add (given n : Nat) : 0 + n = n := by
  trivial
"#
        .to_string(),
    });
    assert!(r.ok, "open failed: {}", r.message);
    assert!(
        r.suggestions.iter().any(|s| s.tactic == "solve poly"),
        "suggestions: {:?}",
        r.suggestions
    );
    assert!(
        r.suggestions.iter().any(|s| s.tactic == "induction n"),
        "suggestions: {:?}",
        r.suggestions
    );
    let initial = r.state_id.clone();

    let r = machine.execute(Command::Apply {
        tactic: "induction n".into(),
    });
    assert!(r.ok, "induction failed: {}", r.message);
    assert!(r.goals.len() > 1);

    let r = machine.execute(Command::Restore {
        state_id: initial.clone(),
    });
    assert!(r.ok, "restore failed: {}", r.message);
    assert_eq!(
        r.state_id, initial,
        "restoring an unchanged immutable state reuses its id"
    );
    assert_eq!(
        r.goals.len(),
        1,
        "branching work must not leak into the restored state"
    );

    let r = machine.execute(Command::Suggest);
    assert!(r.ok);
    assert!(r.suggestions.iter().any(|s| s.tactic == "solve poly"));
    let r = machine.execute(Command::Apply {
        tactic: "solve poly".into(),
    });
    assert!(r.ok, "suggested solve poly failed: {}", r.message);
    assert!(r.goals.iter().all(|g| g.closed));
}

#[test]
fn protocol_restore_reselects_owning_theorem() {
    let mut machine = Machine::new();
    let r = machine.execute(Command::Open {
        source: "theorem first_goal : 1 = 1 := by\n  trivial\n".to_string(),
    });
    assert!(r.ok, "open first failed: {}", r.message);
    let first_state = r.state_id.clone();

    let r = machine.execute(Command::Open {
        source: "theorem second_goal : 2 = 2 := by\n  trivial\n".to_string(),
    });
    assert!(r.ok, "open second failed: {}", r.message);
    assert_eq!(r.theorem.as_deref(), Some("second_goal"));

    let r = machine.execute(Command::Restore {
        state_id: first_state,
    });
    assert!(r.ok, "restore failed: {}", r.message);
    assert_eq!(r.theorem.as_deref(), Some("first_goal"));
    let r = machine.execute(Command::Apply {
        tactic: "trivial".into(),
    });
    assert!(r.ok, "trivial failed: {}", r.message);
    let r = machine.execute(Command::Seal);
    assert!(
        r.ok,
        "restored theorem must seal against its own statement: {}",
        r.message
    );
}

#[test]
fn protocol_reseal_rejects_same_name_different_statement() {
    let mut machine = Machine::new();
    let first = "theorem same_name (assuming h : 1 = 1) : 1 = 1 := by\n  exact h\n";
    let second = "theorem same_name (assuming h : 2 = 2) : 2 = 2 := by\n  exact h\n";
    let r = machine.execute(Command::Open {
        source: first.to_string(),
    });
    assert!(r.ok, "open first failed: {}", r.message);
    let r = machine.execute(Command::Apply {
        tactic: "exact h".into(),
    });
    assert!(r.ok, "first exact failed: {}", r.message);
    let r = machine.execute(Command::Seal);
    assert!(r.ok, "first seal failed: {}", r.message);

    let r = machine.execute(Command::Open {
        source: second.to_string(),
    });
    assert!(r.ok, "open second failed: {}", r.message);
    let r = machine.execute(Command::Apply {
        tactic: "exact h".into(),
    });
    assert!(r.ok, "second exact failed: {}", r.message);
    let r = machine.execute(Command::Seal);
    assert!(
        !r.ok,
        "a different statement must not reuse the first theorem bundle"
    );
    assert!(r.sealed.is_none(), "conflicting seal returned a bundle");
}

#[test]
fn protocol_open_supports_universe_levels() {
    let mut machine = Machine::new();
    let r = machine.execute(Command::Open {
        source: "theorem id_key.{u} (given alpha : Type.{u}) (given a : alpha) : a = a := by\n  trivial\n".to_string(),
    });
    assert!(r.ok, "open failed: {}", r.message);
    let r = machine.execute(Command::Apply {
        tactic: "trivial".into(),
    });
    assert!(r.ok, "trivial failed: {}", r.message);
    let r = machine.execute(Command::Seal);
    assert!(r.ok, "seal failed: {}", r.message);
}

#[test]
fn protocol_restore_reselects_universe_scope() {
    let mut machine = Machine::new();
    let universe_source = r#"
def idf.{u} (given alpha : Type.{u}) (given a : alpha) : alpha := a
theorem use_id.{u} (given alpha : Type.{u}) (given a : alpha) : alpha := by
  trivial
"#;
    let r = machine.execute(Command::Open {
        source: universe_source.to_string(),
    });
    assert!(r.ok, "open universe theorem failed: {}", r.message);
    let universe_state = r.state_id.clone();

    let r = machine.execute(Command::Open {
        source: "theorem plain_scope : 1 = 1 := by\n  trivial\n".to_string(),
    });
    assert!(r.ok, "open plain theorem failed: {}", r.message);
    let r = machine.execute(Command::Restore {
        state_id: universe_state,
    });
    assert!(r.ok, "restore failed: {}", r.message);
    let r = machine.execute(Command::Apply {
        tactic: "exact idf.{u} alpha a".into(),
    });
    assert!(
        r.ok,
        "restored universe scope rejected a valid level parameter: {}",
        r.message
    );
}

#[test]
fn protocol_failed_open_preserves_current_universe_scope() {
    let mut machine = Machine::new();
    let universe_source = r#"
def idf.{u} (given alpha : Type.{u}) (given a : alpha) : alpha := a
theorem use_id.{u} (given alpha : Type.{u}) (given a : alpha) : alpha := by
  trivial
"#;
    let r = machine.execute(Command::Open {
        source: universe_source.to_string(),
    });
    assert!(r.ok, "open universe theorem failed: {}", r.message);
    let r = machine.execute(Command::Open {
        source: "theorem broken.{v} : missing = missing := by\n  trivial\n".to_string(),
    });
    assert!(!r.ok, "invalid theorem unexpectedly opened");
    let r = machine.execute(Command::Apply {
        tactic: "exact idf.{u} alpha a".into(),
    });
    assert!(
        r.ok,
        "failed open corrupted the current theorem's level scope: {}",
        r.message
    );
}

#[test]
fn protocol_open_supports_inductive_prelude() {
    let mut machine = Machine::new();
    let r = machine.execute(Command::Open {
        source: r#"
inductive Pair2 : Type :=
  | mk (given a : Nat) (given b : Nat) : Pair2

def getA (given p : Pair2) : Nat := p.a

theorem pair_project : getA (Pair2.mk 3 4) = 3 := by
  trivial
"#
        .to_string(),
    });
    assert!(r.ok, "open failed: {}", r.message);
    let r = machine.execute(Command::Apply {
        tactic: "trivial".into(),
    });
    assert!(r.ok, "trivial projection failed: {}", r.message);
    assert!(r.goals.iter().all(|g| g.closed));
}

#[test]
fn sorry_is_rejected() {
    let res = compile(
        r#"
module Demo
theorem nope (given n : Nat) : n = n := by
  sorry
"#,
    );
    assert!(res.is_err());
}
