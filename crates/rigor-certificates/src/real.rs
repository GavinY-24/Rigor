//! Initial constructive real/complex analysis foundation.
//!
//! `Real` is a bundled Cauchy sequence of rationals. Equality of reals is the
//! standard eventual-closeness relation (`Real.eq`), not raw equality of the
//! chosen Cauchy representatives. This is intentionally small and fully
//! kernel-checked; it is the substrate later ring, order, and completeness
//! developments build on, not an axiomatization.

use crate::poly::{normalize_limited, poly_to_nexpr, NormalForm, PolyExpr};
use rigor_kernel::*;
use rigor_spec::{BigInt, BigUint};

fn v(s: &str) -> NExpr {
    NExpr::var(s)
}
fn c(s: &str) -> NExpr {
    NExpr::const_(s)
}
fn cl(s: &str, levels: Vec<Level>) -> NExpr {
    NExpr::const_levels(s, levels)
}
fn app(f: NExpr, a: NExpr) -> NExpr {
    NExpr::app(f, a)
}
fn apps(f: NExpr, args: &[NExpr]) -> NExpr {
    NExpr::apps(f, args)
}
fn pi(name: &str, dom: NExpr, cod: NExpr) -> NExpr {
    NExpr::pi(name, dom, cod)
}
fn lam(name: &str, dom: NExpr, body: NExpr) -> NExpr {
    NExpr::lam(name, dom, body)
}
fn lit(n: u64) -> NExpr {
    NExpr::LitNat(BigUint::from_u64(n))
}
fn type1() -> Level {
    Level::Succ(Box::new(Level::Zero))
}
fn nat() -> NExpr {
    c("Nat")
}
fn int() -> NExpr {
    c("Int")
}
fn nat_add(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Nat.add"), &[x, y])
}
fn nat_mul(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Nat.mul"), &[x, y])
}
fn nat_succ(x: NExpr) -> NExpr {
    app(c("Nat.succ"), x)
}

fn pv(i: usize) -> PolyExpr {
    PolyExpr::var(i)
}
fn pk(n: u64) -> PolyExpr {
    PolyExpr::konst(n)
}
fn padd(a: PolyExpr, b: PolyExpr) -> PolyExpr {
    // Mirror reductions the kernel performs because Nat.add recurses on its
    // first argument. Keeping these neutral applications symbolic needlessly
    // inflates generated equality proofs.
    if matches!(&a, PolyExpr::Const(n) if n.is_zero()) {
        return b;
    }
    if let (PolyExpr::Const(x), PolyExpr::Const(y)) = (&a, &b) {
        return PolyExpr::Const(x.add(y));
    }
    PolyExpr::add(a, b)
}
fn pmul(a: PolyExpr, b: PolyExpr) -> PolyExpr {
    // Nat.mul also recurses on its first argument, so literal-zero products
    // disappear definitionally and closed products evaluate.
    if matches!(&a, PolyExpr::Const(n) if n.is_zero()) {
        return pk(0);
    }
    if let (PolyExpr::Const(x), PolyExpr::Const(y)) = (&a, &b) {
        return PolyExpr::Const(x.mul(y));
    }
    PolyExpr::mul(a, b)
}
fn nat_poly_proof(vars: &[String], lhs: PolyExpr, rhs: PolyExpr) -> Result<NExpr, String> {
    crate::poly::poly_identity_proof(&lhs, &rhs, vars)
}

#[derive(Clone)]
struct ZPoly {
    pos: PolyExpr,
    neg: PolyExpr,
    mass: u64,
    too_large: bool,
}
const ZPOLY_MASS_LIMIT: u64 = 200_000;
fn poly_mass(e: &PolyExpr) -> u64 {
    match e {
        PolyExpr::Var(_) | PolyExpr::Const(_) => 1,
        PolyExpr::Add(a, b) | PolyExpr::Mul(a, b) => 1u64
            .saturating_add(poly_mass(a))
            .saturating_add(poly_mass(b)),
        PolyExpr::Pow(a, _) => 1u64.saturating_add(poly_mass(a)),
    }
}
impl ZPoly {
    fn new(pos: PolyExpr, neg: PolyExpr) -> Self {
        let mass = poly_mass(&pos).saturating_add(poly_mass(&neg));
        ZPoly { pos, neg, mass, too_large: mass > ZPOLY_MASS_LIMIT }
    }
    fn oversized() -> Self {
        ZPoly {
            pos: pk(0),
            neg: pk(0),
            mass: ZPOLY_MASS_LIMIT + 1,
            too_large: true,
        }
    }
    fn add(self, other: Self) -> Self {
        if self.too_large || other.too_large {
            return ZPoly::oversized();
        }
        ZPoly::new(padd(self.pos, other.pos), padd(self.neg, other.neg))
    }
    fn neg(self) -> Self {
        if self.too_large {
            return ZPoly::oversized();
        }
        ZPoly::new(self.neg, self.pos)
    }
    fn mul(self, other: Self) -> Self {
        if self.too_large || other.too_large {
            return ZPoly::oversized();
        }
        // Raw-pair multiplication uses every input component twice. Account
        // for that doubling before constructing the tree so infeasible goals
        // are rejected instead of exhausting memory.
        let mass = self
            .mass
            .saturating_mul(2)
            .saturating_add(other.mass.saturating_mul(2))
            .saturating_add(6);
        if mass > ZPOLY_MASS_LIMIT {
            return ZPoly::oversized();
        }
        ZPoly::new(
            padd(
                pmul(self.pos.clone(), other.pos.clone()),
                pmul(self.neg.clone(), other.neg.clone()),
            ),
            padd(pmul(self.pos, other.neg), pmul(self.neg, other.pos)),
        )
    }
    fn of_nat(n: PolyExpr) -> Self {
        ZPoly::new(n, pk(0))
    }
}
#[derive(Clone)]
struct QPoly {
    num: ZPoly,
    den: PolyExpr,
}
impl QPoly {
    fn oversized() -> Self {
        QPoly {
            num: ZPoly::oversized(),
            den: pk(1),
        }
    }

    fn add(self, other: Self) -> Self {
        let left = self.num.clone().mul(ZPoly::of_nat(other.den.clone()));
        let right = other.num.clone().mul(ZPoly::of_nat(self.den.clone()));
        QPoly {
            num: left.add(right),
            den: pmul(self.den, other.den),
        }
    }
    fn mul(self, other: Self) -> Self {
        QPoly {
            num: self.num.mul(other.num),
            den: pmul(self.den, other.den),
        }
    }
    fn neg(self) -> Self {
        QPoly {
            num: self.num.neg(),
            den: self.den,
        }
    }
}
fn zpoly_eqv_sides(a: ZPoly, b: ZPoly) -> (PolyExpr, PolyExpr) {
    (padd(a.pos, b.neg), padd(b.pos, a.neg))
}
fn qpoly_cross_checked(a: QPoly, b: QPoly) -> Result<(ZPoly, ZPoly), String> {
    let left = a.num.mul(ZPoly::of_nat(b.den));
    let right = b.num.mul(ZPoly::of_nat(a.den));
    if left.too_large || right.too_large {
        return Err("solve rat: cross-product expansion is too large".into());
    }
    Ok((left, right))
}
fn qpoly_eqv_sides(a: QPoly, b: QPoly) -> Result<(PolyExpr, PolyExpr), String> {
    let (left, right) = qpoly_cross_checked(a, b)?;
    Ok(zpoly_eqv_sides(left, right))
}
fn poly_closed_value(e: &PolyExpr) -> Option<BigUint> {
    match e {
        PolyExpr::Const(v) => Some(v.clone()),
        PolyExpr::Add(a, b) => Some(poly_closed_value(a)?.add(&poly_closed_value(b)?)),
        PolyExpr::Mul(a, b) => Some(poly_closed_value(a)?.mul(&poly_closed_value(b)?)),
        PolyExpr::Pow(a, n) => {
            let mut out = BigUint::one();
            let base = poly_closed_value(a)?;
            for _ in 0..*n {
                out = out.mul(&base);
            }
            Some(out)
        }
        PolyExpr::Var(_) => None,
    }
}
fn qpoly_closed_inv(q: &QPoly) -> Option<QPoly> {
    // Mirror the kernel's raw representative for `Rat.inv` exactly. In
    // particular, do not cancel common factors: `inv (2/4)` reduces to
    // `4/2`, not the normalized `2/1`. The semiring proof can reason about
    // either value, but conversion only accepts the kernel representative.
    let pos = poly_closed_value(&q.num.pos)?;
    let neg = poly_closed_value(&q.num.neg)?;
    let den = poly_closed_value(&q.den)?;
    if den.is_zero() {
        return None;
    }
    let (num_pos, num_neg, out_den) = if pos.cmp(&neg) != std::cmp::Ordering::Less {
        let diff = pos.sub(&neg);
        if diff.is_zero() {
            return None;
        }
        (den.clone(), BigUint::zero(), diff)
    } else {
        (BigUint::zero(), den.clone(), neg.sub(&pos))
    };
    Some(QPoly {
        num: ZPoly::new(PolyExpr::Const(num_pos), PolyExpr::Const(num_neg)),
        den: PolyExpr::Const(out_den),
    })
}

fn zpoly_var(pos: usize, neg: usize) -> ZPoly {
    ZPoly::new(pv(pos), pv(neg))
}
fn qpoly_var(pos: usize, neg: usize, den: usize) -> QPoly {
    QPoly {
        num: zpoly_var(pos, neg),
        den: pv(den),
    }
}

fn q_component_expr(prefix: &str) -> NExpr {
    let pos = format!("{prefix}p");
    let neg = format!("{prefix}n");
    let den = format!("{prefix}d");
    rat_mk(zmk(v(&pos), v(&neg)), v(&den))
}
fn q_component_names(prefix: &str) -> [String; 3] {
    [
        format!("{prefix}p"),
        format!("{prefix}n"),
        format!("{prefix}d"),
    ]
}

fn int_add(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Int.add"), &[x, y])
}
fn rat() -> NExpr {
    c("Rat")
}
fn int_of_nat(n: NExpr) -> NExpr {
    app(c("Int.ofNat"), n)
}
fn rat_seq_ty() -> NExpr {
    pi("_", nat(), rat())
}
fn num(r: NExpr) -> NExpr {
    NExpr::Proj("Rat".to_string(), 0, Box::new(r))
}
fn den(r: NExpr) -> NExpr {
    NExpr::Proj("Rat".to_string(), 1, Box::new(r))
}
fn rat_mk(n: NExpr, d: NExpr) -> NExpr {
    apps(c("Rat.mk"), &[n, d])
}
fn rat_zero() -> NExpr {
    c("Rat.zero")
}
fn rat_add(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Rat.add"), &[x, y])
}
fn rat_neg(x: NExpr) -> NExpr {
    app(c("Rat.neg"), x)
}
fn rat_sub(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Rat.sub"), &[x, y])
}
fn rat_abs(x: NExpr) -> NExpr {
    app(c("Rat.abs"), x)
}
fn rat_le(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Rat.le"), &[x, y])
}
fn rat_lt(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Rat.lt"), &[x, y])
}
fn nat_le(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Nat.le"), &[x, y])
}
fn rat_valid(x: NExpr) -> NExpr {
    app(c("Rat.valid"), x)
}
fn rat_eqv(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Rat.eqv"), &[x, y])
}
fn z() -> NExpr {
    c("Z")
}
fn zpos(x: NExpr) -> NExpr {
    NExpr::Proj("Z".to_string(), 0, Box::new(x))
}
fn znegpart(x: NExpr) -> NExpr {
    NExpr::Proj("Z".to_string(), 1, Box::new(x))
}
fn zmk(p: NExpr, n: NExpr) -> NExpr {
    apps(c("Z.mk"), &[p, n])
}
fn zadd(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Z.add"), &[x, y])
}
fn zmul(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Z.mul"), &[x, y])
}
fn eq_trans1(ty: NExpr, a: NExpr, b: NExpr, c_: NExpr, h1: NExpr, h2: NExpr) -> NExpr {
    apps(cl("Eq.trans", vec![type1()]), &[ty, a, b, c_, h1, h2])
}
fn congr1(ty_a: NExpr, ty_b: NExpr, f: NExpr, a: NExpr, b: NExpr, h: NExpr) -> NExpr {
    apps(c("congrArg"), &[ty_a, ty_b, f, a, b, h])
}
fn zmk_congr(
    left_pos: NExpr,
    right_pos: NExpr,
    left_neg: NExpr,
    right_neg: NExpr,
    pos_proof: NExpr,
    neg_proof: NExpr,
) -> NExpr {
    let mid = zmk(right_pos.clone(), left_neg.clone());
    let left = zmk(left_pos.clone(), left_neg.clone());
    let right = zmk(right_pos.clone(), right_neg.clone());
    let hpos = congr1(
        nat(),
        z(),
        lam("p", nat(), zmk(v("p"), left_neg.clone())),
        left_pos,
        right_pos.clone(),
        pos_proof,
    );
    let hneg = congr1(
        nat(),
        z(),
        lam("n", nat(), zmk(right_pos.clone(), v("n"))),
        left_neg,
        right_neg,
        neg_proof,
    );
    eq_trans1(z(), left, mid, right, hpos, hneg)
}

fn zeqv(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Z.eqv"), &[x, y])
}
fn z_of_nat(n: NExpr) -> NExpr {
    app(c("Z.ofNat"), n)
}
fn z_to_int(x: NExpr) -> NExpr {
    apps(c("Int.ofDiff"), &[zpos(x.clone()), znegpart(x)])
}
fn zlt(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Z.lt"), &[x, y])
}
fn zle(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Z.le"), &[x, y])
}
fn pi_nats(names: &[&str], body: NExpr) -> NExpr {
    let mut out = body;
    for name in names.iter().rev() {
        out = pi(name, nat(), out);
    }
    out
}
fn lam_nats(names: &[&str], body: NExpr) -> NExpr {
    let mut out = body;
    for name in names.iter().rev() {
        out = lam(name, nat(), out);
    }
    out
}

fn real_seq(x: NExpr) -> NExpr {
    NExpr::Proj("Real".to_string(), 0, Box::new(x))
}
fn real_valid(x: NExpr) -> NExpr {
    NExpr::Proj("Real".to_string(), 1, Box::new(x))
}
fn real_cauchy(x: NExpr) -> NExpr {
    NExpr::Proj("Real".to_string(), 2, Box::new(x))
}
fn rat_mul(x: NExpr, y: NExpr) -> NExpr {
    apps(c("Rat.mul"), &[x, y])
}
fn complex_proj(x: NExpr, idx: u32) -> NExpr {
    NExpr::Proj("Complex".to_string(), idx, Box::new(x))
}
fn eq1(ty: NExpr, a: NExpr, b: NExpr) -> NExpr {
    apps(cl("Eq", vec![type1()]), &[ty, a, b])
}
fn refl1(ty: NExpr, a: NExpr) -> NExpr {
    apps(cl("Eq.refl", vec![type1()]), &[ty, a])
}
fn exists_nat(p: NExpr) -> NExpr {
    apps(cl("Exists", vec![type1()]), &[nat(), p])
}

fn nspine(e: &NExpr) -> (NExpr, Vec<NExpr>) {
    let mut args = Vec::new();
    let mut cur = e.clone();
    while let NExpr::App(f, a) = cur {
        args.push((*a).clone());
        cur = (*f).clone();
    }
    args.reverse();
    (cur, args)
}

#[derive(Default)]
struct RatEncode {
    atoms: Vec<NExpr>,
    vars: Vec<String>,
    fresh: usize,
}
impl RatEncode {
    fn atom(&mut self, e: &NExpr) -> PolyExpr {
        if let Some(i) = self.atoms.iter().position(|x| x == e) {
            return pv(i);
        }
        let i = self.atoms.len();
        let name = if let NExpr::Var(name) = e {
            name.clone()
        } else {
            self.fresh += 1;
            format!("__rat_atom_{}", self.fresh)
        };
        self.atoms.push(e.clone());
        self.vars.push(name);
        pv(i)
    }
    fn nat(&mut self, e: &NExpr) -> Result<PolyExpr, String> {
        match e {
            NExpr::LitNat(n) => Ok(PolyExpr::Const(n.clone())),
            NExpr::Const(name, _) if name == "Nat.zero" => Ok(pk(0)),
            _ => {
                let (head, args) = nspine(e);
                if let NExpr::Const(name, _) = &head {
                    match (name.as_str(), args.len()) {
                        ("Nat.succ", 1) => return Ok(padd(pk(1), self.nat(&args[0])?)),
                        ("Nat.add", 2) => {
                            let a = self.nat(&args[0])?;
                            let b = self.nat(&args[1])?;
                            return Ok(padd(a, b));
                        }
                        ("Nat.mul", 2) => {
                            let a = self.nat(&args[0])?;
                            let b = self.nat(&args[1])?;
                            return Ok(pmul(a, b));
                        }
                        _ => {}
                    }
                }
                Ok(self.atom(e))
            }
        }
    }
    fn rat_opaque(&mut self, e: &NExpr) -> QPoly {
        let num = NExpr::Proj("Rat".to_string(), 0, Box::new(e.clone()));
        let den = NExpr::Proj("Rat".to_string(), 1, Box::new(e.clone()));
        QPoly {
            num: self.z(&num).unwrap_or_else(|_| ZPoly::oversized()),
            den: self.atom(&den),
        }
    }

    fn z_abs_encoded(&mut self, x: &ZPoly) -> ZPoly {
        if x.too_large {
            return ZPoly::oversized();
        }
        // Mirror `Z.abs`: `ofNat ((pos - neg) + (neg - pos))`. Truncated
        // subtraction is outside the semiring polynomial language, so the
        // exact arithmetic expression is represented as one definitional atom.
        let pos = poly_to_nexpr(&x.pos, &self.vars);
        let neg = poly_to_nexpr(&x.neg, &self.vars);
        let forward = apps(c("Nat.sub"), &[pos.clone(), neg.clone()]);
        let backward = apps(c("Nat.sub"), &[neg, pos]);
        let sum = nat_add(forward, backward);
        ZPoly::of_nat(self.atom(&sum))
    }

    fn z(&mut self, e: &NExpr) -> Result<ZPoly, String> {
        if let NExpr::Const(name, _) = e {
            if name == "Z.zero" {
                return Ok(ZPoly::new(pk(0), pk(0)));
            }
            if name == "Z.one" {
                return Ok(ZPoly::new(pk(1), pk(0)));
            }
        }
        let (head, args) = nspine(e);
        if let NExpr::Const(name, _) = &head {
            match (name.as_str(), args.len()) {
                ("Z.ofNat", 1) => return Ok(ZPoly::of_nat(self.nat(&args[0])?)),
                ("Z.mk", 2) => {
                    return Ok(ZPoly::new(self.nat(&args[0])?, self.nat(&args[1])?))
                }
                ("Z.add", 2) => {
                    let a = self.z(&args[0])?;
                    let b = self.z(&args[1])?;
                    return Ok(a.add(b));
                }
                ("Z.neg", 1) => return Ok(self.z(&args[0])?.neg()),
                ("Z.abs", 1) => {
                    let a = self.z(&args[0])?;
                    return Ok(self.z_abs_encoded(&a));
                }
                ("Z.sub", 2) => {
                    let a = self.z(&args[0])?;
                    let b = self.z(&args[1])?.neg();
                    return Ok(a.add(b));
                }
                ("Z.mul", 2) => {
                    let a = self.z(&args[0])?;
                    let b = self.z(&args[1])?;
                    return Ok(a.mul(b));
                }
                _ => {}
            }
        }
        let pos = NExpr::Proj("Z".to_string(), 0, Box::new(e.clone()));
        let neg = NExpr::Proj("Z".to_string(), 1, Box::new(e.clone()));
        Ok(ZPoly::new(self.atom(&pos), self.atom(&neg)))
    }
    fn rat(&mut self, e: &NExpr) -> Result<QPoly, String> {
        if let NExpr::Const(name, _) = e {
            if name == "Rat.zero" {
                return Ok(QPoly {
                    num: ZPoly::new(pk(0), pk(0)),
                    den: pk(1),
                });
            }
            if name == "Rat.one" {
                return Ok(QPoly {
                    num: ZPoly::new(pk(1), pk(0)),
                    den: pk(1),
                });
            }
        }
        let (head, args) = nspine(e);
        if let NExpr::Const(name, _) = &head {
            match (name.as_str(), args.len()) {
                ("Rat.ofNat", 1) => {
                    return Ok(QPoly {
                        num: ZPoly::of_nat(self.nat(&args[0])?),
                        den: pk(1),
                    })
                }
                ("Rat.mk", 2) => {
                    return Ok(QPoly {
                        num: self.z(&args[0])?,
                        den: self.nat(&args[1])?,
                    })
                }
                ("Rat.abs", 1) => {
                    let a = self.rat(&args[0])?;
                    return Ok(QPoly {
                        num: self.z_abs_encoded(&a.num),
                        den: a.den,
                    });
                }
                ("Rat.add", 2) => {
                    let a = self.rat(&args[0])?;
                    let b = self.rat(&args[1])?;
                    return Ok(a.add(b));
                }
                ("Rat.neg", 1) => return Ok(self.rat(&args[0])?.neg()),
                ("Rat.sub", 2) => {
                    let a = self.rat(&args[0])?;
                    let b = self.rat(&args[1])?.neg();
                    return Ok(a.add(b));
                }
                ("Rat.mul", 2) => {
                    let a = self.rat(&args[0])?;
                    let b = self.rat(&args[1])?;
                    return Ok(a.mul(b));
                }
                ("Rat.inv", 1) => {
                    let a = self.rat(&args[0])?;
                    if a.num.too_large {
                        return Ok(QPoly::oversized());
                    }
                    return Ok(match qpoly_closed_inv(&a) {
                        Some(inv) => inv,
                        // A symbolic reciprocal is a stuck sign recursor. It is
                        // still sound to treat the whole projected term
                        // opaquely; doing so proves identities which do not
                        // need to evaluate the reciprocal without guessing its
                        // sign or nonzeroness.
                        None => self.rat_opaque(e),
                    });
                }
                ("Rat.div", 2) => {
                    let a = self.rat(&args[0])?;
                    let b = self.rat(&args[1])?;
                    if a.num.too_large || b.num.too_large {
                        return Ok(QPoly::oversized());
                    }
                    return Ok(match qpoly_closed_inv(&b) {
                        Some(inv) => a.mul(inv),
                        None => {
                            // `div` is definitionally `mul x (inv y)`. Keep
                            // that exact reciprocal subterm opaque rather than
                            // opaquely encoding the whole division, so the same
                            // polynomial represents both spellings.
                            let inv_expr = app(c("Rat.inv"), args[1].clone());
                            let inv = self.rat_opaque(&inv_expr);
                            a.mul(inv)
                        }
                    });
                }
                _ => {}
            }
        }
        Ok(self.rat_opaque(e))
    }
}

fn z_self_eqv_proof(x: &NExpr) -> NExpr {
    let cross = nat_add(zpos(x.clone()), znegpart(x.clone()));
    refl1(nat(), cross)
}

fn rat_self_eqv_proof(x: &NExpr) -> NExpr {
    let cross_z = zmul(num(x.clone()), z_of_nat(den(x.clone())));
    z_self_eqv_proof(&cross_z)
}

/// Proof-producing integer semiring solver for goals stated with `Z.eqv`.
pub fn z_eqv_proof(lhs: &NExpr, rhs: &NExpr) -> Result<NExpr, String> {
    if lhs == rhs {
        return Ok(z_self_eqv_proof(lhs));
    }
    let mut enc = RatEncode::default();
    let l = enc.z(lhs)?;
    let r = enc.z(rhs)?;
    if l.too_large || r.too_large {
        return Err("solve z: raw product expansion is too large".into());
    }
    let (lp, rp) = zpoly_eqv_sides(l, r);
    let mut proof = crate::poly::poly_identity_proof(&lp, &rp, &enc.vars)?;
    for i in (0..enc.atoms.len()).rev() {
        let atom = enc.atoms[i].clone();
        if matches!(atom, NExpr::Var(_)) {
            continue;
        }
        proof = NExpr::Let(
            enc.vars[i].clone(),
            Box::new(nat()),
            Box::new(atom),
            Box::new(proof),
        );
    }
    Ok(proof)
}

/// Proof-producing rational semiring solver for goals stated with `Rat.eqv`.
/// Arbitrary projection atoms are represented by fresh Nat variables and then
/// bound by definitional `let`s, so the returned proof is a closed kernel term
/// in the original context (no oracle or axiom).
pub fn rat_eqv_proof(lhs: &NExpr, rhs: &NExpr) -> Result<NExpr, String> {
    if lhs == rhs {
        return Ok(rat_self_eqv_proof(lhs));
    }
    let mut enc = RatEncode::default();
    let l = enc.rat(lhs)?;
    let r = enc.rat(rhs)?;
    if l.num.too_large || r.num.too_large {
        return Err("solve rat: raw product expansion is too large".into());
    }
    let (lp, rp) = qpoly_eqv_sides(l, r)?;
    let mut proof = crate::poly::poly_identity_proof(&lp, &rp, &enc.vars)?;
    for i in (0..enc.atoms.len()).rev() {
        let atom = enc.atoms[i].clone();
        if matches!(atom, NExpr::Var(_)) {
            continue;
        }
        proof = NExpr::Let(
            enc.vars[i].clone(),
            Box::new(nat()),
            Box::new(atom),
            Box::new(proof),
        );
    }
    Ok(proof)
}

fn qpoly_order_cross(a: QPoly, b: QPoly) -> Result<(ZPoly, ZPoly), String> {
    qpoly_cross_checked(a, b)
}
fn nat_le_closed_proof(small: BigUint, large: &BigUint) -> Result<NExpr, String> {
    if small.cmp(large) == std::cmp::Ordering::Greater {
        return Err("closed Nat inequality is false".into());
    }
    let diff = large.sub(&small);
    // `small + diff` computes to `large` for closed literals. Using the
    // library theorem keeps the proof constant-sized; nesting one
    // `Nat.le.succ` constructor per unit of the gap overflows for wide gaps.
    Ok(apps(
        c("Nat.le_add_right"),
        &[NExpr::LitNat(small), NExpr::LitNat(diff)],
    ))
}

fn monomial_to_poly(mon: &[usize], coeff: &BigUint) -> PolyExpr {
    let mut product: Option<PolyExpr> = None;
    for var in mon {
        product = Some(match product {
            None => pv(*var),
            Some(acc) => pmul(acc, pv(*var)),
        });
    }
    match product {
        None => PolyExpr::Const(coeff.clone()),
        Some(p) if coeff.is_one() => p,
        Some(p) => pmul(PolyExpr::Const(coeff.clone()), p),
    }
}

fn normal_form_to_poly(nf: &NormalForm) -> PolyExpr {
    let mut out: Option<PolyExpr> = None;
    for (mon, coeff) in nf {
        let term = monomial_to_poly(mon, coeff);
        out = Some(match out {
            None => term,
            Some(acc) => padd(acc, term),
        });
    }
    out.unwrap_or_else(|| pk(0))
}

fn collect_nexpr_var_names(e: &NExpr, out: &mut std::collections::HashSet<String>) {
    match e {
        NExpr::Var(x) => {
            out.insert(x.clone());
        }
        NExpr::Const(_, _) | NExpr::Sort(_) | NExpr::LitNat(_) | NExpr::LitStr(_) => {}
        NExpr::Pi(x, _, a, b) | NExpr::Lam(x, _, a, b) => {
            out.insert(x.clone());
            collect_nexpr_var_names(a, out);
            collect_nexpr_var_names(b, out);
        }
        NExpr::App(a, b) => {
            collect_nexpr_var_names(a, out);
            collect_nexpr_var_names(b, out);
        }
        NExpr::Let(x, t, val, b) => {
            out.insert(x.clone());
            collect_nexpr_var_names(t, out);
            collect_nexpr_var_names(val, out);
            collect_nexpr_var_names(b, out);
        }
        NExpr::Proj(_, _, a) => collect_nexpr_var_names(a, out),
    }
}

fn fresh_nexpr_name(base: &str, used: &std::collections::HashSet<String>) -> String {
    for i in 0usize.. {
        let candidate = format!("{base}_{i}");
        if !used.contains(&candidate) {
            return candidate;
        }
    }
    unreachable!()
}

fn nat_le_of_eq(a: NExpr, b: NExpr, eq_proof: NExpr) -> NExpr {
    let mut used = std::collections::HashSet::new();
    collect_nexpr_var_names(&a, &mut used);
    collect_nexpr_var_names(&b, &mut used);
    collect_nexpr_var_names(&eq_proof, &mut used);
    let m = fresh_nexpr_name("__nle_m", &used);
    let h = fresh_nexpr_name("__nle_h", &used);
    let motive = lam(
        &m,
        nat(),
        lam(
            &h,
            eq1(nat(), a.clone(), v(&m)),
            nat_le(a.clone(), v(&m)),
        ),
    );
    apps(
        cl("Eq.rec", vec![type1(), Level::Zero]),
        &[
            nat(),
            a.clone(),
            motive,
            app(c("Nat.le.refl"), a),
            b,
            eq_proof,
        ],
    )
}

fn rat_eqv_of_eq(a: NExpr, b: NExpr, eq_proof: NExpr) -> NExpr {
    let mut used = std::collections::HashSet::new();
    collect_nexpr_var_names(&a, &mut used);
    collect_nexpr_var_names(&b, &mut used);
    collect_nexpr_var_names(&eq_proof, &mut used);
    let m = fresh_nexpr_name("__req_m", &used);
    let h = fresh_nexpr_name("__req_h", &used);
    let motive = lam(
        &m,
        rat(),
        lam(
            &h,
            eq1(rat(), a.clone(), v(&m)),
            rat_eqv(a.clone(), v(&m)),
        ),
    );
    apps(
        cl("Eq.rec", vec![type1(), Level::Zero]),
        &[
            rat(),
            a.clone(),
            motive,
            rat_self_eqv_proof(&a),
            b,
            eq_proof,
        ],
    )
}

fn wrap_rat_atoms(mut proof: NExpr, enc: &RatEncode) -> NExpr {
    for i in (0..enc.atoms.len()).rev() {
        let atom = enc.atoms[i].clone();
        if matches!(atom, NExpr::Var(_)) {
            continue;
        }
        proof = NExpr::Let(
            enc.vars[i].clone(),
            Box::new(nat()),
            Box::new(atom),
            Box::new(proof),
        );
    }
    proof
}

const ORDER_NORMAL_FORM_LIMIT: usize = 2_000;
// Equality-proof sorting is superlinear in the number of monomials. Keep the
// nonlinear square shortcut much smaller than the arithmetic normalization
// guard; larger valid goals reject in the ordered fragment instead of
// allocating quadratic proof terms.
const ORDER_SQUARE_PROOF_LIMIT: usize = 4;

fn nat_two_mul_le_add_squares_direct_proof(
    p: &PolyExpr,
    q: &PolyExpr,
    vars: &[String],
) -> Result<NExpr, String> {
    // Core fact: 2pq <= p² + q². Nat.le_total splits the variables;
    // the opposite branch is transported by semiring equality proofs.
    let core_l = pmul(pmul(PolyExpr::konst(2), p.clone()), q.clone());
    let core_r = padd(pmul(p.clone(), p.clone()), pmul(q.clone(), q.clone()));
    for e in [&core_l, &core_r] {
        normalize_limited(e, ORDER_NORMAL_FORM_LIMIT)
            .map_err(|_| "square inequality normal form exceeds expansion limit".to_string())?;
    }
    let core_l_n = poly_to_nexpr(&core_l, vars);
    let core_r_n = poly_to_nexpr(&core_r, vars);
    let p_n = poly_to_nexpr(p, vars);
    let q_n = poly_to_nexpr(q, vars);

    let rev_l = pmul(pmul(PolyExpr::konst(2), q.clone()), p.clone());
    let rev_r = padd(pmul(q.clone(), q.clone()), pmul(p.clone(), p.clone()));
    let rev_l_n = poly_to_nexpr(&rev_l, vars);
    let rev_r_n = poly_to_nexpr(&rev_r, vars);
    let target = nat_le(core_l_n.clone(), core_r_n.clone());
    let le_pq = nat_le(p_n.clone(), q_n.clone());
    let le_qp = nat_le(q_n.clone(), p_n.clone());
    let or_ty = apps(c("Or"), &[le_pq.clone(), le_qp.clone()]);
    let motive = lam("_case", or_ty, target.clone());

    let left = lam(
        "hpq",
        le_pq.clone(),
        apps(c("Nat.square_le_add_squares_of_le"), &[p_n.clone(), q_n.clone(), v("hpq")]),
    );
    let right = lam(
        "hqp",
        le_qp.clone(),
        {
            let hrev = apps(
                c("Nat.square_le_add_squares_of_le"),
                &[q_n.clone(), p_n.clone(), v("hqp")],
            );
            let eq_l = crate::poly::poly_identity_proof(&core_l, &rev_l, vars)
                .map_err(|e| format!("square commutation left: {e}"))?;
            let eq_r = crate::poly::poly_identity_proof(&rev_r, &core_r, vars)
                .map_err(|e| format!("square commutation right: {e}"))?;
            let h_l = nat_le_of_eq(core_l_n.clone(), rev_l_n.clone(), eq_l);
            let h_r = nat_le_of_eq(rev_r_n.clone(), core_r_n.clone(), eq_r);
            let h1 = apps(
                c("Nat.le_trans"),
                &[core_l_n.clone(), rev_l_n.clone(), rev_r_n.clone(), h_l, hrev],
            );
            apps(
                c("Nat.le_trans"),
                &[core_l_n.clone(), rev_r_n.clone(), core_r_n.clone(), h1, h_r],
            )
        },
    );
    Ok(apps(
        cl("Or.rec", vec![Level::Zero]),
        &[
            le_pq,
            le_qp,
            motive,
            left,
            right,
            apps(c("Nat.le_total"), &[p_n, q_n]),
        ],
    ))
}

fn nat_square_ineq_proof(
    small_poly: &PolyExpr,
    large_poly: &PolyExpr,
    p: &PolyExpr,
    q: &PolyExpr,
    vars: &[String],
) -> Result<NExpr, String> {
    let core_l = pmul(pmul(PolyExpr::konst(2), p.clone()), q.clone());
    let core_r = padd(pmul(p.clone(), p.clone()), pmul(q.clone(), q.clone()));
    for e in [small_poly, &core_l, &core_r, large_poly] {
        normalize_limited(e, ORDER_SQUARE_PROOF_LIMIT)
            .map_err(|_| "square inequality normal form exceeds expansion limit".to_string())?;
    }
    let eq_small_core = crate::poly::poly_identity_proof(small_poly, &core_l, vars)
        .map_err(|_| "square inequality is outside the normalized square fragment".to_string())?;
    let eq_core_large = crate::poly::poly_identity_proof(&core_r, large_poly, vars)
        .map_err(|_| "square inequality is outside the normalized square fragment".to_string())?;

    let small_n = poly_to_nexpr(small_poly, vars);
    let large_n = poly_to_nexpr(large_poly, vars);
    let core_l_n = poly_to_nexpr(&core_l, vars);
    let core_r_n = poly_to_nexpr(&core_r, vars);
    let p_n = poly_to_nexpr(p, vars);
    let q_n = poly_to_nexpr(q, vars);
    let hcore = apps(c("Nat.two_mul_le_add_squares"), &[p_n, q_n]);

    let h_small_core = nat_le_of_eq(small_n.clone(), core_l_n.clone(), eq_small_core);
    let h_core_large = nat_le_of_eq(core_r_n.clone(), large_n.clone(), eq_core_large);
    let h1 = apps(
        c("Nat.le_trans"),
        &[small_n.clone(), core_l_n, core_r_n.clone(), h_small_core, hcore],
    );
    Ok(apps(
        c("Nat.le_trans"),
        &[small_n, core_r_n, large_n, h1, h_core_large],
    ))
}


fn nat_scaled_square_ineq_proof(
    small_poly: &PolyExpr,
    large_poly: &PolyExpr,
    p: &PolyExpr,
    q: &PolyExpr,
    scale: &PolyExpr,
    vars: &[String],
) -> Result<NExpr, String> {
    let core_l = pmul(pmul(PolyExpr::konst(2), p.clone()), q.clone());
    let core_r = padd(pmul(p.clone(), p.clone()), pmul(q.clone(), q.clone()));
    let scaled_l = pmul(scale.clone(), core_l.clone());
    let scaled_r = pmul(scale.clone(), core_r.clone());
    for e in [small_poly, &scaled_l, &scaled_r, large_poly] {
        normalize_limited(e, ORDER_SQUARE_PROOF_LIMIT)
            .map_err(|_| "scaled square inequality normal form exceeds expansion limit".to_string())?;
    }
    let eq_small_scaled = crate::poly::poly_identity_proof(small_poly, &scaled_l, vars)
        .map_err(|_| "scaled square inequality is outside the normalized square fragment".to_string())?;
    let eq_scaled_large = crate::poly::poly_identity_proof(&scaled_r, large_poly, vars)
        .map_err(|_| "scaled square inequality is outside the normalized square fragment".to_string())?;

    let small_n = poly_to_nexpr(small_poly, vars);
    let large_n = poly_to_nexpr(large_poly, vars);
    let scaled_l_n = poly_to_nexpr(&scaled_l, vars);
    let scaled_r_n = poly_to_nexpr(&scaled_r, vars);
    let core_l_n = poly_to_nexpr(&core_l, vars);
    let core_r_n = poly_to_nexpr(&core_r, vars);
    let scale_n = poly_to_nexpr(scale, vars);
    let p_n = poly_to_nexpr(p, vars);
    let q_n = poly_to_nexpr(q, vars);

    let hcore = apps(c("Nat.two_mul_le_add_squares"), &[p_n, q_n]);
    let hscaled = apps(
        c("Nat.mul_le_mul_left"),
        &[scale_n, core_l_n, core_r_n, hcore],
    );
    let h_small_scaled = nat_le_of_eq(small_n.clone(), scaled_l_n.clone(), eq_small_scaled);
    let h_scaled_large = nat_le_of_eq(scaled_r_n.clone(), large_n.clone(), eq_scaled_large);
    let h1 = apps(
        c("Nat.le_trans"),
        &[small_n.clone(), scaled_l_n, scaled_r_n.clone(), h_small_scaled, hscaled],
    );
    Ok(apps(
        c("Nat.le_trans"),
        &[small_n, scaled_r_n, large_n, h1, h_scaled_large],
    ))
}

fn rat_square_nonneg_direct_proof(x: &NExpr) -> Result<NExpr, String> {
    let mut enc = RatEncode::default();
    let xq = enc.rat(x)?;
    if xq.num.too_large {
        return Err("solve rat: raw product expansion is too large".into());
    }
    let sq = xq.clone().mul(xq.clone());
    let zero = QPoly {
        num: ZPoly::new(pk(0), pk(0)),
        den: pk(1),
    };
    let (a, b) = qpoly_order_cross(zero, sq)?;
    let small_poly = padd(a.pos.clone(), b.neg.clone());
    let large_poly = padd(b.pos.clone(), a.neg.clone());
    let proof = nat_square_ineq_proof(
        &small_poly,
        &large_poly,
        &xq.num.pos,
        &xq.num.neg,
        &enc.vars,
    )?;
    Ok(wrap_rat_atoms(proof, &enc))
}

fn rat_mk_congr(
    left_num: NExpr,
    right_num: NExpr,
    left_den: NExpr,
    right_den: NExpr,
    num_proof: NExpr,
    den_proof: NExpr,
) -> NExpr {
    let mid = rat_mk(right_num.clone(), left_den.clone());
    let left = rat_mk(left_num.clone(), left_den.clone());
    let right = rat_mk(right_num.clone(), right_den.clone());
    let hnum = congr1(
        z(),
        rat(),
        lam("n", z(), rat_mk(v("n"), left_den.clone())),
        left_num,
        right_num.clone(),
        num_proof,
    );
    let hden = congr1(
        nat(),
        rat(),
        lam("d", nat(), rat_mk(right_num.clone(), v("d"))),
        left_den,
        right_den,
        den_proof,
    );
    eq_trans1(rat(), left, mid, right, hnum, hden)
}

fn zpoly_to_nexpr_shape(zp: &ZPoly, vars: &[String]) -> NExpr {
    zmk(
        poly_to_nexpr(&zp.pos, vars),
        poly_to_nexpr(&zp.neg, vars),
    )
}

fn rat_neg_sub_raw_eq_proof() -> Result<NExpr, String> {
    let lhs = rat_sub(rat_neg(v("a")), rat_neg(v("b")));
    let rhs = rat_sub(v("b"), v("a"));
    let mut enc = RatEncode::default();
    let lq = enc.rat(&lhs)?;
    let rq = enc.rat(&rhs)?;
    let lnz = lq.num;
    let rnz = rq.num;
    let lden = lq.den;
    let rden = rq.den;
    if lnz.too_large || rnz.too_large {
        return Err("negated subtraction expansion is too large".into());
    }
    let pos_proof = crate::poly::poly_identity_proof(&lnz.pos, &rnz.pos, &enc.vars)?;
    let neg_proof = crate::poly::poly_identity_proof(&lnz.neg, &rnz.neg, &enc.vars)?;
    let num_proof = zmk_congr(
        poly_to_nexpr(&lnz.pos, &enc.vars),
        poly_to_nexpr(&rnz.pos, &enc.vars),
        poly_to_nexpr(&lnz.neg, &enc.vars),
        poly_to_nexpr(&rnz.neg, &enc.vars),
        pos_proof,
        neg_proof,
    );
    let den_proof = crate::poly::poly_identity_proof(&lden, &rden, &enc.vars)?;
    let proof = rat_mk_congr(
        zpoly_to_nexpr_shape(&lnz, &enc.vars),
        zpoly_to_nexpr_shape(&rnz, &enc.vars),
        poly_to_nexpr(&lden, &enc.vars),
        poly_to_nexpr(&rden, &enc.vars),
        num_proof,
        den_proof,
    );
    Ok(wrap_rat_atoms(proof, &enc))
}

/// Proof-producing rational `Rat.le`/`Rat.lt` procedure. Closed comparisons
/// are decided directly. For open comparisons, cross-multiplication reduces
/// the goal to a Nat polynomial inequality; this proves the important
/// coefficientwise-containment fragment by writing the large side as
/// `small + nonnegative remainder` and using kernel-checked ring normalization.
pub fn rat_order_closed_proof(lhs: &NExpr, rhs: &NExpr, strict: bool) -> Result<NExpr, String> {
    if !strict && lhs == rhs {
        let cross = zmul(num(lhs.clone()), z_of_nat(den(lhs.clone())));
        return Ok(apps(c("Z.le_refl"), &[cross]));
    }
    let mut enc = RatEncode::default();
    let l = enc.rat(lhs)?;
    if l.num.too_large {
        return Err("solve rat: raw product expansion is too large".into());
    }
    let zero_lhs_input = matches!(&l.num.pos, PolyExpr::Const(n) if n.is_zero())
        && matches!(&l.num.neg, PolyExpr::Const(n) if n.is_zero());
    // The square theorem is stated with the canonical `Rat.zero` endpoint.
    // Other zero representatives (for example 0/2) are propositionally equal
    // but not definitionally that endpoint, so they must use the general
    // cross-multiplied proof below rather than this direct application.
    let unit_denominator_input = matches!(&l.den, PolyExpr::Const(n) if *n == BigUint::one());
    if !strict && zero_lhs_input && unit_denominator_input {
        let (rhead, rargs) = nspine(rhs);
        if matches!(&rhead, NExpr::Const(name, _) if name == "Rat.mul")
            && rargs.len() == 2
            && rargs[0] == rargs[1]
        {
            return Ok(apps(c("Rat.square_nonneg"), &[rargs[0].clone()]));
        }
    }
    let square_operand = if !strict && zero_lhs_input {
        let (rhead, rargs) = nspine(rhs);
        if matches!(&rhead, NExpr::Const(name, _) if name == "Rat.mul")
            && rargs.len() == 2
            && rargs[0] == rargs[1]
        {
            Some(rargs[0].clone())
        } else {
            None
        }
    } else {
        None
    };
    let zero_scale = l.den.clone();
    let r = enc.rat(rhs)?;
    if r.num.too_large {
        return Err("solve rat: raw product expansion is too large".into());
    }
    let square_components = if let Some(x) = &square_operand {
        let xq = enc.rat(x)?;
        if xq.num.too_large {
            return Err("solve rat: raw product expansion is too large".into());
        }
        Some((xq.num.pos.clone(), xq.num.neg.clone()))
    } else {
        None
    };
    let (a, b) = qpoly_order_cross(l, r)?;
    let mut small_poly = padd(a.pos.clone(), b.neg.clone());
    let large_poly = padd(b.pos.clone(), a.neg.clone());
    if strict {
        small_poly = padd(small_poly, pk(1));
    }

    if enc.atoms.is_empty() {
        if let (Some(small), Some(large)) = (
            poly_closed_value(&small_poly),
            poly_closed_value(&large_poly),
        ) {
            return nat_le_closed_proof(small, &large);
        }
    }

    if let Some((p, q)) = square_components {
        if let Ok(proof) = nat_scaled_square_ineq_proof(
            &small_poly,
            &large_poly,
            &p,
            &q,
            &zero_scale,
            &enc.vars,
        ) {
            return Ok(wrap_rat_atoms(proof, &enc));
        }
    }

    let small_nf = normalize_limited(&small_poly, ORDER_NORMAL_FORM_LIMIT)
        .map_err(|e| format!("solve rat: {e}"))?;
    let large_nf = normalize_limited(&large_poly, ORDER_NORMAL_FORM_LIMIT)
        .map_err(|e| format!("solve rat: {e}"))?;
    let mut remainder = NormalForm::new();
    for (mon, large_coeff) in &large_nf {
        let small_coeff = small_nf.get(mon).cloned().unwrap_or_else(BigUint::zero);
        if small_coeff.cmp(large_coeff) == std::cmp::Ordering::Greater {
            return Err(
                "solve rat: inequality is outside the coefficientwise ordered-semiring fragment"
                    .into(),
            );
        }
        let diff = large_coeff.sub(&small_coeff);
        if !diff.is_zero() {
            remainder.insert(mon.clone(), diff);
        }
    }
    for mon in small_nf.keys() {
        if !large_nf.contains_key(mon) {
            return Err(
                "solve rat: inequality is outside the coefficientwise ordered-semiring fragment"
                    .into(),
            );
        }
    }

    let rem_poly = normal_form_to_poly(&remainder);
    let mid_poly = padd(small_poly.clone(), rem_poly.clone());
    let eq_proof = crate::poly::poly_identity_proof(&mid_poly, &large_poly, &enc.vars)?;
    let small_n = poly_to_nexpr(&small_poly, &enc.vars);
    let rem_n = poly_to_nexpr(&rem_poly, &enc.vars);
    let mid_n = poly_to_nexpr(&mid_poly, &enc.vars);
    let large_n = poly_to_nexpr(&large_poly, &enc.vars);
    let h_small_mid = apps(c("Nat.le_add_right"), &[small_n.clone(), rem_n]);
    let h_mid_large = nat_le_of_eq(mid_n.clone(), large_n.clone(), eq_proof);
    let proof = apps(
        c("Nat.le_trans"),
        &[small_n, mid_n, large_n, h_small_mid, h_mid_large],
    );
    Ok(wrap_rat_atoms(proof, &enc))
}

fn pi_positive_eps(body: NExpr) -> NExpr {
    pi(
        "eps",
        rat(),
        pi(
            "hvalid",
            rat_valid(v("eps")),
            pi("hpos", rat_lt(rat_zero(), v("eps")), body),
        ),
    )
}
fn lam_positive_eps(body: NExpr) -> NExpr {
    lam(
        "eps",
        rat(),
        lam(
            "hvalid",
            rat_valid(v("eps")),
            lam("hpos", rat_lt(rat_zero(), v("eps")), body),
        ),
    )
}

fn const_seq_cauchy_proof(seq_const: &str) -> NExpr {
    let witness_pred = lam(
        "n0",
        nat(),
        pi(
            "m",
            nat(),
            pi(
                "n",
                nat(),
                pi(
                    "hm",
                    nat_le(v("n0"), v("m")),
                    pi(
                        "hn",
                        nat_le(v("n0"), v("n")),
                        rat_lt(
                            rat_abs(rat_sub(
                                app(c(seq_const), v("m")),
                                app(c(seq_const), v("n")),
                            )),
                            v("eps"),
                        ),
                    ),
                ),
            ),
        ),
    );
    lam_positive_eps(apps(
        cl("Exists.intro", vec![type1()]),
        &[
            nat(),
            witness_pred,
            lit(0),
            lam(
                "m",
                nat(),
                lam(
                    "n",
                    nat(),
                    lam(
                        "hm",
                        nat_le(lit(0), v("m")),
                        lam("hn", nat_le(lit(0), v("n")), v("hpos")),
                    ),
                ),
            ),
        ],
    ))
}

fn const_seq_close_proof(seq_const: &str) -> NExpr {
    let witness_pred = lam(
        "n0",
        nat(),
        pi(
            "n",
            nat(),
            pi(
                "hn",
                nat_le(v("n0"), v("n")),
                rat_lt(
                    rat_abs(rat_sub(
                        app(c(seq_const), v("n")),
                        app(c(seq_const), v("n")),
                    )),
                    v("eps"),
                ),
            ),
        ),
    );
    lam_positive_eps(apps(
        cl("Exists.intro", vec![type1()]),
        &[
            nat(),
            witness_pred,
            lit(0),
            lam("n", nat(), lam("hn", nat_le(lit(0), v("n")), v("hpos"))),
        ],
    ))
}

fn const_seq_valid_proof() -> NExpr {
    lam("n", nat(), app(c("Nat.le.refl"), lit(1)))
}

fn add_def(k: &mut Kernel, name: &str, ty: NExpr, val: NExpr) -> Result<(), String> {
    k.add_definition(
        name,
        &[],
        ty,
        val,
        DeclKind::Definition,
        Reducibility::Regular,
    )
    .map(|_| ())
    .map_err(|e| format!("{name}: {e}"))
}
fn add_thm(k: &mut Kernel, name: &str, ty: NExpr, val: NExpr) -> Result<(), String> {
    k.add_definition(name, &[], ty, val, DeclKind::Theorem, Reducibility::Opaque)
        .map(|_| ())
        .map_err(|e| format!("{name}: {e}"))
}

/// Add the first checked layer of analysis. Everything here is a definition or
/// a theorem with a kernel proof term; no Real/Complex operation is an axiom.
pub(crate) fn bootstrap_z(k: &mut Kernel) -> Result<(), String> {
    // `Z` is the scalable raw-pair integer representation used by the analysis
    // library: `(p, n)` denotes `p - n`. Unlike the normal-form `Int` type,
    // every arithmetic operation is a uniform polynomial in the components,
    // so algebraic rearrangements can be discharged by the proof-producing Nat
    // polynomial normalizer instead of sign-case proof scripts.
    k.add_inductive_block(vec![InductiveSpec {
        name: "Z".to_string(),
        level_params: vec![],
        ty: NExpr::type0(),
        num_params: 0,
        constructors: vec![("Z.mk".to_string(), pi("pos", nat(), pi("neg", nat(), z())))],
    }])
    .map_err(|e| format!("Z: {e}"))?;
    add_def(k, "Z.zero", z(), zmk(lit(0), lit(0)))?;
    add_def(k, "Z.one", z(), zmk(lit(1), lit(0)))?;
    add_def(
        k,
        "Z.add",
        pi("x", z(), pi("y", z(), z())),
        lam(
            "x",
            z(),
            lam(
                "y",
                z(),
                zmk(
                    nat_add(zpos(v("x")), zpos(v("y"))),
                    nat_add(znegpart(v("x")), znegpart(v("y"))),
                ),
            ),
        ),
    )?;
    add_def(
        k,
        "Z.neg",
        pi("x", z(), z()),
        lam("x", z(), zmk(znegpart(v("x")), zpos(v("x")))),
    )?;
    add_def(
        k,
        "Z.sub",
        pi("x", z(), pi("y", z(), z())),
        lam(
            "x",
            z(),
            lam("y", z(), zadd(v("x"), app(c("Z.neg"), v("y")))),
        ),
    )?;
    add_def(
        k,
        "Z.mul",
        pi("x", z(), pi("y", z(), z())),
        lam(
            "x",
            z(),
            lam(
                "y",
                z(),
                zmk(
                    nat_add(
                        nat_mul(zpos(v("x")), zpos(v("y"))),
                        nat_mul(znegpart(v("x")), znegpart(v("y"))),
                    ),
                    nat_add(
                        nat_mul(zpos(v("x")), znegpart(v("y"))),
                        nat_mul(znegpart(v("x")), zpos(v("y"))),
                    ),
                ),
            ),
        ),
    )?;

    add_def(
        k,
        "Z.ofNat",
        pi("n", nat(), z()),
        lam("n", nat(), zmk(v("n"), lit(0))),
    )?;
    add_def(
        k,
        "Z.eqv",
        pi("x", z(), pi("y", z(), NExpr::prop())),
        lam(
            "x",
            z(),
            lam(
                "y",
                z(),
                eq1(
                    nat(),
                    nat_add(zpos(v("x")), znegpart(v("y"))),
                    nat_add(zpos(v("y")), znegpart(v("x"))),
                ),
            ),
        ),
    )?;

    add_def(
        k,
        "Z.le",
        pi("x", z(), pi("y", z(), NExpr::prop())),
        lam(
            "x",
            z(),
            lam(
                "y",
                z(),
                nat_le(
                    nat_add(zpos(v("x")), znegpart(v("y"))),
                    nat_add(zpos(v("y")), znegpart(v("x"))),
                ),
            ),
        ),
    )?;
    // Reflexivity of raw-pair integer order is definitionally reflexivity of
    // the single Nat sum appearing on both sides.
    add_thm(
        k,
        "Z.le_refl",
        pi("x", z(), zle(v("x"), v("x"))),
        lam(
            "x",
            z(),
            apps(
                c("Nat.le.refl"),
                &[nat_add(zpos(v("x")), znegpart(v("x")))],
            ),
        ),
    )?;

    add_def(
        k,
        "Z.lt",
        pi("x", z(), pi("y", z(), NExpr::prop())),
        lam(
            "x",
            z(),
            lam("y", z(), zle(zadd(v("x"), c("Z.one")), v("y"))),
        ),
    )?;

    add_thm(
        k,
        "Z.le_congr_left",
        pi(
            "a",
            z(),
            pi(
                "b",
                z(),
                pi(
                    "c",
                    z(),
                    pi(
                        "heq",
                        zeqv(v("a"), v("b")),
                        pi(
                            "hle",
                            zle(v("a"), v("c")),
                            zle(v("b"), v("c")),
                        ),
                    ),
                ),
            ),
        ),
        lam(
            "a",
            z(),
            lam(
                "b",
                z(),
                lam(
                    "c",
                    z(),
                    lam(
                        "heq",
                        zeqv(v("a"), v("b")),
                        lam(
                            "hle",
                            zle(v("a"), v("c")),
                            apps(
                                c("Nat.zle_congr_core"),
                                &[
                                    zpos(v("a")),
                                    zpos(v("b")),
                                    zpos(v("c")),
                                    znegpart(v("a")),
                                    znegpart(v("b")),
                                    znegpart(v("c")),
                                    v("heq"),
                                    v("hle"),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )?;

    add_thm(
        k,
        "Z.add_one_eqv_congr_left",
        pi(
            "a",
            z(),
            pi(
                "b",
                z(),
                pi(
                    "heq",
                    zeqv(v("a"), v("b")),
                    zeqv(zadd(v("a"), c("Z.one")), zadd(v("b"), c("Z.one"))),
                ),
            ),
        ),
        lam(
            "a",
            z(),
            lam(
                "b",
                z(),
                lam(
                    "heq",
                    zeqv(v("a"), v("b")),
                    apps(
                        c("Nat.zsucc_eqv_core"),
                        &[zpos(v("a")), zpos(v("b")), znegpart(v("a")), znegpart(v("b")), v("heq")],
                    ),
                ),
            ),
        ),
    )?;

    add_thm(
        k,
        "Z.lt_congr_left",
        pi(
            "a",
            z(),
            pi(
                "b",
                z(),
                pi(
                    "c",
                    z(),
                    pi(
                        "heq",
                        zeqv(v("a"), v("b")),
                        pi(
                            "hlt",
                            zlt(v("a"), v("c")),
                            zlt(v("b"), v("c")),
                        ),
                    ),
                ),
            ),
        ),
        lam(
            "a",
            z(),
            lam(
                "b",
                z(),
                lam(
                    "c",
                    z(),
                    lam(
                        "heq",
                        zeqv(v("a"), v("b")),
                        lam(
                            "hlt",
                            zlt(v("a"), v("c")),
                            apps(
                                c("Z.le_congr_left"),
                                &[
                                    zadd(v("a"), c("Z.one")),
                                    zadd(v("b"), c("Z.one")),
                                    v("c"),
                                    apps(c("Z.add_one_eqv_congr_left"), &[v("a"), v("b"), v("heq")]),
                                    v("hlt"),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )?;
    add_def(
        k,
        "Z.abs",
        pi("x", z(), z()),
        lam(
            "x",
            z(),
            app(
                c("Z.ofNat"),
                nat_add(
                    apps(c("Nat.sub"), &[zpos(v("x")), znegpart(v("x"))]),
                    apps(c("Nat.sub"), &[znegpart(v("x")), zpos(v("x"))]),
                ),
            ),
        ),
    )?;

    // Negation swaps the two truncated differences in the symmetric raw-pair
    // absolute value, so abs_neg is just commutativity of their Nat sum.
    let abs_neg_body = {
        let p = zpos(v("x"));
        let n = znegpart(v("x"));
        let forward = apps(c("Nat.sub"), &[p.clone(), n.clone()]);
        let backward = apps(c("Nat.sub"), &[n, p]);
        let hcomm = apps(c("Nat.add_comm"), &[backward.clone(), forward.clone()]);
        apps(
            c("congrArg"),
            &[
                nat(),
                z(),
                c("Z.ofNat"),
                nat_add(backward.clone(), forward.clone()),
                nat_add(forward, backward),
                hcomm,
            ],
        )
    };
    add_thm(
        k,
        "Z.abs_neg",
        pi(
            "x",
            z(),
            eq1(
                z(),
                app(c("Z.abs"), app(c("Z.neg"), v("x"))),
                app(c("Z.abs"), v("x")),
            ),
        ),
        lam("x", z(), abs_neg_body),
    )?;

    Ok(())
}

/// Add the first checked layer of analysis. Everything here is a definition or
/// a theorem with a kernel proof term; no Real/Complex operation is an axiom.
pub fn bootstrap_real(k: &mut Kernel) -> Result<(), String> {
    add_def(k, "Int.zero", int(), int_of_nat(lit(0)))?;
    add_def(k, "Int.one", int(), int_of_nat(lit(1)))?;

    // Int.abs by constructor case split.
    add_def(
        k,
        "Int.abs",
        pi("x", int(), int()),
        lam(
            "x",
            int(),
            apps(
                cl("Int.rec", vec![type1()]),
                &[
                    lam("_", int(), int()),
                    lam("n", nat(), int_of_nat(v("n"))),
                    lam("n", nat(), int_of_nat(app(c("Nat.succ"), v("n")))),
                    v("x"),
                ],
            ),
        ),
    )?;

    add_def(
        k,
        "Int.sub",
        pi("x", int(), pi("y", int(), int())),
        lam(
            "x",
            int(),
            lam("y", int(), int_add(v("x"), app(c("Int.neg"), v("y")))),
        ),
    )?;

    // First integer algebra lemma, proved by induction on the two integer
    // constructors. The nonnegative case uses the corresponding Nat lemma plus
    // constructor congruence; the negative case is definitional.
    let int_add_zero_ty = pi(
        "x",
        int(),
        eq1(int(), int_add(v("x"), c("Int.zero")), v("x")),
    );
    let ofnat_case = lam(
        "n",
        nat(),
        apps(
            c("congrArg"),
            &[
                nat(),
                int(),
                lam("m", nat(), int_of_nat(v("m"))),
                nat_add(v("n"), lit(0)),
                v("n"),
                app(c("Nat.add_zero"), v("n")),
            ],
        ),
    );
    let int_add_zero_proof = lam(
        "x",
        int(),
        apps(
            cl("Int.rec", vec![Level::Zero]),
            &[
                lam(
                    "x2",
                    int(),
                    eq1(int(), int_add(v("x2"), c("Int.zero")), v("x2")),
                ),
                ofnat_case,
                lam("n", nat(), refl1(int(), app(c("Int.negSucc"), v("n")))),
                v("x"),
            ],
        ),
    );
    add_thm(k, "Int.add_zero", int_add_zero_ty, int_add_zero_proof)?;

    // Multiplicative right identity for integers. Both constructor cases
    // reduce to the corresponding Nat identity under a constructor/context map.
    let int_mul_one_ty = pi(
        "x",
        int(),
        eq1(int(), apps(c("Int.mul"), &[v("x"), c("Int.one")]), v("x")),
    );
    let mul_one_ofnat = lam(
        "n",
        nat(),
        apps(
            c("congrArg"),
            &[
                nat(),
                int(),
                lam("m", nat(), int_of_nat(v("m"))),
                nat_mul(v("n"), lit(1)),
                v("n"),
                app(c("Nat.mul_one"), v("n")),
            ],
        ),
    );
    let mul_one_negsucc = lam(
        "n",
        nat(),
        apps(
            c("congrArg"),
            &[
                nat(),
                int(),
                lam("m", nat(), apps(c("Int.ofDiff"), &[lit(0), v("m")])),
                nat_mul(nat_succ(v("n")), lit(1)),
                nat_succ(v("n")),
                app(c("Nat.mul_one"), nat_succ(v("n"))),
            ],
        ),
    );
    let int_mul_one_proof = lam(
        "x",
        int(),
        apps(
            cl("Int.rec", vec![Level::Zero]),
            &[
                lam(
                    "x2",
                    int(),
                    eq1(int(), apps(c("Int.mul"), &[v("x2"), c("Int.one")]), v("x2")),
                ),
                mul_one_ofnat,
                mul_one_negsucc,
                v("x"),
            ],
        ),
    );
    add_thm(k, "Int.mul_one", int_mul_one_ty, int_mul_one_proof)?;

    // Integer addition commutes. The mixed-sign cases are definitional; the
    // same-sign cases delegate their Nat obligations to the proof-producing
    // polynomial normalizer rather than hand-written rearrangement chains.
    let comm_vars = vec!["a".to_string(), "b".to_string()];
    let pos_pos = lam(
        "a",
        nat(),
        lam(
            "b",
            nat(),
            apps(
                c("congrArg"),
                &[
                    nat(),
                    int(),
                    lam("z", nat(), int_of_nat(v("z"))),
                    nat_add(v("a"), v("b")),
                    nat_add(v("b"), v("a")),
                    nat_poly_proof(&comm_vars, padd(pv(0), pv(1)), padd(pv(1), pv(0)))?,
                ],
            ),
        ),
    );
    let neg_neg = lam(
        "a",
        nat(),
        lam(
            "b",
            nat(),
            apps(
                c("congrArg"),
                &[
                    nat(),
                    int(),
                    lam("z", nat(), app(c("Int.negSucc"), v("z"))),
                    nat_add(v("a"), nat_succ(v("b"))),
                    nat_add(v("b"), nat_succ(v("a"))),
                    nat_poly_proof(
                        &comm_vars,
                        padd(pv(0), padd(pk(1), pv(1))),
                        padd(pv(1), padd(pk(1), pv(0))),
                    )?,
                ],
            ),
        ),
    );
    // The positive/positive case above is not definitional, so replace its
    // placeholder reflexive leaf with the polynomial-backed proof.
    let pos_case = lam(
        "a",
        nat(),
        apps(
            cl("Int.rec", vec![Level::Zero]),
            &[
                lam(
                    "y2",
                    int(),
                    eq1(
                        int(),
                        int_add(int_of_nat(v("a")), v("y2")),
                        int_add(v("y2"), int_of_nat(v("a"))),
                    ),
                ),
                app(pos_pos.clone(), v("a")),
                lam(
                    "b",
                    nat(),
                    refl1(int(), apps(c("Int.ofDiff"), &[v("a"), nat_succ(v("b"))])),
                ),
                v("y"),
            ],
        ),
    );
    let neg_case = lam(
        "a",
        nat(),
        apps(
            cl("Int.rec", vec![Level::Zero]),
            &[
                lam(
                    "y2",
                    int(),
                    eq1(
                        int(),
                        int_add(app(c("Int.negSucc"), v("a")), v("y2")),
                        int_add(v("y2"), app(c("Int.negSucc"), v("a"))),
                    ),
                ),
                lam(
                    "b",
                    nat(),
                    refl1(int(), apps(c("Int.ofDiff"), &[v("b"), nat_succ(v("a"))])),
                ),
                app(neg_neg.clone(), v("a")),
                v("y"),
            ],
        ),
    );
    let int_add_comm_proof = lam(
        "x",
        int(),
        lam(
            "y",
            int(),
            apps(
                cl("Int.rec", vec![Level::Zero]),
                &[
                    lam(
                        "x2",
                        int(),
                        eq1(int(), int_add(v("x2"), v("y")), int_add(v("y"), v("x2"))),
                    ),
                    pos_case,
                    neg_case,
                    v("x"),
                ],
            ),
        ),
    );
    add_thm(
        k,
        "Int.add_comm",
        pi(
            "x",
            int(),
            pi(
                "y",
                int(),
                eq1(int(), int_add(v("x"), v("y")), int_add(v("y"), v("x"))),
            ),
        ),
        int_add_comm_proof,
    )?;

    // Basic rational constants and operations. `Rat` is represented as a raw
    // numerator/denominator pair, so comparisons must use `Rat.lt`/`Rat.le`;
    // raw definitional equality is intentionally not rational equality.
    add_def(k, "Rat.zero", rat(), rat_mk(z_of_nat(lit(0)), lit(1)))?;
    add_def(k, "Rat.one", rat(), rat_mk(z_of_nat(lit(1)), lit(1)))?;
    add_def(
        k,
        "Rat.ofNat",
        pi("n", nat(), rat()),
        lam("n", nat(), rat_mk(z_of_nat(v("n")), lit(1))),
    )?;
    add_def(
        k,
        "Rat.neg",
        pi("x", rat(), rat()),
        lam(
            "x",
            rat(),
            rat_mk(app(c("Z.neg"), num(v("x"))), den(v("x"))),
        ),
    )?;
    add_def(
        k,
        "Rat.sub",
        pi("x", rat(), pi("y", rat(), rat())),
        lam(
            "x",
            rat(),
            lam("y", rat(), rat_add(v("x"), rat_neg(v("y")))),
        ),
    )?;
    {
        let body = rat_neg_sub_raw_eq_proof()?;
        add_thm(
            k,
            "Rat.neg_sub_eq",
            pi(
                "a",
                rat(),
                pi(
                    "b",
                    rat(),
                    eq1(
                        rat(),
                        rat_sub(rat_neg(v("a")), rat_neg(v("b"))),
                        rat_sub(v("b"), v("a")),
                    ),
                ),
            ),
            lam("a", rat(), lam("b", rat(), body)),
        )?;
    }
    // Reciprocal and division on valid nonzero representatives. The sign is
    // Reciprocal and division on valid nonzero representatives. The sign is
    // always carried by the numerator, keeping denominators positive naturals.
    add_def(
        k,
        "Rat.inv",
        pi("x", rat(), rat()),
        lam(
            "x",
            rat(),
            apps(
                cl("Int.rec", vec![type1()]),
                &[
                    lam("_", int(), rat()),
                    lam("n", nat(), rat_mk(z_of_nat(den(v("x"))), v("n"))),
                    lam(
                        "n",
                        nat(),
                        rat_mk(app(c("Z.neg"), z_of_nat(den(v("x")))), nat_succ(v("n"))),
                    ),
                    z_to_int(num(v("x"))),
                ],
            ),
        ),
    )?;
    add_def(
        k,
        "Rat.div",
        pi("x", rat(), pi("y", rat(), rat())),
        lam(
            "x",
            rat(),
            lam(
                "y",
                rat(),
                apps(c("Rat.mul"), &[v("x"), app(c("Rat.inv"), v("y"))]),
            ),
        ),
    )?;

    add_def(
        k,
        "Rat.abs",
        pi("x", rat(), rat()),
        lam(
            "x",
            rat(),
            rat_mk(app(c("Z.abs"), num(v("x"))), den(v("x"))),
        ),
    )?;

    // Rational equality as cross-multiplication of representatives. Unlike
    // raw structural equality, this identifies 1/2 with 2/4; it is the correct
    // equality relation for valid representatives.
    add_def(
        k,
        "Rat.eqv",
        pi("x", rat(), pi("y", rat(), NExpr::prop())),
        lam(
            "x",
            rat(),
            lam(
                "y",
                rat(),
                zeqv(
                    zmul(num(v("x")), z_of_nat(den(v("y")))),
                    zmul(num(v("y")), z_of_nat(den(v("x")))),
                ),
            ),
        ),
    )?;

    // Absolute value is invariant under rational negation. The numerator
    // equality is lifted through the fixed denominator and then converted to
    // rational setoid equality.
    let rat_abs_neg_body = {
        let zlhs = app(c("Z.abs"), app(c("Z.neg"), num(v("x"))));
        let zrhs = app(c("Z.abs"), num(v("x")));
        let hz = apps(c("Z.abs_neg"), &[num(v("x"))]);
        let lift = lam("z", z(), rat_mk(v("z"), den(v("x"))));
        let heq = apps(c("congrArg"), &[z(), rat(), lift, zlhs, zrhs, hz]);
        rat_eqv_of_eq(rat_abs(rat_neg(v("x"))), rat_abs(v("x")), heq)
    };
    add_thm(
        k,
        "Rat.abs_neg",
        pi(
            "x",
            rat(),
            rat_eqv(rat_abs(rat_neg(v("x"))), rat_abs(v("x"))),
        ),
        lam("x", rat(), rat_abs_neg_body),
    )?;

    // A valid rational representative has a positive denominator. Keeping
    // this as data in Cauchy reals prevents zero-denominator junk values from
    // entering the analysis development.
    add_def(
        k,
        "Rat.valid",
        pi("x", rat(), NExpr::prop()),
        lam("x", rat(), nat_le(lit(1), den(v("x")))),
    )?;

    // Validity is compatible with the arithmetic operations. For addition
    // and multiplication the output denominator is the product of the input
    // denominators; negation preserves it definitionally.
    for (thm_name, op_name) in [("Rat.add_valid", "Rat.add"), ("Rat.mul_valid", "Rat.mul")] {
        let ty = pi(
            "x",
            rat(),
            pi(
                "y",
                rat(),
                pi(
                    "hx",
                    rat_valid(v("x")),
                    pi(
                        "hy",
                        rat_valid(v("y")),
                        rat_valid(apps(c(op_name), &[v("x"), v("y")])),
                    ),
                ),
            ),
        );
        let val = lam(
            "x",
            rat(),
            lam(
                "y",
                rat(),
                lam(
                    "hx",
                    rat_valid(v("x")),
                    lam(
                        "hy",
                        rat_valid(v("y")),
                        apps(
                            c("Nat.one_le_mul"),
                            &[den(v("x")), den(v("y")), v("hx"), v("hy")],
                        ),
                    ),
                ),
            ),
        );
        add_thm(k, thm_name, ty, val)?;
    }
    add_thm(
        k,
        "Rat.neg_valid",
        pi("x", rat(), pi("hx", rat_valid(v("x")), rat_valid(rat_neg(v("x"))))),
        lam(
            "x",
            rat(),
            lam("hx", rat_valid(v("x")), v("hx")),
        ),
    )?;

    // Strict integer and rational order in common-denominator form.
    add_def(
        k,
        "Int.lt",
        pi("x", int(), pi("y", int(), NExpr::prop())),
        lam(
            "x",
            int(),
            lam(
                "y",
                int(),
                apps(
                    c("Int.le"),
                    &[apps(c("Int.add"), &[v("x"), c("Int.one")]), v("y")],
                ),
            ),
        ),
    )?;
    add_def(
        k,
        "Rat.lt",
        pi("x", rat(), pi("y", rat(), NExpr::prop())),
        lam(
            "x",
            rat(),
            lam(
                "y",
                rat(),
                zlt(
                    zmul(num(v("x")), z_of_nat(den(v("y")))),
                    zmul(num(v("y")), z_of_nat(den(v("x")))),
                ),
            ),
        ),
    )?;

    add_thm(
        k,
        "Rat.lt_eq_congr_left",
        pi(
            "a",
            rat(),
            pi(
                "b",
                rat(),
                pi(
                    "c",
                    rat(),
                    pi(
                        "heq",
                        eq1(rat(), v("a"), v("b")),
                        pi(
                            "hlt",
                            rat_lt(v("a"), v("c")),
                            rat_lt(v("b"), v("c")),
                        ),
                    ),
                ),
            ),
        ),
        lam(
            "a",
            rat(),
            lam(
                "b",
                rat(),
                lam(
                    "c",
                    rat(),
                    lam(
                        "heq",
                        eq1(rat(), v("a"), v("b")),
                        lam(
                            "hlt",
                            rat_lt(v("a"), v("c")),
                            apps(
                                cl("Eq.rec", vec![type1(), Level::Zero]),
                                &[
                                    rat(),
                                    v("a"),
                                    lam(
                                        "m",
                                        rat(),
                                        lam(
                                            "_h",
                                            eq1(rat(), v("a"), v("m")),
                                            rat_lt(v("m"), v("c")),
                                        ),
                                    ),
                                    v("hlt"),
                                    v("b"),
                                    v("heq"),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )?;

    // Unconditional nonlinear Nat fact used by the rational square solver.
    // The case split is kernel-checked once here; solver-generated proofs then
    // instantiate this theorem instead of embedding the induction every time.
    {
        let vars = vec!["a".to_string(), "b".to_string()];
        let pa = pv(0);
        let pb = pv(1);
        let body = nat_two_mul_le_add_squares_direct_proof(&pa, &pb, &vars)?;
        let lhs = nat_mul(nat_mul(lit(2), v("a")), v("b"));
        let rhs = nat_add(nat_mul(v("a"), v("a")), nat_mul(v("b"), v("b")));
        add_thm(
            k,
            "Nat.two_mul_le_add_squares",
            pi("a", nat(), pi("b", nat(), nat_le(lhs, rhs))),
            lam("a", nat(), lam("b", nat(), body)),
        )?;
    }

    // Basic order facts exported for later Cauchy proofs. The proof terms are
    // generated by the same coefficientwise ordered-semiring solver, but are
    // kernel-checked here once and then reused as ordinary theorems.
    let xexpr = v("x");
    let le_refl_body = rat_order_closed_proof(&xexpr, &xexpr, false)?;
    add_thm(
        k,
        "Rat.le_refl",
        pi("x", rat(), rat_le(v("x"), v("x"))),
        lam("x", rat(), le_refl_body),
    )?;
    let abs_nonneg_body = rat_order_closed_proof(&rat_zero(), &rat_abs(v("x")), false)?;
    add_thm(
        k,
        "Rat.abs_nonneg",
        pi("x", rat(), rat_le(rat_zero(), rat_abs(v("x")))),
        lam("x", rat(), abs_nonneg_body),
    )?;
    let square_nonneg_body = rat_square_nonneg_direct_proof(&xexpr)?;
    add_thm(
        k,
        "Rat.square_nonneg",
        pi("x", rat(), rat_le(rat_zero(), rat_mul(v("x"), v("x")))),
        lam("x", rat(), square_nonneg_body),
    )?;

    // Cauchy sequences of rationals:
    // forall valid eps > 0, exists N, forall m n >= N, |seq m - seq n| < eps.
    let cauchy_pred = lam(
        "seq",
        rat_seq_ty(),
        pi_positive_eps(exists_nat(lam(
            "n0",
            nat(),
            pi(
                "m",
                nat(),
                pi(
                    "n",
                    nat(),
                    pi(
                        "hm",
                        nat_le(v("n0"), v("m")),
                        pi(
                            "hn",
                            nat_le(v("n0"), v("n")),
                            rat_lt(
                                rat_abs(rat_sub(app(v("seq"), v("m")), app(v("seq"), v("n")))),
                                v("eps"),
                            ),
                        ),
                    ),
                ),
            ),
        ))),
    );
    add_def(
        k,
        "Real.isCauchy",
        pi("seq", rat_seq_ty(), NExpr::prop()),
        cauchy_pred,
    )?;

    // A real number is a Cauchy sequence bundled with its correctness proof.
    let real_ctor_ty = pi(
        "seq",
        rat_seq_ty(),
        pi(
            "valid",
            pi("n", nat(), rat_valid(app(v("seq"), v("n")))),
            pi("cauchy", app(c("Real.isCauchy"), v("seq")), c("Real")),
        ),
    );
    k.add_inductive_block(vec![InductiveSpec {
        name: "Real".to_string(),
        level_params: Vec::new(),
        ty: NExpr::type0(),
        num_params: 0,
        constructors: vec![("Real.mk".to_string(), real_ctor_ty)],
    }])
    .map_err(|e| e.to_string())?;

    // Eventual-closeness equality of two reals. This is the mathematical
    // equality relation for the setoid of Cauchy sequences.
    let close = |sx: NExpr, sy: NExpr| {
        pi_positive_eps(exists_nat(lam(
            "n0",
            nat(),
            pi(
                "n",
                nat(),
                pi(
                    "hn",
                    nat_le(v("n0"), v("n")),
                    rat_lt(
                        rat_abs(rat_sub(app(sx.clone(), v("n")), app(sy.clone(), v("n")))),
                        v("eps"),
                    ),
                ),
            ),
        )))
    };
    add_def(
        k,
        "Real.eq",
        pi("x", c("Real"), pi("y", c("Real"), NExpr::prop())),
        lam(
            "x",
            c("Real"),
            lam("y", c("Real"), close(real_seq(v("x")), real_seq(v("y")))),
        ),
    )?;

    // Pointwise arithmetic on Cauchy representative sequences. Their
    // denominator-validity proofs are independent of convergence and already
    // kernel-checkable; the convergence proofs are the ordered-field layer.
    let seq_valid_ty = |seq: NExpr| pi("n", nat(), rat_valid(app(seq, v("n"))));
    add_def(
        k,
        "Real.addSeq",
        pi("x", c("Real"), pi("y", c("Real"), rat_seq_ty())),
        lam(
            "x",
            c("Real"),
            lam(
                "y",
                c("Real"),
                lam(
                    "n",
                    nat(),
                    rat_add(
                        app(real_seq(v("x")), v("n")),
                        app(real_seq(v("y")), v("n")),
                    ),
                ),
            ),
        ),
    )?;
    add_thm(
        k,
        "Real.addSeq_valid",
        pi(
            "x",
            c("Real"),
            pi(
                "y",
                c("Real"),
                pi(
                    "hvx",
                    seq_valid_ty(real_seq(v("x"))),
                    pi(
                        "hvy",
                        seq_valid_ty(real_seq(v("y"))),
                        pi(
                            "n",
                            nat(),
                            rat_valid(app(apps(c("Real.addSeq"), &[v("x"), v("y")]), v("n"))),
                        ),
                    ),
                ),
            ),
        ),
        lam(
            "x",
            c("Real"),
            lam(
                "y",
                c("Real"),
                lam(
                    "hvx",
                    seq_valid_ty(real_seq(v("x"))),
                    lam(
                        "hvy",
                        seq_valid_ty(real_seq(v("y"))),
                        lam(
                            "n",
                            nat(),
                            apps(
                                c("Rat.add_valid"),
                                &[
                                    app(real_seq(v("x")), v("n")),
                                    app(real_seq(v("y")), v("n")),
                                    app(v("hvx"), v("n")),
                                    app(v("hvy"), v("n")),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )?;
    add_def(
        k,
        "Real.mulSeq",
        pi("x", c("Real"), pi("y", c("Real"), rat_seq_ty())),
        lam(
            "x",
            c("Real"),
            lam(
                "y",
                c("Real"),
                lam(
                    "n",
                    nat(),
                    rat_mul(
                        app(real_seq(v("x")), v("n")),
                        app(real_seq(v("y")), v("n")),
                    ),
                ),
            ),
        ),
    )?;
    add_thm(
        k,
        "Real.mulSeq_valid",
        pi(
            "x",
            c("Real"),
            pi(
                "y",
                c("Real"),
                pi(
                    "hvx",
                    seq_valid_ty(real_seq(v("x"))),
                    pi(
                        "hvy",
                        seq_valid_ty(real_seq(v("y"))),
                        pi(
                            "n",
                            nat(),
                            rat_valid(app(apps(c("Real.mulSeq"), &[v("x"), v("y")]), v("n"))),
                        ),
                    ),
                ),
            ),
        ),
        lam(
            "x",
            c("Real"),
            lam(
                "y",
                c("Real"),
                lam(
                    "hvx",
                    seq_valid_ty(real_seq(v("x"))),
                    lam(
                        "hvy",
                        seq_valid_ty(real_seq(v("y"))),
                        lam(
                            "n",
                            nat(),
                            apps(
                                c("Rat.mul_valid"),
                                &[
                                    app(real_seq(v("x")), v("n")),
                                    app(real_seq(v("y")), v("n")),
                                    app(v("hvx"), v("n")),
                                    app(v("hvy"), v("n")),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )?;
    add_def(
        k,
        "Real.negSeq",
        pi("x", c("Real"), rat_seq_ty()),
        lam(
            "x",
            c("Real"),
            lam("n", nat(), rat_neg(app(real_seq(v("x")), v("n")))),
        ),
    )?;
    add_thm(
        k,
        "Real.negSeq_valid",
        pi(
            "x",
            c("Real"),
            pi(
                "hvx",
                seq_valid_ty(real_seq(v("x"))),
                pi(
                    "n",
                    nat(),
                    rat_valid(app(app(c("Real.negSeq"), v("x")), v("n"))),
                ),
            ),
        ),
        lam(
            "x",
            c("Real"),
            lam(
                "hvx",
                seq_valid_ty(real_seq(v("x"))),
                lam(
                    "n",
                    nat(),
                    apps(
                        c("Rat.neg_valid"),
                        &[app(real_seq(v("x")), v("n")), app(v("hvx"), v("n"))],
                    ),
                ),
            ),
        ),
    )?;

    // Negation preserves Cauchy-ness. The raw negated difference is exactly
    // the reversed original difference by `Rat.neg_sub_eq`; swapping the two
    // indices in the original Cauchy witness therefore avoids any ordered
    // setoid congruence here.
    let neg_cauchy_body = {
        let seqx = real_seq(v("x"));
        let negseq = app(c("Real.negSeq"), v("x"));
        let witness_pred = lam(
            "n0",
            nat(),
            pi(
                "m",
                nat(),
                pi(
                    "n",
                    nat(),
                    pi(
                        "hm",
                        nat_le(v("n0"), v("m")),
                        pi(
                            "hn",
                            nat_le(v("n0"), v("n")),
                            rat_lt(
                                rat_abs(rat_sub(app(seqx.clone(), v("m")), app(seqx.clone(), v("n")))),
                                v("eps"),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let neg_witness_pred = lam(
            "n0",
            nat(),
            pi(
                "m",
                nat(),
                pi(
                    "n",
                    nat(),
                    pi(
                        "hm",
                        nat_le(v("n0"), v("m")),
                        pi(
                            "hn",
                            nat_le(v("n0"), v("n")),
                            rat_lt(
                                rat_abs(rat_sub(app(negseq.clone(), v("m")), app(negseq.clone(), v("n")))),
                                v("eps"),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let target_exists = exists_nat(neg_witness_pred.clone());
        let minor = lam(
            "n0",
            nat(),
            lam(
                "hw",
                app(witness_pred.clone(), v("n0")),
                {
                    let close_proof = lam(
                        "m",
                        nat(),
                        lam(
                            "n",
                            nat(),
                            lam(
                                "hm",
                                nat_le(v("n0"), v("m")),
                                lam(
                                    "hn",
                                    nat_le(v("n0"), v("n")),
                                    {
                                        let xm = app(seqx.clone(), v("m"));
                                        let xn = app(seqx.clone(), v("n"));
                                        let nm = app(negseq.clone(), v("m"));
                                        let nn = app(negseq.clone(), v("n"));
                                        let horig = apps(
                                            v("hw"),
                                            &[v("n"), v("m"), v("hn"), v("hm")],
                                        );
                                        let diff_neg = rat_sub(nm, nn);
                                        let diff_orig = rat_sub(xn.clone(), xm.clone());
                                        let heqdiff = apps(c("Rat.neg_sub_eq"), &[xm, xn]);
                                        let heqabs = congr1(
                                            rat(),
                                            rat(),
                                            c("Rat.abs"),
                                            diff_neg.clone(),
                                            diff_orig.clone(),
                                            heqdiff,
                                        );
                                        let heqabs_rev = apps(
                                            cl("Eq.symm", vec![type1()]),
                                            &[rat(), rat_abs(diff_neg.clone()), rat_abs(diff_orig.clone()), heqabs],
                                        );
                                        apps(
                                            c("Rat.lt_eq_congr_left"),
                                            &[
                                                rat_abs(diff_orig),
                                                rat_abs(diff_neg),
                                                v("eps"),
                                                heqabs_rev,
                                                horig,
                                            ],
                                        )
                                    },
                                ),
                            ),
                        ),
                    );
                    apps(
                        cl("Exists.intro", vec![type1()]),
                        &[nat(), neg_witness_pred.clone(), v("n0"), close_proof],
                    )
                },
            ),
        );
        let elim_motive = lam(
            "_witness",
            exists_nat(witness_pred.clone()),
            target_exists.clone(),
        );
        lam_positive_eps({
            let horig_exists = apps(
                real_cauchy(v("x")),
                &[v("eps"), v("hvalid"), v("hpos")],
            );
            apps(
                cl("Exists.rec", vec![type1(), Level::Zero]),
                &[nat(), witness_pred, elim_motive, minor, horig_exists],
            )
        })
    };
    add_thm(
        k,
        "Real.negSeq_cauchy",
        pi("x", c("Real"), app(c("Real.isCauchy"), app(c("Real.negSeq"), v("x")))),
        lam("x", c("Real"), neg_cauchy_body),
    )?;

    add_def(
        k,
        "Real.neg",
        pi("x", c("Real"), c("Real")),
        lam(
            "x",
            c("Real"),
            apps(
                c("Real.mk"),
                &[
                    app(c("Real.negSeq"), v("x")),
                    apps(c("Real.negSeq_valid"), &[v("x"), real_valid(v("x"))]),
                    apps(c("Real.negSeq_cauchy"), &[v("x")]),
                ],
            ),
        ),
    )?;

    // The zero sequence and its Cauchy proof. After the sequence/recursion
    // definitions unfold, the remaining obligation is exactly `0 < eps`, so
    // the positivity hypothesis itself closes every arithmetic branch.
    add_def(k, "Real.zeroSeq", rat_seq_ty(), lam("_", nat(), rat_zero()))?;

    let zero_proof = const_seq_cauchy_proof("Real.zeroSeq");
    add_thm(
        k,
        "Real.zeroSeq_valid",
        pi("n", nat(), rat_valid(app(c("Real.zeroSeq"), v("n")))),
        const_seq_valid_proof(),
    )?;
    add_thm(
        k,
        "Real.zeroSeq_cauchy",
        app(c("Real.isCauchy"), c("Real.zeroSeq")),
        zero_proof,
    )?;
    add_def(
        k,
        "Real.zero",
        c("Real"),
        apps(
            c("Real.mk"),
            &[
                c("Real.zeroSeq"),
                c("Real.zeroSeq_valid"),
                c("Real.zeroSeq_cauchy"),
            ],
        ),
    )?;

    add_thm(
        k,
        "Real.eq_zero_zero",
        apps(c("Real.eq"), &[c("Real.zero"), c("Real.zero")]),
        const_seq_close_proof("Real.zeroSeq"),
    )?;

    add_def(
        k,
        "Real.oneSeq",
        rat_seq_ty(),
        lam("_", nat(), c("Rat.one")),
    )?;
    add_thm(
        k,
        "Real.oneSeq_valid",
        pi("n", nat(), rat_valid(app(c("Real.oneSeq"), v("n")))),
        const_seq_valid_proof(),
    )?;
    add_thm(
        k,
        "Real.oneSeq_cauchy",
        app(c("Real.isCauchy"), c("Real.oneSeq")),
        const_seq_cauchy_proof("Real.oneSeq"),
    )?;
    add_def(
        k,
        "Real.one",
        c("Real"),
        apps(
            c("Real.mk"),
            &[
                c("Real.oneSeq"),
                c("Real.oneSeq_valid"),
                c("Real.oneSeq_cauchy"),
            ],
        ),
    )?;

    // Complex numbers are ordered pairs of real parts. Arithmetic operations
    // arrive after the corresponding Cauchy-sequence operations are proved.
    let complex_ctor_ty = pi("re", c("Real"), pi("im", c("Real"), c("Complex")));
    k.add_inductive_block(vec![InductiveSpec {
        name: "Complex".to_string(),
        level_params: Vec::new(),
        ty: NExpr::type0(),
        num_params: 0,
        constructors: vec![("Complex.mk".to_string(), complex_ctor_ty)],
    }])
    .map_err(|e| e.to_string())?;
    add_def(
        k,
        "Complex.re",
        pi("z", c("Complex"), c("Real")),
        lam("z", c("Complex"), complex_proj(v("z"), 0)),
    )?;
    add_def(
        k,
        "Complex.im",
        pi("z", c("Complex"), c("Real")),
        lam("z", c("Complex"), complex_proj(v("z"), 1)),
    )?;
    add_def(
        k,
        "Complex.zero",
        c("Complex"),
        apps(c("Complex.mk"), &[c("Real.zero"), c("Real.zero")]),
    )?;
    add_def(
        k,
        "Complex.i",
        c("Complex"),
        apps(c("Complex.mk"), &[c("Real.zero"), c("Real.one")]),
    )?;

    add_thm(
        k,
        "Complex.zero_re",
        eq1(
            c("Real"),
            app(c("Complex.re"), c("Complex.zero")),
            c("Real.zero"),
        ),
        refl1(c("Real"), c("Real.zero")),
    )?;
    add_thm(
        k,
        "Complex.zero_im",
        eq1(
            c("Real"),
            app(c("Complex.im"), c("Complex.zero")),
            c("Real.zero"),
        ),
        refl1(c("Real"), c("Real.zero")),
    )?;
    add_thm(
        k,
        "Complex.i_re",
        eq1(
            c("Real"),
            app(c("Complex.re"), c("Complex.i")),
            c("Real.zero"),
        ),
        refl1(c("Real"), c("Real.zero")),
    )?;
    add_thm(
        k,
        "Complex.i_im",
        eq1(
            c("Real"),
            app(c("Complex.im"), c("Complex.i")),
            c("Real.one"),
        ),
        refl1(c("Real"), c("Real.one")),
    )?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{nat_square_ineq_proof, padd, pmul, pv};
    use crate::bootstrap_kernel;
    use crate::poly::PolyExpr;

    #[test]
    fn square_fragment_respects_normal_form_limit() {
        let vars: Vec<String> = (0..12).map(|i| format!("x{i}")).collect();
        let mut wide = padd(pv(0), PolyExpr::konst(1));
        for i in 1..12 {
            wide = pmul(wide, padd(pv(i), PolyExpr::konst(1)));
        }
        let small = pmul(pmul(PolyExpr::konst(2), wide.clone()), pv(12));
        let large = padd(pmul(wide.clone(), wide), pmul(pv(12), pv(12)));
        let err = nat_square_ineq_proof(&small, &large, &small, &large, &vars)
            .expect_err("oversized square normal form must be rejected");
        assert!(err.contains("expansion limit"), "unexpected error: {err}");
    }

    #[test]
    fn bootstrap_includes_checked_real_zero() {
        let k = bootstrap_kernel().expect("stdlib bootstrap");
        for name in [
            "Int.sub",
            "Rat.div",
            "Rat.eqv",
            "Int.add_zero",
            "Int.mul_one",
            "Int.add_comm",
            "Real.isCauchy",
            "Real",
            "Real.zeroSeq_valid",
            "Real.zeroSeq_cauchy",
            "Real.zero",
            "Real.eq_zero_zero",
            "Real.one",
            "Complex.zero",
            "Complex.i",
            "Complex.zero_re",
            "Complex.i_im",
        ] {
            assert!(k.lookup_decl(name).is_some(), "missing {name}");
        }
    }
}
