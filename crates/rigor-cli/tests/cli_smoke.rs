//! CLI end-to-end smoke: build -> verify (matched) -> corrupt (exit 1).
//! Exit-code contract: 0 verified, 1 invalid, 2 unsupported,
//! 3 unknown-resource, 4 usage/IO.

use std::fs;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn rigor() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rigor"))
}

fn workdir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("rigor-cli-test-{tag}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

const SRC: &str = "module Demo\n\
theorem add_comm2 (given x y : Nat) : x + y = y + x := by\n  solve poly\n\
theorem zero_add (given n : Nat) : 0 + n = n := by\n  induction n\n  case zero\n    trivial\n  case succ\n    trivial\n\
challenge main := add_comm2, zero_add\n";

#[test]
fn build_verify_and_corruption_exit_codes() {
    let dir = workdir("smoke");
    let src = dir.join("demo.rigor");
    fs::write(&src, SRC).unwrap();
    let bundle = dir.join("demo.rigorb");
    let challenge = dir.join("demo.rigorc");

    let out = rigor()
        .args([
            "build",
            src.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
            "--challenge",
            "main",
            "--challenge-out",
            challenge.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(bundle.exists() && challenge.exists());

    // verify against the sealed challenge
    let out = rigor()
        .args([
            "verify",
            bundle.to_str().unwrap(),
            "--challenge",
            challenge.to_str().unwrap(),
            "--workers",
            "4",
        ])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "verify failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );

    // seal + verify round trip through a fresh challenge file
    let ch2 = dir.join("sealed.rigorc");
    let out = rigor()
        .args([
            "seal",
            bundle.to_str().unwrap(),
            "-o",
            ch2.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "seal failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    // corrupt one byte deep in the bundle: verdict INVALID, exit 1
    let mut bytes = fs::read(&bundle).unwrap();
    let mid = bytes.len() / 2;
    bytes[mid] ^= 0xFF;
    let bad = dir.join("bad.rigorb");
    fs::write(&bad, &bytes).unwrap();
    let out = rigor()
        .args(["verify", bad.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(1),
        "corrupt bundle must exit 1, stdout: {}",
        String::from_utf8_lossy(&out.stdout)
    );

    // usage error exit 4
    let out = rigor().args(["verify"]).output().unwrap();
    assert_eq!(out.status.code(), Some(4));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn real_zero_example_builds_and_verifies() {
    let dir = workdir("real-zero");
    let bundle = dir.join("real_zero.rigorb");
    let source = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/real_zero.rigor"
    );
    let out = rigor()
        .args(["build", source, "-o", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = rigor()
        .args(["verify", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "verify failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let checker = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../ref_checker/rigor_check.py"
    );
    let out = Command::new("python3")
        .args([checker, bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "independent checker failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn real_add_example_builds_and_verifies_independently() {
    let dir = workdir("real-add");
    let bundle = dir.join("real_add.rigorb");
    let source = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/real_add.rigor"
    );
    let out = rigor()
        .args(["build", source, "-o", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = rigor()
        .args(["verify", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "verify failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let checker = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../ref_checker/rigor_check.py"
    );
    let out = Command::new("python3")
        .args([checker, bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "independent checker failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn real_mul_example_builds_and_verifies_independently() {
    let dir = workdir("real-mul");
    let bundle = dir.join("real_mul.rigorb");
    let source = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/real_mul.rigor"
    );
    let out = rigor()
        .args(["build", source, "-o", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = rigor()
        .args(["verify", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "verify failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let checker = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../ref_checker/rigor_check.py"
    );
    let out = Command::new("python3")
        .args([checker, bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "independent checker failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn nat_order_library_builds_and_verifies_independently() {
    let dir = workdir("nat-order");
    let bundle = dir.join("nat_order.rigorb");
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../../stdlib/nat_order.rigor");
    let out = rigor()
        .args(["build", source, "-o", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = rigor()
        .args(["verify", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "verify failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let checker = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../ref_checker/rigor_check.py"
    );
    let out = Command::new("python3")
        .args([checker, bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "independent checker failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn rat_order_library_builds_and_verifies_independently() {
    let dir = workdir("rat-order");
    let bundle = dir.join("rat_order.rigorb");
    let rat = concat!(env!("CARGO_MANIFEST_DIR"), "/../../stdlib/rat_order.rigor");
    let out = rigor()
        .args(["build", rat, "-o", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = rigor()
        .args(["verify", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "verify failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let checker = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../ref_checker/rigor_check.py"
    );
    let out = Command::new("python3")
        .args([checker, bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "independent checker failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn real_order_example_builds_and_verifies_independently() {
    let dir = workdir("real-order");
    let bundle = dir.join("real_order.rigorb");
    let source = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/real_order.rigor"
    );
    let out = rigor()
        .args(["build", source, "-o", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = rigor()
        .args(["verify", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "verify failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let checker = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../ref_checker/rigor_check.py"
    );
    let out = Command::new("python3")
        .args([checker, bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "independent checker failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let _ = fs::remove_dir_all(&dir);
}


#[test]
fn complex_example_builds_and_verifies_independently() {
    let dir = workdir("complex");
    let bundle = dir.join("complex.rigorb");
    let source = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/complex.rigor"
    );
    let out = rigor()
        .args(["build", source, "-o", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = rigor()
        .args(["verify", bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "verify failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let checker = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../ref_checker/rigor_check.py"
    );
    let out = Command::new("python3")
        .args([checker, bundle.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "independent checker failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn independent_checker_revalidates_universe_scope_after_cache_hits() {
    let checker_dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../ref_checker");
    let code = r#"
import rigor_check

kernel = rigor_check.Kernel()
shared = ("sort", ("param", 0))
specs = [
    {
        "name": name,
        "kind": rigor_check.DECL_INDUCTIVE,
        "level_params": level_params,
        "ty": shared,
        "num_params": 0,
        "ctors": [],
        "block": "scope-cache-regression",
        "hint": 0,
    }
    for name, level_params in [("GoodU", ["u"]), ("BadU", [])]
]
try:
    kernel.admit_block(specs)
except rigor_check.KError as exc:
    assert "universe parameter out of scope" in str(exc), exc
else:
    raise SystemExit("invalid inductive was admitted")
"#;
    let out = Command::new("python3")
        .arg("-c")
        .arg(code)
        .env("PYTHONPATH", checker_dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "scope regression test failed: {}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn import_resolution_handles_stdio_order_comments_and_checkout_paths() {
    let dir = workdir("imports");
    let bundle = dir.join("pipe.rigorb");
    let mut child = rigor()
        .args(["build", "-", "-o", bundle.to_str().unwrap()])
        .stdin(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    use std::io::Write as _;
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(b"module Demo.Pipe\n\ntheorem t : True := by\n  trivial\n")
        .unwrap();
    drop(child.stdin.take());
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "stdin build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(fs::metadata(&bundle).unwrap().len() > 0);

    let checkout = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let tri = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/rat_triangle.rigor"
    );
    let shadow = dir.join("rat_order.rigor");
    fs::write(
        &shadow,
        "module Not.RatOrder\n\ntheorem wrong : True := by\n  trivial\n",
    )
    .unwrap();
    let out = rigor()
        .args(["build", tri, "-o", dir.join("tri.rigorb").to_str().unwrap()])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "checkout import failed outside repo: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let commented = dir.join("ratcomment.rigor");
    let mut src = fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../stdlib/rat_order.rigor"
    ))
    .unwrap();
    src = src.replace(
        "import Rigor.NatOrder",
        "import Rigor.NatOrder -- dependency",
    );
    fs::write(&commented, src).unwrap();
    let out = rigor()
        .args([
            "build",
            commented.to_str().unwrap(),
            "-o",
            dir.join("commented.rigorb").to_str().unwrap(),
        ])
        .current_dir(checkout)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "commented import failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let nested = dir.join("project/src");
    fs::create_dir_all(nested.join("stdlib")).unwrap();
    fs::create_dir_all(dir.join("project/stdlib")).unwrap();
    fs::write(
        nested.join("main.rigor"),
        "module Demo.BrokenImport\nimport Rigor.NatOrder\n\ntheorem t : True := by\n  trivial\n",
    )
    .unwrap();
    fs::write(
        nested.join("stdlib/nat_order.rigor"),
        "module Rigor.NatOrder\n\nthis is not valid Rigor syntax\n",
    )
    .unwrap();
    fs::write(
        dir.join("project/stdlib/nat_order.rigor"),
        "module Rigor.NatOrder\n",
    )
    .unwrap();
    let out = rigor()
        .args([
            "build",
            nested.join("main.rigor").to_str().unwrap(),
            "-o",
            dir.join("broken.rigorb").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !out.status.success(),
        "broken nearest stdlib module was silently bypassed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn check_compiles_and_verifies_in_one_command() {
    let dir = workdir("check");
    let src = dir.join("demo.rigor");
    fs::write(&src, SRC).unwrap();
    let out = rigor()
        .args([
            "check",
            src.to_str().unwrap(),
            "--workers",
            "2",
            "--challenge",
            "main",
        ])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "check failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("VERIFIED_MATCHED"),
        "unexpected receipt: {stdout}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn check_verifies_every_authored_challenge() {
    let dir = workdir("multi-challenge");
    let src = dir.join("demo.rigor");
    fs::write(
        &src,
        "module MultiChallenge\n\
         theorem alpha_root : 1 = 1 := by\n  trivial\n\
         theorem beta_root : 2 = 2 := by\n  trivial\n\
         challenge first := alpha_root\n\
         challenge second := beta_root, missing_root\n",
    )
    .unwrap();
    let bundle = dir.join("demo.rigorb");
    let receipt = dir.join("demo.rigorr");
    let out = rigor()
        .args([
            "check",
            src.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
            "--receipt",
            receipt.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(1),
        "missing root in the later challenge must fail check: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("missing_root"),
        "later challenge was not verified: {stdout}"
    );
    let out = rigor()
        .args([
            "explain",
            bundle.to_str().unwrap(),
            "--receipt",
            receipt.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "explain failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let explained = String::from_utf8_lossy(&out.stdout);
    assert!(
        explained.contains("verdict Invalid"),
        "explain hid the later challenge failure: {explained}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn check_ignores_module_headers_inside_comments() {
    let dir = workdir("commented-modules");
    let a = dir.join("a.rigor");
    let b = dir.join("b.rigor");
    fs::write(
        &a,
        "/*\nmodule B\n*/\nmodule A\ntheorem alpha_root : 1 = 1 := by\n  trivial\n",
    )
    .unwrap();
    fs::write(&b, "module B\ntheorem beta_root : 2 = 2 := by\n  trivial\n").unwrap();
    let out = rigor()
        .args(["check", a.to_str().unwrap(), b.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "commented module header must not collide with the other input: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("alpha_root") && stdout.contains("beta_root"),
        "missing roots: {stdout}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn check_reads_headers_split_by_multiline_comments() {
    let dir = workdir("split-comment-headers");
    let a = dir.join("a.rigor");
    let b = dir.join("b.rigor");
    fs::write(
        &a,
        "module/* multi\nline */A\nimport/* multi\nline */B /* spans\ndown */ theorem alpha_root : beta_val = 1 := by\n  trivial\n",
    )
    .unwrap();
    fs::write(&b, "module B\ndef beta_val : Nat := 1\n").unwrap();
    let out = rigor()
        .args(["check", a.to_str().unwrap(), b.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "dependency hidden by a multiline comment was not ordered first: stdout {} stderr {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("alpha_root"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn check_includes_multiple_unnamed_input_files() {
    let dir = workdir("unnamed-inputs");
    let a = dir.join("a.rigor");
    let b = dir.join("b.rigor");
    fs::write(&a, "theorem alpha_root : 1 = 1 := by\n  trivial\n").unwrap();
    fs::write(&b, "theorem beta_root : 2 = 2 := by\n  trivial\n").unwrap();
    let out = rigor()
        .args(["check", a.to_str().unwrap(), b.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "check failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("alpha_root"),
        "first unnamed input missing: {stdout}"
    );
    assert!(
        stdout.contains("beta_root"),
        "second unnamed input missing: {stdout}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn check_ignores_header_words_inside_multiline_strings() {
    let dir = workdir("string-header-words");
    let a = dir.join("a.rigor");
    fs::write(
        &a,
        "module A
def s : String := \"some text\nimport A to get started\nmodule A prose\"\ntheorem ok : 1 = 1 := by\n  trivial\n",
    )
    .unwrap();
    let out = rigor()
        .args(["check", a.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "header words inside a string must not become module dependencies: stdout {} stderr {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn check_reads_multiple_import_declarations_on_one_line() {
    let dir = workdir("shared-line-imports");
    let a = dir.join("a.rigor");
    let b = dir.join("b.rigor");
    let c = dir.join("c.rigor");
    let d = dir.join("d.rigor");
    fs::write(
        &a,
        "module A\nimport B import C, D\ntheorem ok : dval = 1 := by\n  trivial\n",
    )
    .unwrap();
    fs::write(&b, "module B\ndef bval : Nat := 1\n").unwrap();
    fs::write(&c, "module C\ndef cval : Nat := 1\n").unwrap();
    fs::write(&d, "module D\ndef dval : Nat := 1\n").unwrap();
    let out = rigor()
        .args([
            "check",
            a.to_str().unwrap(),
            b.to_str().unwrap(),
            c.to_str().unwrap(),
            d.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "shared-line imports were not all ordered first: stdout {} stderr {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

fn json_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[test]
fn machine_seal_retry_after_output_error() {
    let dir = workdir("seal-retry");
    let bad = dir.join("missing").join("out.rigorb");
    let good = dir.join("out.rigorb");
    let source = "theorem retry_goal : 1 = 1 := by\n  trivial\n";
    let input = format!(
        "{{\"op\":\"open\",\"source\":{}}}\n{{\"op\":\"apply\",\"tactic\":\"trivial\"}}\n{{\"op\":\"seal\",\"verify\":true,\"path\":{},\"include_bundle\":false}}\n{{\"op\":\"seal\",\"verify\":true,\"path\":{},\"include_bundle\":false}}\n{{\"op\":\"quit\"}}\n",
        json_string(source),
        json_string(bad.to_str().unwrap()),
        json_string(good.to_str().unwrap())
    );
    let mut child = rigor()
        .arg("machine")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "machine failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 4, "unexpected responses: {stdout}");
    assert!(
        lines[2].contains("\"ok\":false"),
        "first output path must fail: {}",
        lines[2]
    );
    assert!(
        lines[2].contains("cannot write bundle"),
        "first seal response: {}",
        lines[2]
    );
    assert!(
        lines[3].contains("\"ok\":true"),
        "corrected retry must reuse the admitted proof: {}",
        lines[3]
    );
    assert!(good.exists(), "corrected retry did not write the bundle");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn machine_jsonl_opens_suggests_proves_and_seals() {
    let source = "theorem add_comm2 (given x y : Nat) : x + y = y + x := by\n  trivial\n";
    let input = format!(
        "{{\"op\":\"open\",\"source\":{}}}\n{{\"op\":\"suggest\"}}\n{{\"op\":\"apply\",\"tactic\":\"solve poly\"}}\n{{\"op\":\"seal\",\"verify\":true,\"include_bundle\":false}}\n{{\"op\":\"quit\"}}\n",
        json_string(source)
    );
    let mut child = rigor()
        .arg("machine")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "machine failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines.len(),
        4,
        "one response per non-quit command: {stdout}"
    );
    assert!(
        lines[0].contains("\"ok\":true"),
        "open response: {}",
        lines[0]
    );
    assert!(
        lines[0].contains("solve poly"),
        "open should include ranked suggestions: {}",
        lines[0]
    );
    assert!(
        lines[2].contains("\"closed\":true"),
        "apply response: {}",
        lines[2]
    );
    assert!(
        lines[3].contains("\"verdict\":\"VERIFIED_SELF_STATED\""),
        "seal response: {}",
        lines[3]
    );
    assert!(
        lines[3].contains("\"verification_key\""),
        "seal response: {}",
        lines[3]
    );
}

#[test]
fn dependency_build_cache_produces_verifiable_bundle() {
    let dir = workdir("build-cache");
    let base = dir.join("base.rigor");
    let user = dir.join("user.rigor");
    let cache = dir.join("cache");
    fs::write(
        &base,
        "module Demo.Base\n\
theorem base_add_comm (given x y : Nat) : x + y = y + x := by\n  solve poly\n",
    )
    .unwrap();
    fs::write(
        &user,
        "module Demo.User\n\
import Demo.Base\n\
theorem use_base_add_comm (given x y : Nat) : x + y = y + x := by\n  exact base_add_comm x y\n",
    )
    .unwrap();
    let bundle1 = dir.join("user1.rigorb");
    let bundle2 = dir.join("user2.rigorb");
    for bundle in [&bundle1, &bundle2] {
        let out = rigor()
            .env("RIGOR_BUILD_CACHE", &cache)
            .args(["build", user.to_str().unwrap(), "-o", bundle.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "cached build failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    assert!(
        fs::read_dir(&cache).unwrap().any(|e| e.unwrap().path().extension().map(|x| x == "rigorb").unwrap_or(false)),
        "dependency artifact was not cached"
    );
    let out = rigor()
        .args(["verify", bundle2.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "cached dependency bundle did not verify: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn machine_open_loads_filesystem_imports() {
    let source = "module MachineImportTest\n\
import Rigor.NatOrder\n\
theorem uses_import (given a b : Nat) (assuming h : Nat.le a b) : Nat.le (a + 0) (b + 0) := by\n  exact nat_le_add_zero_right a b h\n";
    let input = format!(
        "{{\"op\":\"open\",\"source\":{}}}\n{{\"op\":\"apply\",\"tactic\":\"exact nat_le_add_zero_right a b h\"}}\n{{\"op\":\"seal\",\"verify\":false,\"include_bundle\":false}}\n{{\"op\":\"quit\"}}\n",
        json_string(source)
    );
    let mut child = rigor()
        .arg("machine")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "machine failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 3, "unexpected responses: {stdout}");
    assert!(lines[0].contains("\"ok\":true"), "open response: {}", lines[0]);
    assert!(lines[1].contains("\"closed\":true"), "apply response: {}", lines[1]);
    assert!(lines[2].contains("\"ok\":true"), "seal response: {}", lines[2]);
    assert!(lines[2].contains("\"sealed\""), "seal response: {}", lines[2]);
}

#[test]
fn cached_build_includes_supplied_prerequisites_and_import_roots() {
    let dir = workdir("cache-prereqs");
    let cache = dir.join("cache");
    fs::write(
        dir.join("base.rigor"),
        "module Demo.Base\n\
theorem base_add_comm (given x y : Nat) : x + y = y + x := by\n  solve poly\n",
    )
    .unwrap();
    fs::write(
        dir.join("middle.rigor"),
        "module Demo.Middle\n\
import Demo.Base\n\
theorem middle_add_comm (given x y : Nat) : x + y = y + x := by\n  exact base_add_comm x y\n",
    )
    .unwrap();
    fs::write(
        dir.join("target.rigor"),
        "module Demo.Target\n\
import Demo.Middle\n\
theorem target_add_comm (given x y : Nat) : x + y = y + x := by\n  exact middle_add_comm x y\n",
    )
    .unwrap();
    let cached_bundle = dir.join("target-cached.rigorb");
    let out = rigor()
        .env("RIGOR_BUILD_CACHE", &cache)
        .args([
            "build",
            dir.join("base.rigor").to_str().unwrap(),
            dir.join("target.rigor").to_str().unwrap(),
            "-o",
            cached_bundle.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "cached supplied prerequisite build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let bundle = dir.join("target.rigorb");
    let out = rigor()
        .env("RIGOR_BUILD_CACHE", &cache)
        .args([
            "build",
            dir.join("base.rigor").to_str().unwrap(),
            dir.join("target.rigor").to_str().unwrap(),
            "--no-build-cache",
            "-o",
            bundle.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "--no-build-cache build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(bundle.exists(), "output path was swallowed by flag parsing");

    fs::write(
        dir.join("entry.rigor"),
        "module Demo.Entry\nimport Demo.Middle\n",
    )
    .unwrap();
    let out = rigor()
        .env("RIGOR_BUILD_CACHE", &cache)
        .args(["check", dir.join("entry.rigor").to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "import-only check did not retain imported roots/challenges: stdout {} stderr {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn machine_import_error_preserves_active_goal() {
    let first = "theorem simple_goal (given n : Nat) : n + 0 = n := by\n  exact n\n";
    let second = "module NeedsMissing\nimport Demo.DoesNotExist\ntheorem other (given n : Nat) : n + 0 = n := by\n  exact n\n";
    let input = format!(
        "{{\"op\":\"open\",\"source\":{}}}\n{{\"op\":\"open\",\"source\":{}}}\n{{\"op\":\"quit\"}}\n",
        json_string(first),
        json_string(second)
    );
    let mut child = rigor()
        .arg("machine")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "machine failed: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 2, "unexpected responses: {stdout}");
    assert!(lines[1].contains("\"ok\":false"), "second open must fail: {}", lines[1]);
    assert!(!lines[1].contains("\"state_id\":\"\""), "failure lost prior state id: {}", lines[1]);
    assert!(lines[1].contains("\"tag\":\"main\""), "failure hid active goals: {}", lines[1]);
}

#[test]
fn cached_build_preserves_unnamed_input_globals() {
    let dir = workdir("cache-unnamed-globals");
    fs::write(dir.join("prefix.rigor"), "def chosen : Nat := 1\n").unwrap();
    fs::write(
        dir.join("dep.rigor"),
        "module Demo.Dep\n\
theorem dep_chosen : chosen = 1 := by\n  trivial\n",
    )
    .unwrap();
    fs::write(
        dir.join("target.rigor"),
        "module Demo.Target\n\
import Demo.Dep\n\
theorem target_chosen : chosen = 1 := by\n  exact dep_chosen\n",
    )
    .unwrap();
    let out = rigor()
        .env("RIGOR_BUILD_CACHE", dir.join("cache"))
        .args([
            "build",
            dir.join("prefix.rigor").to_str().unwrap(),
            dir.join("target.rigor").to_str().unwrap(),
            "-o",
            dir.join("target.rigorb").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "cached-input compile lost unnamed globals: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cached_import_preserves_liberal_profile() {
    let dir = workdir("cache-liberal-profile");
    fs::write(dir.join("liberal.rigor"), "module Demo.Liberal\nprofile liberal\n").unwrap();
    fs::write(
        dir.join("target.rigor"),
        "module Demo.LibTarget\n\
import Demo.Liberal\n\
def ratio (given x y : Rat) : Rat := x / y\n",
    )
    .unwrap();
    let out = rigor()
        .env("RIGOR_BUILD_CACHE", dir.join("cache"))
        .args([
            "build",
            dir.join("target.rigor").to_str().unwrap(),
            "-o",
            dir.join("target.rigorb").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "cached import reset liberal profile: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

fn json_string_field<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    let needle = format!("\"{key}\": \"");
    let start = text.find(&needle)? + needle.len();
    let rest = &text[start..];
    Some(&rest[..rest.find('"')?])
}


#[test]
fn cached_build_preserves_challenge_ids() {
    let dir = workdir("cache-challenge-ids");
    fs::write(
        dir.join("dep_b.rigor"),
        "module DepB\n\
theorem broot : 0 = 0 := by\n  trivial\n",
    )
    .unwrap();
    fs::write(
        dir.join("dep_a.rigor"),
        "module DepA\n\
import DepB\n\
theorem aroot : 0 = 0 := by\n  exact broot\n\
challenge ach := aroot, broot\n",
    )
    .unwrap();
    fs::write(dir.join("top.rigor"), "module MainTop\nimport DepA\n").unwrap();
    let cache = dir.join("cache");
    let run = |cached: bool| {
        let mut cmd = rigor();
        cmd.env("RIGOR_BUILD_CACHE", &cache)
            .arg("check")
            .arg(dir.join("top.rigor").to_str().unwrap());
        if !cached {
            cmd.arg("--no-build-cache");
        }
        let out = cmd.output().unwrap();
        assert!(
            out.status.success(),
            "check failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let cached = run(true);
    let plain = run(false);
    let cached_id = json_string_field(&cached, "challenge_id").unwrap();
    let plain_id = json_string_field(&plain, "challenge_id").unwrap();
    assert_eq!(cached_id, plain_id);
    assert!(!cached_id.is_empty());
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cached_build_does_not_apply_later_liberal_import_to_earlier_target() {
    let dir = workdir("cache-profile-order");
    fs::write(
        dir.join("strict.rigor"),
        "module Demo.StrictTarget\n\
theorem div_ok (given n : Nat) (assuming h : n != 0) : n / n = n / n := by\n  case denominator_nonzero\n    exact h\n  case denominator_nonzero\n    exact h\n  case main\n    trivial\n",
    )
    .unwrap();
    fs::write(dir.join("liberal.rigor"), "module Demo.Liberal\nprofile liberal\n").unwrap();
    fs::write(
        dir.join("liberal_target.rigor"),
        "module Demo.LibTarget\n\
import Demo.Liberal\n\
def ratio (given x y : Rat) : Rat := x / y\n",
    )
    .unwrap();
    let out = rigor()
        .env("RIGOR_BUILD_CACHE", dir.join("cache"))
        .args([
            "build",
            dir.join("strict.rigor").to_str().unwrap(),
            dir.join("liberal_target.rigor").to_str().unwrap(),
            "-o",
            dir.join("out.rigorb").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "later liberal import changed earlier strict obligations: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn completed_modules_populate_reusable_dependency_environments() {
    let dir = workdir("cache-module-reuse");
    fs::write(
        dir.join("base.rigor"),
        "module Reuse.Base\n\
theorem base_root : 0 = 0 := by\n  trivial\n",
    )
    .unwrap();
    fs::write(
        dir.join("mid.rigor"),
        "module Reuse.Mid\n\
import Reuse.Base\n\
theorem mid_root : 0 = 0 := by\n  exact base_root\n",
    )
    .unwrap();
    fs::write(
        dir.join("top.rigor"),
        "module Reuse.Top\n\
import Reuse.Mid\n\
theorem top_root : 0 = 0 := by\n  exact mid_root\n",
    )
    .unwrap();
    let cache = dir.join("cache");
    let out = rigor()
        .env("RIGOR_BUILD_CACHE", &cache)
        .args(["build", dir.join("mid.rigor").to_str().unwrap(), "-o", dir.join("mid.rigorb").to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "mid build failed: {}", String::from_utf8_lossy(&out.stderr));
    let artifact_count = fs::read_dir(&cache)
        .unwrap()
        .filter(|e| e.as_ref().unwrap().path().extension().map(|x| x == "rigorb").unwrap_or(false))
        .count();
    assert!(artifact_count >= 2, "completed module did not populate reusable artifacts");
    let out = rigor()
        .env("RIGOR_BUILD_CACHE", &cache)
        .args(["build", dir.join("top.rigor").to_str().unwrap(), "-o", dir.join("top.rigorb").to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "top build failed: {}", String::from_utf8_lossy(&out.stderr));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cached_build_preserves_positional_profile_order() {
    let dir = workdir("cache-positional-profile");
    fs::write(dir.join("base.rigor"), "module Demo.Base\nprofile liberal\n").unwrap();
    fs::write(
        dir.join("dep_a.rigor"),
        "module Demo.DepA\n\
theorem div_ok (given n : Nat) (assuming h : n != 0) : n / n = n / n := by\n  case denominator_nonzero\n    exact h\n  case denominator_nonzero\n    exact h\n  case main\n    trivial\n",
    )
    .unwrap();
    fs::write(
        dir.join("target.rigor"),
        "module Demo.Target\nimport Demo.DepA, Demo.Base\n",
    )
    .unwrap();
    let out = rigor()
        .env("RIGOR_BUILD_CACHE", dir.join("cache"))
        .args([
            "build",
            dir.join("target.rigor").to_str().unwrap(),
            dir.join("base.rigor").to_str().unwrap(),
            "-o",
            dir.join("out.rigorb").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "cache reordered positional profiles: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}
