//! Negative regressions of the L4 proof audit (fail-closed): a hand-written region proof is
//! accepted only when the trusted audit (`nocompiler_typed::audit`) accepts the generated
//! theorem. Heavy (each case builds a multi-region L4 instance): runs only with
//! `NOCOMPILER_LEAN_TESTS=1`, the Lean library built (`lake build NoCompiler`) and
//! `examples/l4gen/caller2.elf` present (`examples/l4gen/build.sh`).
//!
//! The hand proofs are variants of `lean/L4Gen/Caller2Hand/Inc3.lean` (the good one) renamed to
//! each case's instance `L4Gen.<NAME>R1`.

use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// One Lean build at a time (memory; Lake's lock on the project).
static LEAN: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Whether to run: `NOCOMPILER_LEAN_TESTS=1` (CI's `proof-audit` job sets it). Without it each
/// test prints SKIPPED; with it, a missing input fails the test instead of passing silently.
fn enabled() -> bool {
    if std::env::var("NOCOMPILER_LEAN_TESTS").as_deref() != Ok("1") {
        eprintln!("SKIPPED: set NOCOMPILER_LEAN_TESTS=1 (heavy: one L4 Lean build per case)");
        return false;
    }
    for f in [
        "examples/l4gen/caller2.elf",
        "lean/L4Gen/Caller2Hand/Inc3.lean",
        "lean/.lake/build/lib/lean/NoCompiler.olean",
    ] {
        assert!(
            root().join(f).is_file(),
            "NOCOMPILER_LEAN_TESTS=1 but {f} is missing (build the Lean library first)"
        );
    }
    true
}

/// The good hand proof, for instance `name` (module `L4Gen.<name>Hand.Inc3`), with `edit`
/// applied to its text.
fn hand_module(name: &str, edit: impl Fn(String) -> String) -> (PathBuf, String) {
    let good = std::fs::read_to_string(root().join("lean/L4Gen/Caller2Hand/Inc3.lean")).unwrap();
    let text = good
        .replace("L4Gen.Caller2R1", &format!("L4Gen.{name}R1"))
        .replace("Caller2R1.", &format!("{name}R1."))
        .replace("L4Gen.Caller2Hand.Inc3", &format!("L4Gen.{name}Hand.Inc3"));
    let dir = root().join(format!("lean/L4Gen/{name}Hand"));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("Inc3.lean");
    std::fs::write(&path, edit(text)).unwrap();
    (dir, format!("L4Gen.{name}Hand.Inc3.eq"))
}

/// Remove the case's generated and hand-written modules.
struct Cleanup(Vec<PathBuf>);

impl Drop for Cleanup {
    fn drop(&mut self) {
        for d in &self.0 {
            let _ = std::fs::remove_dir_all(d);
        }
    }
}

fn cleanup(name: &str) -> Cleanup {
    let l4 = root().join("lean/L4Gen");
    Cleanup(
        ["", "R1", "R2", "Hand"]
            .iter()
            .map(|s| l4.join(format!("{name}{s}")))
            .collect(),
    )
}

/// `verify caller2.elf:inc3,mul5 inc3_fast.s,mul5_fast.s --region-proof inc3=THEOREM`.
fn verify(name: &str, theorem: &str) -> (Value, i32) {
    let _lean = LEAN.lock().unwrap_or_else(|e| e.into_inner());
    let r = root();
    let keep = tempfile::tempdir().unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_nocompiler-rel"))
        .current_dir(&r)
        .args([
            "verify",
            "examples/l4gen/caller2.elf:inc3,mul5",
            "examples/l4gen/inc3_fast.s,examples/l4gen/mul5_fast.s",
            "--name",
            name,
            "--region-proof",
            &format!("inc3={theorem}"),
            "--overwrite",
            "--lean",
            "lean",
            // these cases are about the kernel-only audit (docs/trust.md "Proof modes")
            "--kernel-only",
            "--keep",
        ])
        .arg(keep.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let v: Value = serde_json::from_str(stdout.trim()).unwrap_or_else(|_| {
        panic!(
            "no JSON report:\n{stdout}\n{}",
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (v, out.status.code().unwrap_or(-1))
}

fn sha256(path: &Path) -> String {
    use sha2::Digest;
    sha2::Sha256::digest(std::fs::read(path).unwrap())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn assert_rejected(v: &Value, code: i32, reason: &str) {
    assert_ne!(code, 0, "{v}");
    assert_eq!(v["status"], "not-established", "{v}");
    assert_eq!(v["reason"], reason, "{v}");
    assert_ne!(v["verified"], true, "{v}");
}

#[test]
fn good_hand_proof_is_verified() {
    if !enabled() {
        return;
    }
    let name = "NegAuditGood";
    let _c = cleanup(name);
    let (_, thm) = hand_module(name, |t| t);
    let (v, code) = verify(name, &thm);
    assert_eq!(code, 0, "{v}");
    assert_eq!(v["status"], "proved", "{v}");
    assert_eq!(v["scope"], "deployment", "{v}");
    assert_eq!(v["verified"], true, "{v}");
    assert_eq!(v["trust"], "kernel", "{v}");
    let axioms: Vec<&str> = v["axioms"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a.as_str().unwrap())
        .collect();
    assert!(
        axioms
            .iter()
            .all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(a)),
        "{v}"
    );
    assert_eq!(
        v["artifacts"]["original_elf"]["sha256"],
        sha256(&root().join("examples/l4gen/caller2.elf")),
        "{v}"
    );
    assert_eq!(
        v["audit"]["untrusted_modules"],
        serde_json::json!([format!("L4Gen.{name}Hand.Inc3")]),
        "{v}"
    );
}

#[test]
fn sorry_is_rejected() {
    if !enabled() {
        return;
    }
    let name = "NegAuditSorry";
    let _c = cleanup(name);
    let (_, thm) = hand_module(name, |t| {
        let at = t.find(":= by\n  rw [L4Gen.").expect("proof start");
        let end = t.rfind("\nend L4Gen.").unwrap();
        format!("{}:= by\n  sorry\n{}", &t[..at], &t[end..])
    });
    let (v, code) = verify(name, &thm);
    assert_rejected(&v, code, "audit-failed");
    assert!(v["error"].as_str().unwrap().contains("sorryAx"), "{v}");
}

#[test]
fn custom_axiom_is_rejected() {
    if !enabled() {
        return;
    }
    let name = "NegAuditAxiom";
    let _c = cleanup(name);
    let (_, thm) = hand_module(name, |t| {
        let at = t.find("theorem eq (T").expect("theorem");
        let colon = t[at..].find(":= by\n").unwrap() + at;
        let stmt = &t[at + "theorem eq".len()..colon];
        let end = t.rfind("\nend L4Gen.").unwrap();
        format!(
            "{}axiom cheat{stmt}\ntheorem eq{stmt}:= cheat T\n{}",
            &t[..at],
            &t[end..]
        )
    });
    let (v, code) = verify(name, &thm);
    assert_rejected(&v, code, "audit-failed");
    assert!(v["error"].as_str().unwrap().contains("cheat"), "{v}");
}

#[test]
fn native_axiom_is_rejected_in_kernel_mode() {
    if !enabled() {
        return;
    }
    let name = "NegAuditNative";
    let _c = cleanup(name);
    // the good proof, plus a fact proved by `native_decide` threaded through the term
    let (_, thm) = hand_module(name, |t| {
        let end = t.rfind("\nend L4Gen.").unwrap();
        let t = t.replacen("theorem eq (T", "theorem eq0 (T", 1);
        format!(
            "{}\ntheorem eq (T : Typed.TokEnv) :\n    RegionEq codeL codeR (regionDL fnL []) fnL.entry (sigPre fnL T) :=\n  (fun (_ : (2 : Nat) + 2 = 4) => eq0 T) (by native_decide)\n{}",
            &t[..end],
            &t[end..]
        )
    });
    let (v, code) = verify(name, &thm);
    assert_rejected(&v, code, "audit-failed");
    let err = v["error"].as_str().unwrap();
    assert!(
        err.contains("ofReduceBool") || err.contains("native_decide"),
        "{v}"
    );
}

#[test]
fn elaboration_changing_hand_module_is_rejected() {
    if !enabled() {
        return;
    }
    let name = "NegAuditMacro";
    let _c = cleanup(name);
    // a correct proof whose module also rewrites tactic syntax for every importer
    let (_, thm) = hand_module(name, |t| {
        t.replacen(
            "\nnamespace L4Gen.",
            "\nmacro_rules | `(tactic| trivial) => `(tactic| rfl)\n\nnamespace L4Gen.",
            1,
        )
    });
    let (v, code) = verify(name, &thm);
    assert_rejected(&v, code, "audit-failed");
    assert!(v["error"].as_str().unwrap().contains("macro"), "{v}");
}

#[test]
fn proof_about_another_instance_is_rejected() {
    if !enabled() {
        return;
    }
    // The good proof is about `L4Gen.NegAuditOtherR1` (a first generation); verifying under
    // another name generates `L4Gen.NegAuditOther2R1`, whose region equivalence it does not prove.
    let name = "NegAuditOther";
    let _c = cleanup(name);
    let _c2 = cleanup("NegAuditOther2");
    let (_, thm) = hand_module(name, |t| t);
    let (v, code) = verify(name, &thm);
    assert_eq!(v["status"], "proved", "{v}");
    assert_eq!(v["scope"], "deployment", "{v}");
    assert_eq!(code, 0);
    let (v, code) = verify("NegAuditOther2", &thm);
    assert_rejected(&v, code, "build-failed");
}
