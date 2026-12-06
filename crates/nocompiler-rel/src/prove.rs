//! `nocompiler-rel prove LEFT.s[:fn] RIGHT.s[:fn] [flags]`: prove two RISC-V functions
//! equivalent in Lean (`nocompiler equiv prove`; docs/typed/relational.md). One line of JSON:
//! the verdict, the proof status, and how it was reached.
//!
//! * `--bv`: loop-free functions with branches, by symbolic execution and `bv_decide`
//!   (`Rel/BvEquiv.lean`).
//! * Straight-line pairs: the shared-graph checker (`Rel/Dag.lean`, `dag_sound`), then the
//!   normalizing one with the lemmas of `--lemmas` (`Rel/DagN*.lean`, `dagN_sound`). A lemma without
//!   a named Lean proof is tried with `bv_decide`, then `omega`; else a `sorry` slot file is written.
//! * Anything else: the general (path-based) checker with certificates, given (`--cert`) or
//!   inferred. `--sides` prints the sides built here (`"sides"`) instead, with exit code 3.
//!
//! Nothing here is trusted: each verdict is a Lean theorem whose axioms are checked, or a
//! rejection. Each Lean job runs under a memory cap (`REL_MEM`, default 8G) in its own
//! systemd scope, one at a time.

#![allow(unused_imports)]

use nocompiler_typed::{
    lean_runtime::{self, Completion, Limits, Mode, Run},
    prove::{AxiomPolicy, Evidence},
};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use crate::{rules, sigpre};

/// The repository root (this crate is crates/nocompiler-rel).
/// The memory-safety checker's command line: `nocompiler safe` when this is the unified
/// `nocompiler` (no other binary needed), else the `nocompiler-typed` binary
/// (`NOCOMPILER_TYPED`, or next to this one). The error names what is missing.
pub(crate) fn typed_command() -> Result<Command, String> {
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    let name = me
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    if !name.starts_with("nocompiler-rel") {
        let mut c = Command::new(&me);
        c.arg("safe");
        return Ok(c);
    }
    let ck = checker();
    if ck.exists() {
        Ok(Command::new(ck))
    } else {
        Err(ck.display().to_string())
    }
}

/// This program, for one of its own subcommands: `nocompiler-rel SUB` when run as that binary,
/// `nocompiler equiv SUB` when run as the unified `nocompiler`.
pub fn self_command(sub: &str) -> Result<Command, String> {
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    let name = me
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut cmd = Command::new(&me);
    if !name.starts_with("nocompiler-rel") {
        cmd.arg("equiv");
    }
    cmd.arg(sub);
    Ok(cmd)
}

/// The source tree: `NOCOMPILER_ROOT`, else the checkout this binary was built from. A released
/// or `cargo install`ed binary was built somewhere that does not exist here, so a path that does
/// not canonicalize is returned as it is rather than unwrapped; its callers only join onto it
/// and strip it as a prefix.
pub(crate) fn root() -> PathBuf {
    if let Some(r) = std::env::var_os("NOCOMPILER_ROOT") {
        return r.into();
    }
    let built_in = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    built_in.canonicalize().unwrap_or(built_in)
}

pub(crate) fn lean_dir() -> PathBuf {
    nocompiler_typed::prove::default_lean_dir()
}

/// Settings given as flags (`--mem 8G` sets `REL_MEM`); they take precedence over the
/// environment.
pub(crate) static SETTINGS: std::sync::Mutex<BTreeMap<String, String>> =
    std::sync::Mutex::new(BTreeMap::new());

/// The setting `k`: a flag's value, else the environment variable `k`, else `d`.
pub(crate) fn env_or(k: &str, d: &str) -> String {
    if let Some(v) = SETTINGS.lock().ok().and_then(|s| s.get(k).cloned()) {
        return v;
    }
    std::env::var(k).unwrap_or_else(|_| d.to_string())
}

pub(crate) fn set_setting(k: &str, v: String) {
    if let Ok(mut s) = SETTINGS.lock() {
        s.insert(k.to_string(), v);
    }
}

/// The flags for settings, and the variables they set.
pub(crate) const SETTING_FLAGS: [(&str, &str); 6] = [
    ("--mem", "REL_MEM"),
    ("--timeout", "REL_TIMEOUT"),
    ("--safe-secs", "REL_SAFE_SECS"),
    ("--sat-secs", "REL_SAT_SECS"),
    ("--bv-secs", "REL_BV_SECS"),
    ("--lemma-secs", "REL_LEMMA_SECS"),
];

pub(crate) fn which(p: &str) -> Option<PathBuf> {
    std::env::var_os("PATH").and_then(|ps| {
        std::env::split_paths(&ps)
            .map(|d| d.join(p))
            .find(|f| f.is_file())
    })
}

// The sections moved to their modules (P10); every old path still resolves here.
#[allow(unused_imports)]
pub use crate::checker::bv::*;
#[allow(unused_imports)]
pub use crate::checker::dag::*;
#[allow(unused_imports)]
pub use crate::checker::general::*;
#[allow(unused_imports)]
pub use crate::equivalence::export::*;
#[allow(unused_imports)]
pub use crate::equivalence::options::*;
#[allow(unused_imports)]
pub use crate::equivalence::prove::*;
#[allow(unused_imports)]
pub use crate::equivalence::sides::*;
#[allow(unused_imports)]
pub use crate::replacement::context::*;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn registers() {
        assert_eq!(reg("a0").unwrap(), 10);
        assert_eq!(reg("a7").unwrap(), 17);
        assert_eq!(reg("s0").unwrap(), 8);
        assert_eq!(reg("fp").unwrap(), 8);
        assert_eq!(reg("s1").unwrap(), 9);
        assert_eq!(reg("s2").unwrap(), 18);
        assert_eq!(reg("s11").unwrap(), 27);
        assert_eq!(reg("t2").unwrap(), 7);
        assert_eq!(reg("t3").unwrap(), 28);
        assert_eq!(reg("t6").unwrap(), 31);
        assert_eq!(reg("x31").unwrap(), 31);
        assert!(reg("a8").is_err());
        assert!(reg("x32").is_err());
    }

    #[test]
    fn regions_and_ints() {
        assert_eq!(region("a0:0:40").unwrap(), "(10, 0, 40, true)");
        assert_eq!(region("sp:-0x10:16").unwrap(), "(2, -16, 16, true)");
        assert_eq!(int0("-31").unwrap(), -31);
        assert_eq!(int0("0x1f").unwrap(), 31);
    }

    #[test]
    fn args() {
        let a: Vec<String> = [
            "L.s:f",
            "R.s:f",
            "--outs",
            "a0,a1",
            "--range",
            "a2:-31:31",
            "--range=a1:0:31",
            "--bv",
            "--prove",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        let o = parse_args(&a).unwrap();
        assert_eq!(o.left, "L.s:f");
        assert_eq!(o.outs, "a0,a1");
        assert_eq!(o.range, vec!["a2:-31:31", "a1:0:31"]);
        assert!(o.bv);
        assert!(parse_args(&["L.s".to_string()]).is_err());
        assert!(
            parse_args(&["L.s".to_string(), "R.s".to_string(), "--bogus".to_string()]).is_err()
        );
    }

    #[test]
    fn scoped_axiom_report_and_trust_modes() {
        use nocompiler_typed::prove::reported_axioms;
        let native_policy = AxiomPolicy::Native(&["native_decide"]);
        let kernel = AxiomPolicy::Kernel;
        let report = |theorem: &str, axioms: &[&str]| {
            format!(
                "NOCOMPILER_AXIOMS {}",
                json!({"theorem": theorem, "axioms": axioms})
            )
        };
        let native = report(
            TOTAL_EQUIV,
            &["propext", "dagN_ok._native.native_decide.ax_1_1"],
        );
        let axs = reported_axioms(&native, TOTAL_EQUIV).unwrap();
        assert!(native_policy.unexpected(&axs).is_empty());
        assert_eq!(kernel.unexpected(&axs), vec![axs[1].clone()]);
        assert!(reported_axioms(&native, PARTIAL_EQUIV).is_none());
        assert!(
            reported_axioms("'total_equiv' depends on axioms: [propext]", TOTAL_EQUIV).is_none()
        );
        assert!(reported_axioms("NOCOMPILER_AXIOMS malformed", TOTAL_EQUIV).is_none());
        assert!(reported_axioms(&format!("{native}\n{native}"), TOTAL_EQUIV).is_none());
        let sorry = reported_axioms(&report(TOTAL_EQUIV, &["sorryAx"]), TOTAL_EQUIV).unwrap();
        assert_eq!(native_policy.unexpected(&sorry), vec!["sorryAx"]);
        assert_eq!(kernel.unexpected(&sorry), vec!["sorryAx"]);
    }

    #[test]
    fn lean_diagnostic_preserves_utf8_at_the_byte_limit() {
        let out = format!("λ{}", "x".repeat(1999));
        assert!(!out.is_char_boundary(out.len() - 2000));
        assert_eq!(lean_diagnostic(&out), &out[2..]);
        assert_eq!(lean_diagnostic("short λ"), "short λ");
        let error = "x.lean:3:4: error: boom";
        let out = format!("{error}\n{out}");
        assert_eq!(lean_diagnostic(&out), error);
        assert_eq!(errors(&out), vec![error]);
    }

    #[test]
    fn table_split_and_markers() {
        let (main, ents) =
            split_table("{ outs := [10], table := [((a, b), [c]), ((d), [])], cuts := [] }")
                .unwrap();
        assert_eq!(
            main,
            "{ outs := [10], table := [ref_0, ref_1], cuts := [] }"
        );
        assert_eq!(
            ents,
            vec!["((a, b), [c])".to_string(), "((d), [])".to_string()]
        );
        let (main, ents) = split_table("{ table := [], x := 1 }").unwrap();
        assert_eq!(main, "{ table := [], x := 1 }");
        assert!(ents.is_empty());
        let out = "noise\nREL verdict true\nREL cert { a := 1,\n  b := 2 }\nREL end\nREL why x\n";
        assert_eq!(rel_cert(out).unwrap(), "{ a := 1,\n  b := 2 }");
        assert_eq!(rel_line(out, "verdict"), Some("true"));
        assert_eq!(rel_line(out, "weaker"), None);
    }

    #[test]
    fn straight_line() {
        let s = |words: Vec<u32>| Side {
            src: String::new(),
            func: String::new(),
            base: 0x1000,
            size: 4 * words.len() as u64,
            words,
            halfwords: Vec::new(),
            thumb_dsp: false,
            entry: 0x1000,
            elf: String::new(),
            elf_sha256: String::new(),
            labels: BTreeMap::new(),
            callees: Vec::new(),
            export: None,
            signed: false,
        };
        assert!(straight(&s(vec![0x00a50533, RET])));
        assert!(!straight(&s(vec![0x00050463, RET]))); // beqz a0
    }
}
