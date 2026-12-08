//! Moved from `prove.rs` (section(s) of `nocompiler-rel prove`; move-only, P10).

#![allow(unused_imports)]

use crate::{rules, sigpre};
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

#[allow(unused_imports)]
use crate::prove::*;

// ---------------------------------------------------------------------------------------------
// Lean modules

pub(crate) fn code_def(name: &str, s: &Side, typed: bool) -> String {
    let ws: Vec<String> = s.words.iter().map(|w| format!("0x{w:08x}#32")).collect();
    let dom = if typed {
        format!(
            "def D{name} : Dom := [(fn{name}.entry, 4 * fn{name}.size)]\ndef e{name} : Word := fn{name}.entry\n"
        )
    } else {
        // the function and the functions it calls (run as part of it)
        let mut dom = vec![format!("(0x{:x}, {})", s.entry, s.size)];
        dom.extend(s.callees.iter().map(|c| format!("(0x{:x}, {})", c.0, c.1)));
        format!(
            "def D{name} : Dom := [{}]\ndef e{name} : Word := 0x{:x}\n",
            dom.join(", "),
            s.entry
        )
    };
    format!(
        "def code{name} : Code := ⟨0x{:x}#64, #[{}]⟩\n{dom}",
        s.base,
        ws.join(", ")
    )
}

/// The module header: imports, the typed exports, `codeL DL eL codeR DR eR`.
pub fn header(l: &Side, r: &Side, typed: bool, import: &str) -> String {
    let mut parts = vec![format!("import {import}")];
    if typed {
        parts.push("import NoCompiler.Typed.Checker.Soundness".into());
    }
    parts.push("set_option maxRecDepth 200000".into());
    parts.push("set_option maxHeartbeats 0".into());
    if typed {
        for s in [l, r] {
            if let Some((t, _, _)) = &s.export {
                parts.push(t.clone());
            }
        }
    }
    parts.extend([
        "namespace RelCheck".into(),
        "open NoCompiler NoCompiler.Rel".into(),
        String::new(),
    ]);
    if typed {
        let (_, nl, il) = l.export.as_ref().unwrap();
        let (_, nr, ir) = r.export.as_ref().unwrap();
        parts.push(format!("open {nl} in\ndef sigL : Typed.Sig := sig_{il}"));
        parts.push(format!("open {nl} in\ndef fnL : Typed.Fn := fn_{il}"));
        parts.push(format!("open {nr} in\ndef sigR : Typed.Sig := sig_{ir}"));
        parts.push(format!("open {nr} in\ndef fnR : Typed.Fn := fn_{ir}"));
    }
    parts.push(code_def("L", l, typed));
    parts.push(code_def("R", r, typed));
    parts.join("\n") + "\n"
}

/// Run a relational Lean job with the existing per-path deadlines.
pub(crate) fn run_lean(path: &Path, native: bool, secs: Option<u64>) -> Run {
    run_lean_with_mem(path, native, secs, false)
}

pub(crate) fn run_lean_with_mem(
    path: &Path,
    native: bool,
    secs: Option<u64>,
    replacement: bool,
) -> Run {
    let memory = env_or("REL_MEM", if replacement { "4G" } else { "8G" });
    let wall = secs.map_or_else(
        || env_or("REL_TIMEOUT", "3600").parse().unwrap_or(3600),
        |secs| secs.saturating_add(60),
    );
    lean_runtime::run(
        &lean_dir(),
        path,
        if native { Mode::Build } else { Mode::Env },
        Limits {
            wall_secs: (wall != 0).then_some(wall),
            scope_secs: Some(secs.unwrap_or(wall)).filter(|&s| s != 0),
            memory: Some(&memory),
            ..Limits::default()
        },
    )
}

pub(crate) fn replacement_lean_failure(run: &Run) -> Option<&'static str> {
    match run.completion {
        Completion::Timeout | Completion::MemoryLimit | Completion::Stopped => {
            Some("resource-limit")
        }
        Completion::SpawnFailure => Some("tool-error"),
        _ => None,
    }
}

/// Record failure of theorem replay after the relational checker accepted.
pub(crate) fn record_proof_failure(
    res: &mut Map<String, Value>,
    run: &Run,
    audit: Option<&[String]>,
) -> u8 {
    let (reason, code) = match run.completion {
        Completion::Timeout => ("timeout", 5),
        Completion::MemoryLimit => ("memory-limit", 5),
        Completion::Stopped => ("stopped", 5),
        Completion::SpawnFailure => ("spawn-failure", 6),
        Completion::Failed => ("lean-error", 1),
        Completion::Success if audit.is_none() => ("missing-axiom-audit", 1),
        Completion::Success => ("theorem-not-established", 1),
    };
    res.insert("checker_verdict".into(), json!("accept"));
    res.insert("verdict".into(), json!("not-proved"));
    res.insert(
        "proof_failure".into(),
        json!({ "stage": "theorem", "reason": reason }),
    );
    if !res.contains_key("error") {
        let diagnostic = lean_diagnostic(&run.out).trim();
        if !diagnostic.is_empty() && !run.success() {
            res.insert("error".into(), json!(diagnostic));
        }
    }
    code
}

pub(crate) fn errors(out: &str) -> Vec<String> {
    out.lines()
        .filter(|l| {
            // `FILE:LINE:COL: error`
            l.split(": error").next().is_some_and(|pre| {
                pre != *l && pre.rsplit(':').take(2).all(|n| n.parse::<u64>().is_ok())
            })
        })
        .map(String::from)
        .collect()
}

/// The first Lean error, or a bounded UTF-8 suffix when no error line was printed.
pub(crate) fn lean_diagnostic(out: &str) -> &str {
    out.lines()
        .find(|line| line.contains("error"))
        .unwrap_or_else(|| {
            let mut start = out.len().saturating_sub(2000);
            while !out.is_char_boundary(start) {
                start += 1;
            }
            &out[start..]
        })
}

pub(crate) const PARTIAL_EQUIV: &str = "RelCheck.partial_equiv";
pub(crate) const TOTAL_EQUIV: &str = "RelCheck.total_equiv";
pub(crate) const TOTAL_EQUIV_LEFT: &str = "RelCheck.total_equiv_left";

pub(crate) fn relational_policy(kernel: bool) -> AxiomPolicy<'static> {
    if kernel {
        AxiomPolicy::Kernel
    } else {
        AxiomPolicy::Native(&["native_decide"])
    }
}

pub(crate) fn write(p: &Path, s: &str) -> Result<(), String> {
    std::fs::write(p, s).map_err(|e| format!("{}: {e}", p.display()))
}

// ---------------------------------------------------------------------------------------------
// The precondition from the signature

pub(crate) fn sig_of(s: &Side) -> Option<sigpre::SigPre> {
    if !s.signed {
        return None;
    }
    let text = std::fs::read_to_string(&s.src).ok()?;
    sigpre::from_asm(&text, Some(&s.func)).ok()
}

/// The signature's byte capabilities as DAG regions, with their write permission (two read-only
/// regions may alias), and whether more than one is read-only.
pub(crate) fn sig_regions(s: &Side) -> Option<(Vec<String>, bool)> {
    let p = sig_of(s)?;
    let regs = p
        .regions
        .iter()
        .map(|(r, o, n, w)| format!("({r}, {}, {n}, {w})", *o as i64))
        .collect();
    Some((regs, p.regions.iter().filter(|c| !c.3).count() > 1))
}

/// The stack zone as a DAG region (writable).
pub(crate) fn stack_region(zone: u64) -> String {
    format!("(2, -{zone}, {zone}, true)")
}

/// Both sides have a typed export, so the shared-graph theorems can be stated under the
/// signatures (`Rel.DagSig`): both functions memory safe, terminating, and equivalent.
pub(crate) fn typed_pair(l: &Side, r: &Side) -> bool {
    l.export.is_some() && r.export.is_some()
}

/// The typed exports are small enough for the Lean type checks within the budget (the export of
/// a few-hundred-instruction function runs to megabytes, and its check takes too long).
pub(crate) const SAFE_EXPORT_MAX: usize = 1_000_000;

pub(crate) fn safe_size_ok(l: &Side, r: &Side, res: &mut Map<String, Value>) -> bool {
    let n: usize = [l, r]
        .iter()
        .filter_map(|s| s.export.as_ref().map(|e| e.0.len()))
        .sum();
    if n > SAFE_EXPORT_MAX {
        res.insert(
            "safe_note".into(),
            json!(format!(
                "typed exports of {n} bytes: the Lean type checks are skipped (limit {SAFE_EXPORT_MAX}); the theorem shows equivalence only"
            )),
        );
        return false;
    }
    true
}

/// Seconds for the attempt at the theorem under the signatures (`REL_SAFE_SECS`, default 180).
pub(crate) fn safe_secs() -> u64 {
    env_or("REL_SAFE_SECS", "180").parse().unwrap_or(180)
}

/// Both sides carry a signature, but the memory-safety checker rejected one of them (no typed
/// export): say so, since the theorem then shows equivalence only.
pub(crate) fn note_unsafe(l: &Side, r: &Side, res: &mut Map<String, Value>) {
    if typed_pair(l, r) || sig_of(l).is_none() || sig_of(r).is_none() {
        return;
    }
    let who: Vec<&str> = [("left", l), ("right", r)]
        .iter()
        .filter(|(_, s)| s.export.is_none())
        .map(|(w, _)| *w)
        .collect();
    res.insert("safe".into(), json!(false));
    res.insert(
        "safe_error".into(),
        json!(format!(
            "the memory-safety checker rejects the {} function; the theorem shows equivalence only",
            who.join(" and ")
        )),
    );
}

/// The theorems that turn a shared-graph check into total equivalence under the signatures.
/// `n`: the normalizing checker (with rules and input bounds).
pub(crate) fn safe_thms(n: bool) -> String {
    let (extra, call) = if n {
        (
            "theorem inputs_ok : C.inputs.all (DagSig.sigInputOk fnL.sig) = true := by native_decide\n",
            "DagSig.dagN_equiv_of_typed chkL chkR rfl rfl (by decide) (by decide) rules_valid dagN_ok reg_ok inputs_ok",
        )
    } else {
        (
            "",
            "DagSig.dag_equiv_of_typed chkL chkR rfl rfl (by decide) (by decide) dag_ok reg_ok",
        )
    };
    format!(
        "
theorem chkL : fnL.check codeL = true := by native_decide
theorem chkR : fnR.check codeR = true := by native_decide
theorem reg_ok : DagSig.sigRegionsOk fnL.sig C.regions = true := by native_decide
{extra}
/-- Both functions finish, meet their signatures (so both are memory safe), and agree on what
    the caller observes. -/
theorem total_equiv (T : Typed.TokEnv) (s : State) (a b : Typed.Val × Typed.TokFp)
    (heL : Entry DL eL s) (hpL : fnL.sig.Pre T a.1 a.2 s)
    (heR : Entry DR eR (s.setPc eR)) (hpR : fnR.sig.Pre T b.1 b.2 (s.setPc eR)) :
    (∃ sL sR, Run codeL DL s sL ∧ Run codeR DR (s.setPc eR) sR) ∧
    (∀ sL, Run codeL DL s sL → (fnL.sig.spec T).Done a s sL) ∧
    (∀ sR, Run codeR DR (s.setPc eR) sR → (fnR.sig.spec T).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run codeL DL s sL → Run codeR DR (s.setPc eR) sR → (⟨C.outs, C.zone⟩ : Obs).Eq s sL sR) :=
  {call} s a b heL hpL heR hpR
"
    )
}

/// The signature's input ranges as DagN `Inputs` entries.
pub(crate) fn sig_inputs(s: &Side) -> Vec<String> {
    let Some(p) = sig_of(s) else { return vec![] };
    let mut b: Vec<_> = p.bounds.iter().collect();
    b.sort();
    b.iter()
        .map(|((r, o), m)| format!("({r}, {o}#64, {m})"))
        .collect()
}
