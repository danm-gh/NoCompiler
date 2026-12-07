//! The ledger (note, 台帳): per function, its status and the evidence — for a checked safe
//! function, the checker's record of decisions (states, instantiations, solver queries).
//! Status words: `checked` (accepted by this trusted checker), `proved` (also proved by
//! the Lean checker: a semantic theorem on the linked image; its axioms are recorded: the standard
//! ones, plus the compiler's in the default native mode, docs/trust.md "Proof modes"),
//! `rejected`, `assumed` (an unsafe contract),
//! `external` (code outside the machine model).

use crate::asm::Program;
use crate::check::{Checker, Report};
use crate::presburger::Verdict;
use crate::syntax::FnKind;
use serde_json::{Value, json};

/// The correctness guarantee of an audited theorem, independent of proof status.
#[derive(Clone, Copy)]
pub enum ProofKind {
    Total,
    Partial,
}

impl ProofKind {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::Total => "total",
            Self::Partial => "partial",
        }
    }
}

/// The audited Lean evidence for a program or partial leaf on a linked image.
pub struct Proof {
    pub kind: ProofKind,
    /// The Lean module file the theorem is in.
    pub module: String,
    /// The theorem's full name.
    pub theorem: String,
    /// The theorem’s audited transitive axioms.
    pub axioms: Vec<String>,
    /// The functions it covers, callee first, with the callees each one was proved with.
    pub functions: Vec<(String, Vec<String>)>,
    /// The external callees whose contracts the theorem assumes; empty for theorem D.
    pub assumes: Vec<String>,
}

pub fn to_json(file: &str, prog: &Program, ck: &Checker, rep: &Report) -> Value {
    to_json_proof(file, prog, ck, rep, None)
}

pub fn to_json_proof(
    file: &str,
    _prog: &Program,
    ck: &Checker,
    rep: &Report,
    proof: Option<&Proof>,
) -> Value {
    with_evidence(file, ck, rep, proof, &[])
}

pub(crate) fn with_evidence(
    file: &str,
    ck: &Checker,
    rep: &Report,
    total: Option<&Proof>,
    partial: &[Proof],
) -> Value {
    let mut funcs = Vec::new();
    let with_body: std::collections::BTreeSet<&str> =
        rep.funcs.iter().map(|f| f.name.as_str()).collect();
    for f in &rep.funcs {
        let covered = |p: &&Proof| p.functions.iter().any(|(n, _)| n == &f.name);
        let proof = partial.iter().find(covered).or(total.filter(covered));
        let status = match (f.kind, &f.error) {
            (Some(FnKind::Safe), None) if proof.is_some() => {
                // relative to the external callees' contracts: weaker, and said so
                if proof.is_some_and(|p| !p.assumes.is_empty()) {
                    "proved_assuming"
                } else {
                    "proved"
                }
            }
            (Some(FnKind::Safe), None) => "checked",
            (Some(FnKind::Safe), Some(_)) => "rejected",
            (Some(FnKind::Unsafe), _) => "assumed",
            (Some(FnKind::Extern), _) => "external",
            (None, _) => "unknown",
        };
        funcs.push(json!({
            "name": f.name,
            "status": status,
            "error": f.error.as_ref().map(|e| {
                let mut error = json!({"rule": e.rule.as_str(), "line": e.line, "message": e.msg});
                if let Some(callee) = &e.callee {
                    error["callee"] = json!(callee);
                }
                error
            }),
            "evidence": proof.and_then(|p| {
                let (_, callees) = p.functions.iter().find(|(n, _)| n == &f.name)?;
                Some(json!({"lean_module": p.module, "theorem": p.theorem, "axioms": p.axioms, "callees": callees, "assumes": p.assumes,
                    "kind": p.kind.as_str()}))
            }),
            "micros": f.micros,
            "retries": f.retries,
            "states": f.states.iter().map(|(ix, line, s)| json!({"index": ix, "line": line, "state": s})).collect::<Vec<_>>(),
            "instantiations": f.insts.iter().map(|(line, what, s)| json!({"line": line, "at": what, "binding": s})).collect::<Vec<_>>(),
            "queries": f.queries.iter().map(|q| json!({
                "line": q.line, "why": q.why, "micros": q.micros, "hyps": q.hyps, "goal": q.goal,
                "verdict": match q.verdict { Verdict::Proved => "proved", Verdict::Refuted => "refuted", Verdict::Unknown => "unknown" },
            })).collect::<Vec<_>>(),
        }));
    }
    for (name, s) in &ck.sigs {
        if !with_body.contains(name.as_str()) {
            funcs.push(json!({
                "name": name,
                "status": match s.kind { FnKind::Unsafe => "assumed", FnKind::Extern => "external", FnKind::Safe => "declared" },
            }));
        }
    }
    json!({
        "file": file,
        "checker": concat!("nocompiler-typed ", env!("CARGO_PKG_VERSION")),
        "trusted": "checked: the Rust checker and its Presburger procedure are trusted; proved: the Lean kernel, the machine model and the meaning of signatures (Typed/Sem.lean and Typed/SemPartial.lean; docs/trust.md)",
        "global_errors": rep.global.iter().map(|e| json!({"rule": e.rule.as_str(), "line": e.line, "message": e.msg})).collect::<Vec<_>>(),
        "functions": funcs,
    })
}
