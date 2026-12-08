//! The unified proof report (schema version 2), one shape for every proof path: `safe prove`,
//! `equiv prove` (two functions; program scope: L4, multi-region, certificate), deployment,
//! `proof check`.
//!
//! ```json
//! { "schema_version": 2,
//!   "status": "proved" | "not-established",
//!   "reason": "not-equivalent" | "checker-incomplete" | "timeout" | "memory-limit"
//!           | "build-failed" | "audit-failed" | "invalid-input" | "tool-error",   // when not proved
//!   "property": "memory-safety" | "equivalence" | "replacement" | "deployment",
//!   "scope": "function" | "region" | "whole-program" | "process",
//!   "target": "riscv64" | "aarch64" | "thumb",
//!   "proof": { "theorem": …, "module": …, "trust": "kernel" | "native", "axioms": [ … ] },
//!   "guarantees": { "memory_safety": bool, "termination": bool, "functional_refinement": bool },
//!   "assumptions": [ { "name", "kind", "statement" } ],
//!   "remaining_obligations": [ { "name", "kind", "statement" } ],
//!   "artifacts": { "<role>": { "path", "sha256" } },
//!   "details": { … the path's own fields … } }
//! ```
//!
//! `status` is `proved` only with a `proof` whose audit passed; the producer never sets it from a
//! build or a checker verdict alone. `assumptions` are what the theorem's hypotheses ask of the
//! world (input preconditions, deployment, environment); `remaining_obligations` are hypotheses
//! about the programs themselves that the theorem leaves open (original-program and candidate
//! obligations, [`AssumptionKind::is_obligation`]).

use std::collections::BTreeMap;

use serde_json::{Map, Value, json};

use crate::artifact::{Artifact, artifacts_json};

pub const SCHEMA_VERSION: u64 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Proved,
    NotEstablished(Reason),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    NotEquivalent,
    CheckerIncomplete,
    Timeout,
    MemoryLimit,
    BuildFailed,
    AuditFailed,
    InvalidInput,
    ToolError,
}

impl Reason {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::NotEquivalent => "not-equivalent",
            Self::CheckerIncomplete => "checker-incomplete",
            Self::Timeout => "timeout",
            Self::MemoryLimit => "memory-limit",
            Self::BuildFailed => "build-failed",
            Self::AuditFailed => "audit-failed",
            Self::InvalidInput => "invalid-input",
            Self::ToolError => "tool-error",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        Some(match s {
            "not-equivalent" => Self::NotEquivalent,
            "checker-incomplete" => Self::CheckerIncomplete,
            "timeout" => Self::Timeout,
            "memory-limit" | "resource-limit" => Self::MemoryLimit,
            "build-failed" => Self::BuildFailed,
            "audit-failed" => Self::AuditFailed,
            "invalid-input" => Self::InvalidInput,
            "tool-error" => Self::ToolError,
            _ => return None,
        })
    }

    /// The process exit code (the CLI's convention: 1 not established, 3 invalid input,
    /// 5 resource limit, 6 tool error).
    pub fn exit_code(self) -> u8 {
        match self {
            Self::InvalidInput => 3,
            Self::Timeout | Self::MemoryLimit => 5,
            Self::ToolError => 6,
            _ => 1,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    MemorySafety,
    Equivalence,
    Replacement,
    Deployment,
}

impl Property {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::MemorySafety => "memory-safety",
            Self::Equivalence => "equivalence",
            Self::Replacement => "replacement",
            Self::Deployment => "deployment",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    Function,
    Region,
    WholeProgram,
    Process,
}

impl Scope {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Function => "function",
            Self::Region => "region",
            Self::WholeProgram => "whole-program",
            Self::Process => "process",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trust {
    /// `decide +kernel` / kernel reduction only: the standard axioms.
    Kernel,
    /// The compiler is trusted too (`native_decide`, `bv_decide`: `Lean.ofReduceBool`).
    Native,
}

impl Trust {
    /// What a proof with these axioms trusts: `Native` if it uses any beyond the standard ones.
    pub fn of_axioms(axioms: &[String]) -> Self {
        if crate::axioms::extra_axioms(axioms).is_empty() {
            Self::Kernel
        } else {
            Self::Native
        }
    }

    /// The trust the selected proof mode allows (docs/trust.md "Proof modes").
    pub fn configured() -> Self {
        if crate::axioms::kernel_only() {
            Self::Kernel
        } else {
            Self::Native
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Kernel => "kernel",
            Self::Native => "native",
        }
    }
}

/// The kind of a hypothesis the theorem keeps (docs: residual assumptions).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssumptionKind {
    /// What a caller guarantees about the inputs (a signature's `where`, the entry state).
    InputPrecondition,
    /// How the binary is loaded and run (handoff, mapped memory, code protection).
    Deployment,
    /// The system the process runs in (syscall environment, locality, the coupling of the runs).
    Environment,
    /// A property of the original program not proved here (H-safe, H-term, H-miss-rest, H-dyn,
    /// CallHyp, CallSpHyp, SysMissHyp, H-sysdead, …).
    OriginalProgramObligation,
    /// A property of the candidate not proved here.
    CandidateObligation,
    /// A static whole-binary image scan checked by the Rust tool (`l4gen` precheck) rather than
    /// re-run in the Lean kernel (opt-in via `--kernel-scans`).
    ToolChecked,
}

impl AssumptionKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::InputPrecondition => "input-precondition",
            Self::Deployment => "deployment",
            Self::Environment => "environment",
            Self::OriginalProgramObligation => "original-program-obligation",
            Self::CandidateObligation => "candidate-obligation",
            Self::ToolChecked => "checked-by-tool",
        }
    }

    pub fn parse(s: &str) -> Option<Self> {
        Some(match s {
            "input-precondition" | "input-contract" => Self::InputPrecondition,
            "deployment" => Self::Deployment,
            "environment" => Self::Environment,
            "original-program-obligation" => Self::OriginalProgramObligation,
            "candidate-obligation" => Self::CandidateObligation,
            "checked-by-tool" | "tool-checked" => Self::ToolChecked,
            _ => return None,
        })
    }

    /// An obligation about the programs (reported under `remaining_obligations`), rather than an
    /// assumption about the world.
    pub fn is_obligation(self) -> bool {
        matches!(
            self,
            Self::OriginalProgramObligation | Self::CandidateObligation
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assumption {
    pub name: String,
    pub kind: AssumptionKind,
    pub statement: Option<String>,
}

impl Assumption {
    pub fn to_json(&self) -> Value {
        let mut v = json!({"name": self.name, "kind": self.kind.as_str()});
        if let Some(s) = &self.statement {
            v["statement"] = json!(s);
        }
        v
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofInfo {
    pub theorem: String,
    pub module: Option<String>,
    pub trust: Trust,
    pub axioms: Vec<String>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Guarantees {
    pub memory_safety: bool,
    pub termination: bool,
    pub functional_refinement: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ProofReport {
    pub status: Status,
    pub property: Property,
    pub scope: Scope,
    pub target: Option<String>,
    pub proof: Option<ProofInfo>,
    pub guarantees: Guarantees,
    pub assumptions: Vec<Assumption>,
    pub artifacts: Vec<Artifact>,
    /// The path's own fields (kept for tools that read them).
    pub details: Map<String, Value>,
}

impl ProofReport {
    pub fn new(property: Property, scope: Scope) -> Self {
        Self {
            status: Status::NotEstablished(Reason::ToolError),
            property,
            scope,
            target: None,
            proof: None,
            guarantees: Guarantees::default(),
            assumptions: vec![],
            artifacts: vec![],
            details: Map::new(),
        }
    }

    /// Not established, for `reason`; the guarantees are cleared.
    pub fn fail(&mut self, reason: Reason, error: impl Into<String>) {
        self.status = Status::NotEstablished(reason);
        self.guarantees = Guarantees::default();
        self.details.insert("error".into(), json!(error.into()));
    }

    /// Proved by `proof` (its audit passed): the only way to `proved`.
    pub fn prove(&mut self, proof: ProofInfo, guarantees: Guarantees) {
        self.status = Status::Proved;
        self.proof = Some(proof);
        self.guarantees = guarantees;
    }

    pub fn is_proved(&self) -> bool {
        self.status == Status::Proved && self.proof.is_some()
    }

    pub fn exit_code(&self) -> u8 {
        match self.status {
            Status::Proved if self.proof.is_some() => 0,
            Status::Proved => 1,
            Status::NotEstablished(r) => r.exit_code(),
        }
    }

    pub fn to_json(&self) -> Value {
        let mut m = Map::new();
        m.insert("schema_version".into(), json!(SCHEMA_VERSION));
        let proved = self.is_proved();
        m.insert(
            "status".into(),
            json!(if proved { "proved" } else { "not-established" }),
        );
        match self.status {
            Status::NotEstablished(r) => {
                m.insert("reason".into(), json!(r.as_str()));
            }
            Status::Proved if !proved => {
                m.insert("reason".into(), json!(Reason::AuditFailed.as_str()));
            }
            Status::Proved => {}
        }
        m.insert("property".into(), json!(self.property.as_str()));
        m.insert("scope".into(), json!(self.scope.as_str()));
        m.insert("target".into(), json!(self.target));
        m.insert(
            "proof".into(),
            match &self.proof {
                Some(p) => json!({
                    "theorem": p.theorem,
                    "module": p.module,
                    "trust": match p.trust { Trust::Kernel => "kernel", Trust::Native => "native" },
                    "axioms": p.axioms,
                }),
                None => Value::Null,
            },
        );
        let g = if proved {
            self.guarantees
        } else {
            Guarantees::default()
        };
        m.insert(
            "guarantees".into(),
            json!({
                "memory_safety": g.memory_safety,
                "termination": g.termination,
                "functional_refinement": g.functional_refinement,
            }),
        );
        let (obligations, assumptions): (Vec<&Assumption>, Vec<&Assumption>) = self
            .assumptions
            .iter()
            .partition(|a| a.kind.is_obligation());
        m.insert(
            "assumptions".into(),
            Value::Array(assumptions.iter().map(|a| a.to_json()).collect()),
        );
        m.insert(
            "remaining_obligations".into(),
            Value::Array(obligations.iter().map(|a| a.to_json()).collect()),
        );
        m.insert("artifacts".into(), artifacts_json(&self.artifacts));
        m.insert("details".into(), Value::Object(self.details.clone()));
        Value::Object(m)
    }

    /// The unified report of a schema-1 result (`verify`, `prove`, deployment, `safe prove`
    /// rows). `proved` only for a verified status with a theorem and accepted axioms.
    pub fn from_legacy(legacy: &Map<String, Value>, property: Property, scope: Scope) -> Self {
        let mut r = Self::new(property, scope);
        r.details = legacy.clone();
        r.target = legacy
            .get("target")
            .and_then(Value::as_str)
            .map(str::to_owned);
        let s = |k: &str| legacy.get(k).and_then(Value::as_str);
        let status = s("status").or(s("result")).unwrap_or("");
        let theorem = s("theorem").map(str::to_owned);
        let axioms: Option<Vec<String>> = legacy.get("axioms").and_then(Value::as_array).map(|a| {
            a.iter()
                .filter_map(|x| x.as_str().map(str::to_owned))
                .collect()
        });
        // a result that names its mode keeps it; otherwise its axioms say (docs/trust.md
        // "Proof modes"); under kernel-only nothing beyond the standard axioms is accepted
        let trust = match s("trust").or(s("mode")) {
            Some("native") => Trust::Native,
            Some("kernel") => Trust::Kernel,
            _ => axioms
                .as_deref()
                .map(Trust::of_axioms)
                .unwrap_or(Trust::Kernel),
        };
        let policy = match trust {
            _ if crate::axioms::kernel_only() => crate::axioms::AxiomPolicy::Kernel,
            Trust::Kernel => crate::axioms::AxiomPolicy::Kernel,
            Trust::Native => crate::axioms::AxiomPolicy::Native(&crate::axioms::NATIVE_KINDS),
        };
        let verified = matches!(
            status,
            "verified-l4" | "verified-l2" | "verified-replacement" | "proved"
        ) && legacy.get("verified").and_then(Value::as_bool) != Some(false);
        let audited = axioms.as_ref().is_some_and(|a| policy.accepts(a));
        let reason = s("reason")
            .and_then(Reason::parse)
            .or_else(|| Reason::parse(status))
            .unwrap_or(match status {
                "not-equivalent" | "counterexample" => Reason::NotEquivalent,
                "timeout" => Reason::Timeout,
                "out-of-memory" | "heartbeats" => Reason::MemoryLimit,
                "unsupported" | "unresolved" | "checker-accepted" | "blocked" => {
                    Reason::CheckerIncomplete
                }
                "generated" => Reason::BuildFailed,
                _ if verified => Reason::AuditFailed,
                _ => Reason::CheckerIncomplete,
            });
        for a in legacy
            .get("assumptions")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            let name = a.get("name").and_then(Value::as_str).unwrap_or_default();
            let kind = a
                .get("kind")
                .and_then(Value::as_str)
                .and_then(AssumptionKind::parse)
                .unwrap_or(AssumptionKind::Environment);
            r.assumptions.push(Assumption {
                name: name.to_owned(),
                kind,
                statement: a
                    .get("statement")
                    .and_then(Value::as_str)
                    .map(str::to_owned),
            });
        }
        if let Some(Value::Object(arts)) = legacy.get("artifacts").or(legacy.get("images")) {
            for (role, a) in arts {
                if let (Some(p), Some(h)) = (
                    a.get("path").and_then(Value::as_str),
                    a.get("sha256").and_then(Value::as_str),
                ) {
                    r.artifacts.push(Artifact {
                        role: role.clone(),
                        path: p.into(),
                        sha256: h.to_owned(),
                    });
                }
            }
        }
        match (verified && audited, theorem) {
            (true, Some(theorem)) => {
                let g = match property {
                    Property::MemorySafety => Guarantees {
                        memory_safety: true,
                        termination: s("proof") != Some("partial"),
                        functional_refinement: false,
                    },
                    _ => Guarantees {
                        memory_safety: s("proof") != Some("partial"),
                        termination: s("proof") != Some("partial"),
                        functional_refinement: true,
                    },
                };
                r.prove(
                    ProofInfo {
                        theorem,
                        module: s("module").or(s("modules")).map(str::to_owned),
                        trust,
                        axioms: axioms.unwrap_or_default(),
                    },
                    g,
                );
            }
            _ => r.status = Status::NotEstablished(reason),
        }
        r
    }
}

/// Group assumptions by kind (for summaries).
pub fn by_kind(assumptions: &[Assumption]) -> BTreeMap<&'static str, Vec<&str>> {
    let mut m: BTreeMap<&'static str, Vec<&str>> = BTreeMap::new();
    for a in assumptions {
        m.entry(a.kind.as_str()).or_default().push(&a.name);
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;

    fn legacy(v: Value) -> Map<String, Value> {
        v.as_object().unwrap().clone()
    }

    #[test]
    fn proved_needs_a_theorem_and_accepted_axioms() {
        let ok = legacy(json!({"status": "verified-l4", "verified": true,
            "theorem": "L4Gen.X.Main.l4_contracts", "axioms": ["propext"], "trust": "kernel",
            "artifacts": {"original_elf": {"path": "a.elf", "sha256": "00"}},
            "assumptions": [{"name": "hsafe", "kind": "original-program-obligation"},
                            {"name": "hloc", "kind": "environment"}]}));
        let r = ProofReport::from_legacy(&ok, Property::Replacement, Scope::WholeProgram);
        assert!(r.is_proved());
        let j = r.to_json();
        assert_eq!(j["status"], "proved");
        assert_eq!(j["schema_version"], 2);
        assert_eq!(j["proof"]["trust"], "kernel");
        assert_eq!(j["remaining_obligations"][0]["name"], "hsafe");
        assert_eq!(j["assumptions"][0]["name"], "hloc");
        assert_eq!(j["artifacts"]["original_elf"]["sha256"], "00");
        assert_eq!(j["guarantees"]["functional_refinement"], true);

        // built but not audited, sorry, no axiom report, verified:false
        for bad in [
            json!({"status": "verified-l4", "theorem": "T", "axioms": ["propext", "sorryAx"]}),
            json!({"status": "verified-l4", "theorem": "T"}),
            json!({"status": "verified-l4", "theorem": "T", "axioms": [], "verified": false}),
            json!({"status": "verified-l4", "axioms": []}),
            json!({"status": "generated", "theorem": "T", "axioms": []}),
            json!({"status": "verified-l4", "theorem": "T", "axioms": ["Lean.ofReduceBool"], "trust": "kernel"}),
            json!({"status": "verified-l4", "theorem": "T", "axioms": ["Lean.ofReduceBool", "My.ax"]}),
        ] {
            let r = ProofReport::from_legacy(
                &legacy(bad.clone()),
                Property::Replacement,
                Scope::WholeProgram,
            );
            assert!(!r.is_proved(), "{bad}");
            let j = r.to_json();
            assert_eq!(j["status"], "not-established", "{bad}");
            assert_eq!(j["guarantees"]["memory_safety"], false, "{bad}");
            assert!(j["reason"].is_string(), "{bad}");
        }
    }

    #[test]
    fn native_axioms_without_a_mode_are_a_native_proof() {
        // the default proof mode (docs/trust.md); `NOCOMPILER_KERNEL_ONLY` is not set in tests
        let native = legacy(json!({"status": "verified-l4", "theorem": "T",
            "axioms": ["propext", "Lean.ofReduceBool", "T._native.native_decide.ax_1_1"]}));
        let r = ProofReport::from_legacy(&native, Property::Replacement, Scope::WholeProgram);
        assert!(r.is_proved());
        assert_eq!(r.to_json()["proof"]["trust"], "native");
    }

    #[test]
    fn reasons_and_exit_codes() {
        let r = ProofReport::from_legacy(
            &legacy(json!({"status": "not-established", "reason": "audit-failed"})),
            Property::Replacement,
            Scope::WholeProgram,
        );
        assert_eq!(r.status, Status::NotEstablished(Reason::AuditFailed));
        assert_eq!(r.exit_code(), 1);
        let r = ProofReport::from_legacy(
            &legacy(json!({"status": "invalid-input"})),
            Property::Equivalence,
            Scope::Function,
        );
        assert_eq!(r.exit_code(), 3);
        let mut p = ProofReport::new(Property::MemorySafety, Scope::Function);
        p.status = Status::Proved; // no proof info: never reported as proved
        assert_eq!(p.to_json()["status"], "not-established");
        assert_eq!(p.exit_code(), 1);
    }
}
