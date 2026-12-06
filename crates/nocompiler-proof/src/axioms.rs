//! Axiom audit of a Lean theorem: the policy (`AxiomPolicy`), the in-file report
//! (`axiom_command`, `reported_axioms`) and the evidence a proof claim needs (`Evidence`).

use crate::lean_runtime::{self, Limits, Mode, Run};
use std::path::Path;
/// The axioms a proof in the Lean core may use (docs/isa/trust.md); anything else (`sorryAx`,
/// a user axiom, `Lean.ofReduceBool` from `native_decide`) means not proved.
pub const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

pub const AXIOM_REPORT: &str = "NOCOMPILER_AXIOMS ";

/// Ask Lean for the transitive axioms of a fully qualified theorem.
pub fn axiom_command(theorem: &str) -> String {
    format!(
        r#"
run_cmd do
  let name := `{theorem}
  let .thmInfo _ ← Lean.getConstInfo name
    | throwError "expected a theorem: {{name}}"
  let axioms ← Lean.collectAxioms name
  let report := Lean.Json.mkObj [("theorem", Lean.toJson name.toString),
    ("axioms", Lean.toJson (axioms.map Lean.Name.toString))]
  IO.println ("{AXIOM_REPORT}" ++ report.compress)
"#
    )
}

/// Read exactly one report for the requested theorem.
pub fn reported_axioms(text: &str, theorem: &str) -> Option<Vec<String>> {
    let mut reports = text
        .lines()
        .filter_map(|line| line.strip_prefix(AXIOM_REPORT));
    let report = reports.next()?;
    if reports.next().is_some() {
        return None;
    }
    parse_axiom_report(report, theorem)
}

pub fn parse_axiom_report(report: &str, theorem: &str) -> Option<Vec<String>> {
    let record: serde_json::Value = serde_json::from_str(report).ok()?;
    if record["theorem"].as_str()? != theorem {
        return None;
    }
    serde_json::from_value(record["axioms"].clone()).ok()
}

#[derive(Clone, Copy)]
pub enum AxiomPolicy<'a> {
    Kernel,
    Native(&'a [&'a str]),
}

impl AxiomPolicy<'_> {
    pub fn unexpected(self, axioms: &[String]) -> Vec<String> {
        axioms
            .iter()
            .filter(|name| {
                let name = name.as_str();
                if STANDARD_AXIOMS.contains(&name) {
                    return false;
                }
                let Self::Native(kinds) = self else {
                    return true;
                };
                !matches!(name, "Lean.ofReduceBool" | "Lean.trustCompiler")
                    && !kinds.iter().any(|kind| native_axiom(name, kind))
            })
            .cloned()
            .collect()
    }

    pub fn accepts(self, axioms: &[String]) -> bool {
        self.unexpected(axioms).is_empty()
    }
}

fn native_axiom(name: &str, kind: &str) -> bool {
    name.split_once(&format!("._native.{kind}.ax_"))
        .is_some_and(|(prefix, suffix)| {
            !prefix.is_empty()
                && prefix
                    .chars()
                    .all(|c| c.is_alphanumeric() || "_.'".contains(c))
                && suffix.split_once('_').is_some_and(|(n, m)| {
                    [n, m]
                        .iter()
                        .all(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                })
        })
}

/// The exact theorem and the evidence policy for a proof claim.
pub struct Evidence<'a> {
    pub theorem: &'a str,
    pub policy: AxiomPolicy<'a>,
}

impl Evidence<'_> {
    pub fn module(&self, body: &str) -> String {
        format!("import Lean\n{body}\n{}", axiom_command(self.theorem))
    }

    pub fn report(&self, run: &Run) -> Option<Vec<String>> {
        reported_axioms(run.stdout(), self.theorem)
    }

    pub fn accepts(&self, run: &Run, report: Option<&[String]>) -> bool {
        run.success() && report.is_some_and(|axioms| self.policy.accepts(axioms))
    }
}

/// Check a generated module in kernel mode and return the named theorem's audited axioms.
pub fn run_lean(lean_dir: &Path, module_text: &str, theorem: &str) -> Result<Vec<String>, String> {
    let evidence = Evidence {
        theorem,
        policy: AxiomPolicy::Kernel,
    };
    let job = run_module(lean_dir, &evidence.module(module_text))?;
    let axioms = evidence
        .report(&job)
        .ok_or_else(|| format!("no valid axiom report for {theorem}"))?;
    if !evidence.policy.accepts(&axioms) {
        return Err(format!("nonstandard axioms {}", axioms.join(", ")));
    }
    Ok(axioms)
}

pub fn run_module(lean_dir: &Path, source: &str) -> Result<Run, String> {
    let temp = lean_runtime::workspace("nocompiler-proof-", None)
        .map_err(|e| format!("Lean workspace: {e}"))?;
    let file = temp.path().join("Proof.lean");
    std::fs::write(&file, source).map_err(|e| format!("{}: {e}", file.display()))?;
    let job = lean_runtime::run(lean_dir, &file, Mode::Env, Limits::default());
    if !job.success() {
        let diagnostic = job.diagnostic();
        return Err(if diagnostic.is_empty() {
            format!("lean failed (exit {})", job.rc)
        } else {
            diagnostic.to_owned()
        });
    }
    Ok(job)
}

/// Only the standard axioms.
pub fn standard(axioms: &[String]) -> bool {
    AxiomPolicy::Kernel.accepts(axioms)
}
