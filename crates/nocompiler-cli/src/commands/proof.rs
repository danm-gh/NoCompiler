//! `nocompiler proof …`: Lean proof artifacts on their own.
//!
//! `proof export ELF:FUNC` writes the Lean definitions of a function of a linked program and the
//! obligations a proof of it must discharge, whatever the checkers say about it; `proof check`
//! checks a (possibly hand-written) theorem against those definitions and the ELF bytes; `proof
//! inspect` reports what a proof file states and which axioms it uses.
//!
//! `check` and `inspect` run Lean on the file with the checker's own axiom audit
//! (`nocompiler_typed::prove`): a theorem is reported `proved` only when Lean accepts the file
//! and the theorem's transitive axioms are the standard three. Binding a theorem to ELF bytes
//! (`--for`, the generated statement) and `export` belong to the `nocompiler-proof` library;
//! until it is available they report `not-established` (exit 1): a proof command never succeeds
//! without a checked proof.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Args, Subcommand};
use nocompiler_typed::lean_runtime::{self, Limits, Mode};
use nocompiler_typed::prove::{AxiomPolicy, default_lean_dir};
use serde_json::json;

#[derive(Subcommand)]
pub enum ProofCommand {
    /// Write the Lean definitions and open obligations for ELF:FUNC (even if the checkers reject).
    Export(ExportArgs),
    /// Check that FILE proves THEOREM about ELF:FUNC, with only the standard axioms.
    Check(CheckArgs),
    /// Report the theorems a proof file states and the axioms they use.
    Inspect(InspectArgs),
}

#[derive(Args)]
pub struct ExportArgs {
    /// The function: `FILE.elf:FUNCTION` or `FILE.elf:START:END`.
    #[arg(value_name = "ELF:FUNC")]
    pub target: String,
    /// A candidate replacement (`FILE.s[:FUNCTION]` or a linked ELF), to export the
    /// replacement obligations rather than the function's own.
    #[arg(value_name = "CANDIDATE")]
    pub candidate: Option<String>,
    /// Write the modules under this directory.
    #[arg(short, long, value_name = "DIR")]
    pub out: Option<PathBuf>,
    /// Emit the report as JSON (the default; kept for symmetry with other commands).
    #[arg(long)]
    pub json: bool,
}

#[derive(Args)]
pub struct CheckArgs {
    /// The Lean file holding the proof.
    #[arg(value_name = "FILE.lean")]
    pub file: PathBuf,
    /// The fully qualified theorem to check.
    #[arg(long, value_name = "NAME")]
    pub theorem: String,
    /// Bind the theorem to this function of a linked program (its statement must be the one
    /// `proof export` generates for these bytes).
    #[arg(long = "for", value_name = "ELF:FUNC")]
    pub for_: Option<String>,
    /// Time limit for the Lean job in seconds.
    #[arg(long, value_name = "SECONDS")]
    pub timeout: Option<u64>,
    /// Memory limit for the Lean job, e.g. 8G.
    #[arg(long)]
    pub mem: Option<String>,
    /// Emit the report as JSON (the default).
    #[arg(long)]
    pub json: bool,
}

#[derive(Args)]
pub struct InspectArgs {
    /// The Lean file to inspect.
    #[arg(value_name = "FILE.lean")]
    pub file: PathBuf,
    /// Only this theorem.
    #[arg(long, value_name = "NAME")]
    pub theorem: Option<String>,
    /// Emit the report as JSON (the default).
    #[arg(long)]
    pub json: bool,
}

/// The report every proof command prints: one JSON object on stdout, its status on stderr.
fn finish(report: serde_json::Value, code: u8) -> ExitCode {
    eprintln!("{}", report["status"].as_str().unwrap_or_default());
    println!("{report}");
    ExitCode::from(code)
}

fn not_established(command: &str, reason: &str, error: impl std::fmt::Display) -> ExitCode {
    finish(
        json!({
            "schema_version": 1,
            "command": command,
            "status": "not-established",
            "reason": reason,
            "error": error.to_string(),
        }),
        1,
    )
}

/// Lean's verdict on FILE with the axiom report of THEOREM appended.
struct Audit {
    /// Lean accepted the file (and the report command).
    accepted: bool,
    completion: lean_runtime::Completion,
    /// The theorem's transitive axioms, when Lean reported exactly one set for it.
    axioms: Option<Vec<String>>,
    diagnostic: String,
}

/// The module Lean checks: the file's imports, `import Lean`, the rest of the file, then a
/// command printing THEOREM's axioms behind `marker`.
fn audit_module(text: &str, theorem: &str, marker: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    // The header ends at the first line that is not blank, a line comment, or an import.
    let header = lines
        .iter()
        .position(|l| {
            let t = l.trim_start();
            !(t.is_empty() || t.starts_with("--") || t.starts_with("import "))
        })
        .unwrap_or(lines.len());
    let report = r#"
run_cmd do
  let name := `THEOREM
  let .thmInfo _ ← Lean.getConstInfo name
    | throwError "expected a theorem: {name}"
  let axioms ← Lean.collectAxioms name
  let report := Lean.Json.mkObj [("theorem", Lean.toJson name.toString),
    ("axioms", Lean.toJson (axioms.map Lean.Name.toString))]
  IO.println ("MARKER " ++ report.compress)
"#
    .replace("THEOREM", theorem)
    .replace("MARKER", marker);
    format!(
        "{}\nimport Lean\n{}\n{report}",
        lines[..header].join("\n"),
        lines[header..].join("\n")
    )
}

/// The axioms behind `marker` for `theorem`, when exactly one report names it.
fn reported(stdout: &str, marker: &str, theorem: &str) -> Option<Vec<String>> {
    let mut reports = stdout
        .lines()
        .filter_map(|l| l.strip_prefix(marker)?.strip_prefix(' '));
    let record: serde_json::Value = serde_json::from_str(reports.next()?).ok()?;
    if reports.next().is_some() || record["theorem"].as_str()? != theorem {
        return None;
    }
    serde_json::from_value(record["axioms"].clone()).ok()
}

/// Lean's verdict on FILE, with THEOREM's axioms.
///
/// The file is checked as written, inside the module that asks for the report, so a file could
/// try to print a report of its own: the marker carries a fresh nonce, and a file that can stop
/// elaboration early (`#exit`) is refused. Code run at elaboration time (`#eval`) can still do
/// anything the user can; checking the proof as an imported module is the `nocompiler-proof`
/// library's job.
fn audit(file: &Path, theorem: &str, limits: Limits<'_>) -> Result<Audit, String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    if text.contains("#exit") {
        return Err(format!(
            "{}: `#exit` is not allowed in a checked proof",
            file.display()
        ));
    }
    if !theorem
        .split('.')
        .all(|p| !p.is_empty() && p.chars().all(|c| c.is_alphanumeric() || "_'!?".contains(c)))
    {
        return Err(format!("{theorem:?} is not a theorem name"));
    }
    let temp = lean_runtime::workspace("nocompiler-proof-check-", None)
        .map_err(|e| format!("Lean workspace: {e}"))?;
    let nonce = temp
        .path()
        .file_name()
        .map(|n| {
            n.to_string_lossy()
                .replace(|c: char| !c.is_alphanumeric(), "")
        })
        .unwrap_or_default();
    let marker = format!("NOCOMPILER_AXIOMS_{nonce}_{}", std::process::id());
    let module = temp.path().join("Check.lean");
    std::fs::write(&module, audit_module(&text, theorem, &marker))
        .map_err(|e| format!("{}: {e}", module.display()))?;
    let run = lean_runtime::run(&default_lean_dir(), &module, Mode::Build, limits);
    Ok(Audit {
        accepted: run.success(),
        completion: run.completion,
        axioms: reported(run.stdout(), &marker, theorem),
        diagnostic: run.diagnostic().to_owned(),
    })
}

/// Why a Lean run did not establish the theorem, as a P7 reason.
fn reason(a: &Audit) -> &'static str {
    use lean_runtime::Completion::*;
    match a.completion {
        Timeout => "timeout",
        MemoryLimit => "resource-limit",
        SpawnFailure | Stopped => "tool-error",
        // Lean accepted the file, but the axiom report was missing or nonstandard.
        Success => "audit-failed",
        Failed => "build-failed",
    }
}

impl CheckArgs {
    fn run(self) -> ExitCode {
        const COMMAND: &str = "proof check";
        if let Some(target) = &self.for_ {
            return not_established(
                COMMAND,
                "unsupported",
                format!(
                    "binding {} to {target} needs the nocompiler-proof library; \
                     without --for the theorem is checked on its own",
                    self.theorem
                ),
            );
        }
        let limits = Limits {
            wall_secs: self.timeout,
            memory: self.mem.as_deref(),
            scope_secs: self.timeout.map(|t| t.saturating_add(5)),
            ..Limits::default()
        };
        let audit = match audit(&self.file, &self.theorem, limits) {
            Ok(a) => a,
            Err(e) => return not_established(COMMAND, "invalid-input", e),
        };
        let unexpected = audit
            .axioms
            .as_deref()
            .map(|a| AxiomPolicy::Kernel.unexpected(a))
            .unwrap_or_default();
        let proved = audit.accepted && audit.axioms.is_some() && unexpected.is_empty();
        let mut report = json!({
            "schema_version": 1,
            "command": COMMAND,
            "status": if proved { "proved" } else { "not-established" },
            "property": "theorem",
            "scope": "file",
            "proof": {
                "file": self.file.display().to_string(),
                "theorem": self.theorem,
                "trust": "kernel",
                "axioms": audit.axioms,
            },
        });
        if !proved {
            report["reason"] = json!(reason(&audit));
            report["error"] = json!(if !audit.accepted {
                audit.diagnostic.clone()
            } else if audit.axioms.is_none() {
                format!("no axiom report for {}", self.theorem)
            } else {
                format!("nonstandard axioms: {}", unexpected.join(", "))
            });
        }
        finish(report, if proved { 0 } else { 1 })
    }
}

impl InspectArgs {
    fn run(self) -> ExitCode {
        const COMMAND: &str = "proof inspect";
        let Some(theorem) = self.theorem else {
            return not_established(
                COMMAND,
                "unsupported",
                "listing the theorems of a file needs the nocompiler-proof library; name one with --theorem",
            );
        };
        let audit = match audit(&self.file, &theorem, Limits::default()) {
            Ok(a) => a,
            Err(e) => return not_established(COMMAND, "invalid-input", e),
        };
        let axioms = match &audit.axioms {
            Some(a) if audit.accepted => a.clone(),
            _ => return not_established(COMMAND, reason(&audit), &audit.diagnostic),
        };
        // A description, not a verdict: `status` says what was read, `proof check` decides.
        let unexpected = AxiomPolicy::Kernel.unexpected(&axioms);
        finish(
            json!({
                "schema_version": 1,
                "command": COMMAND,
                "status": "inspected",
                "theorem": theorem,
                "axioms": axioms,
                "standard_axioms_only": unexpected.is_empty(),
                "nonstandard_axioms": unexpected,
            }),
            0,
        )
    }
}

impl ProofCommand {
    pub fn run(self) -> ExitCode {
        match self {
            Self::Export(_) => not_established(
                "proof export",
                "unsupported",
                "this build has no nocompiler-proof library; `replace export ORIG.elf:FUNC CANDIDATE` \
                 writes the replacement modules without building them",
            ),
            Self::Check(args) => args.run(),
            Self::Inspect(args) => args.run(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_audit_module_keeps_the_imports_first() {
        let m = audit_module(
            "-- c\nimport A.B\n\ntheorem t : True := trivial\n",
            "t",
            "M",
        );
        let imports: Vec<_> = m.lines().filter(|l| l.starts_with("import ")).collect();
        assert_eq!(imports, ["import A.B", "import Lean"]);
        assert!(m.find("import Lean").unwrap() < m.find("theorem t").unwrap());
        assert!(m.contains("`t") && m.contains("\"M \""));
    }

    #[test]
    fn only_one_report_with_the_marker_counts() {
        let r = r#"M {"theorem":"t","axioms":["propext"]}"#;
        assert_eq!(reported(r, "M", "t"), Some(vec!["propext".into()]));
        assert_eq!(reported(&format!("{r}\n{r}"), "M", "t"), None);
        assert_eq!(reported(r, "M", "u"), None);
        // A report behind another marker (a forged one) is not read.
        assert_eq!(reported(r, "N", "t"), None);
        assert_eq!(
            reported(r#"MX {"theorem":"t","axioms":[]}"#, "M", "t"),
            None
        );
    }
}
