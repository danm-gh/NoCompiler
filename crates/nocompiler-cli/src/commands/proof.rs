//! `nocompiler proof …`: Lean proof artifacts on their own.
//!
//! - `proof export ELF:FUNC CANDIDATE` writes the Lean definitions of a replaced region and the
//!   obligation a hand proof must discharge, whatever the checkers say
//!   (`nocompiler_rel::api::export`).
//! - `proof check FILE --theorem T [--for ELF:FUNC --candidate CAND]` compiles FILE as its own
//!   module and audits it (`nocompiler_proof::check`): `proved` only when T is a theorem of FILE,
//!   its axioms pass the policy, FILE changes nothing about elaboration, and — with `--for` — T
//!   states exactly the generated statement about those ELF bytes, which are unchanged.
//! - `proof inspect FILE --theorem T` runs the same audit and prints what it found (axioms,
//!   untrusted modules, violations) without a verdict.
//!
//! Every report is the unified proof report (`nocompiler_proof::report`); a proof command exits 0
//! only with `proved` (or, for `export`/`inspect`, when nothing is claimed).

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Args, Subcommand};
use nocompiler_proof::check::{CheckRequest, check};
use nocompiler_proof::lean_dir::default_lean_dir;
use nocompiler_proof::report::{ProofReport, Property, Reason, Scope, Trust};
use serde_json::{Value, json};

#[derive(Subcommand)]
pub enum ProofCommand {
    /// Write the Lean definitions and open obligations for ELF:FUNC (even if the checkers reject).
    Export(ExportArgs),
    /// Check that FILE proves THEOREM (about ELF:FUNC with --for), with only the allowed axioms.
    Check(CheckArgs),
    /// Report what the audit finds in a proof file: axioms, untrusted modules, violations.
    Inspect(InspectArgs),
}

#[derive(Args)]
pub struct ExportArgs {
    /// The function: `ORIG.elf:FUNCTION` or `ORIG.elf:START:END` (RV64).
    #[arg(value_name = "ELF:FUNC")]
    pub target: String,
    /// The candidate replacement, typed assembly `CAND.s[:FUNCTION]` (required for now).
    #[arg(value_name = "CANDIDATE")]
    pub candidate: Option<PathBuf>,
    /// The instance name (`L4Gen.<NAME>`; default: from the ELF and the function).
    #[arg(long, value_name = "NAME")]
    pub name: Option<String>,
    /// The Lean project that receives the modules.
    #[arg(long, value_name = "DIR")]
    pub lean_dir: Option<PathBuf>,
    /// Replace existing generated modules.
    #[arg(long)]
    pub overwrite: bool,
}

/// `nocompiler export`: one Lean file for library users.
#[derive(Args)]
pub struct ExportFileArgs {
    /// The program and the region: `ORIG.elf:FUNCTION` or `ORIG.elf:START:END` (RV64, static).
    #[arg(value_name = "ELF:FUNC")]
    pub target: String,
    /// The candidate replacement, typed assembly `CAND.s[:FUNCTION]`. Without one: the region's
    /// code, domain and ELF binding only.
    #[arg(value_name = "CANDIDATE")]
    pub candidate: Option<PathBuf>,
    /// The Lean file to write.
    #[arg(short = 'o', long = "output", value_name = "OUT.lean")]
    pub out: PathBuf,
    /// The namespace of the definitions (default: from the file name, e.g. `Generated`).
    #[arg(long, value_name = "NS")]
    pub namespace: Option<String>,
    /// The Lean project the checkers use (default: the installed or source-tree lean/).
    #[arg(long, value_name = "DIR")]
    pub lean_dir: Option<PathBuf>,
    /// Work directory for the checkers' artifacts.
    #[arg(long, value_name = "DIR")]
    pub keep: Option<PathBuf>,
}

impl ExportFileArgs {
    pub fn run(self) -> ExitCode {
        if self.out.exists() && !self.out.is_file() {
            return failed(
                Property::Equivalence,
                Scope::Region,
                Reason::InvalidInput,
                format!("{}: not a file", self.out.display()),
            );
        }
        let req = nocompiler_rel::api::ExportFileRequest {
            target: self.target,
            candidate: self.candidate,
            out: self.out,
            namespace: self.namespace,
            lean_dir: self.lean_dir.unwrap_or_else(default_lean_dir),
            keep: self.keep,
        };
        match nocompiler_rel::api::export_file(&req) {
            // Definitions and the binding, no proof claim: `exported` is not a proof status.
            Ok(mut v) => {
                if let Value::Object(m) = &mut v {
                    m.insert("command".into(), json!("export"));
                }
                finish(v, 0)
            }
            Err(e) => failed(
                Property::Equivalence,
                Scope::Region,
                Reason::InvalidInput,
                e,
            ),
        }
    }
}

#[derive(Args)]
pub struct CheckArgs {
    /// The Lean file holding the proof (compiled as its own module).
    #[arg(value_name = "FILE.lean")]
    pub file: PathBuf,
    /// The fully qualified theorem to check.
    #[arg(long, value_name = "NAME")]
    pub theorem: String,
    /// Bind the theorem to this function of a linked program: it must state the generated
    /// statement about these ELF bytes.
    #[arg(long = "for", value_name = "ELF:FUNC", requires = "candidate")]
    pub for_: Option<String>,
    /// With --for: the candidate replacement (`CAND.s[:FUNCTION]`).
    #[arg(long, value_name = "CAND", requires = "for_")]
    pub candidate: Option<PathBuf>,
    /// Trust the Lean compiler (`native_decide`, `bv_decide`): the default; kept for old
    /// command lines. `--kernel-only` accepts the standard axioms only.
    #[arg(long, hide = true)]
    pub native: bool,
    /// The Lean project (default: the installed or source-tree lean/).
    #[arg(long, value_name = "DIR")]
    pub lean_dir: Option<PathBuf>,
    /// Time limit for each Lean job in seconds.
    #[arg(long, value_name = "SECONDS")]
    pub timeout: Option<u64>,
    /// Memory limit for each Lean job, e.g. 8G.
    #[arg(long)]
    pub mem: Option<String>,
    /// Emit the report as JSON (the default; kept for symmetry with other commands).
    #[arg(long)]
    pub json: bool,
}

#[derive(Args)]
pub struct InspectArgs {
    /// The Lean file to inspect.
    #[arg(value_name = "FILE.lean")]
    pub file: PathBuf,
    /// The theorem to report on.
    #[arg(long, value_name = "NAME")]
    pub theorem: String,
    /// The Lean project (default: the installed or source-tree lean/).
    #[arg(long, value_name = "DIR")]
    pub lean_dir: Option<PathBuf>,
    /// Emit the report as JSON (the default).
    #[arg(long)]
    pub json: bool,
}

/// Print one JSON report on stdout and its status on stderr.
fn finish(report: Value, code: u8) -> ExitCode {
    eprintln!("{}", report["status"].as_str().unwrap_or_default());
    println!("{report}");
    ExitCode::from(code)
}

/// `ORIG.elf:FUNC` (FUNC may itself be `START:END`).
fn split_target(target: &str) -> Result<(&Path, &str), String> {
    match target.split_once(':') {
        Some((elf, func)) if !elf.is_empty() && !func.is_empty() => Ok((Path::new(elf), func)),
        _ => Err(format!(
            "{target:?}: expected ELF:FUNCTION or ELF:START:END"
        )),
    }
}

/// A report that establishes nothing, for an error before any Lean ran.
fn failed(property: Property, scope: Scope, reason: Reason, error: String) -> ExitCode {
    let mut r = ProofReport::new(property, scope);
    r.fail(reason, error);
    finish(r.to_json(), r.exit_code())
}

impl ExportArgs {
    fn run(self) -> ExitCode {
        let (elf, func) = match split_target(&self.target) {
            Ok(t) => t,
            Err(e) => {
                return failed(
                    Property::Equivalence,
                    Scope::Region,
                    Reason::InvalidInput,
                    e,
                );
            }
        };
        let req = nocompiler_rel::api::ExportRequest {
            elf: elf.to_path_buf(),
            func: func.to_owned(),
            candidate: self.candidate,
            lean_dir: self.lean_dir.unwrap_or_else(default_lean_dir),
            name: self.name.unwrap_or_default(),
            overwrite: self.overwrite,
        };
        match nocompiler_rel::api::export(&req) {
            // Definitions and obligations, no theorem: `exported` is not a proof status.
            Ok(mut v) => {
                if let Value::Object(m) = &mut v {
                    m.entry("status").or_insert(json!("exported"));
                    m.insert("command".into(), json!("proof export"));
                }
                finish(v, 0)
            }
            Err(e) => failed(
                Property::Equivalence,
                Scope::Region,
                Reason::InvalidInput,
                e,
            ),
        }
    }
}

impl CheckArgs {
    fn run(self) -> ExitCode {
        let lean_dir = self.lean_dir.unwrap_or_else(default_lean_dir);
        let expected = match &self.for_ {
            None => None,
            Some(target) => {
                let bound = split_target(target).and_then(|(elf, func)| {
                    nocompiler_rel::api::expected_for(
                        elf,
                        func,
                        self.candidate.as_deref(),
                        &lean_dir,
                    )
                });
                match bound {
                    Ok(e) => Some(e),
                    Err(e) => {
                        return failed(
                            Property::Equivalence,
                            Scope::Region,
                            Reason::InvalidInput,
                            format!("--for {target}: {e}"),
                        );
                    }
                }
            }
        };
        let report = check(&CheckRequest {
            lean_dir,
            file: self.file,
            theorem: self.theorem,
            // the proof mode (docs/trust.md): native unless `--kernel-only`
            trust: Trust::configured(),
            expected,
            timeout_secs: self.timeout,
            memory: self.mem,
        });
        finish(report.to_json(), report.exit_code())
    }
}

impl InspectArgs {
    fn run(self) -> ExitCode {
        // The kernel policy's audit, read for its findings rather than its verdict.
        let report = check(&CheckRequest {
            lean_dir: self.lean_dir.unwrap_or_else(default_lean_dir),
            file: self.file.clone(),
            theorem: self.theorem.clone(),
            trust: Trust::Kernel,
            expected: None,
            timeout_secs: None,
            memory: None,
        });
        let Some(audit) = report.details.get("audit") else {
            // Lean never got to the audit (the file does not compile, say): that report says why.
            return finish(report.to_json(), report.exit_code());
        };
        finish(
            json!({
                "schema_version": 2,
                "command": "proof inspect",
                "status": "inspected",
                "file": self.file.display().to_string(),
                "theorem": self.theorem,
                "audit": audit,
                "kernel_check": report.to_json()["status"],
            }),
            0,
        )
    }
}

impl ProofCommand {
    pub fn run(self) -> ExitCode {
        match self {
            Self::Export(args) => args.run(),
            Self::Check(args) => args.run(),
            Self::Inspect(args) => args.run(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn targets_split_at_the_first_colon() {
        assert_eq!(split_target("a.elf:f").unwrap(), (Path::new("a.elf"), "f"));
        assert_eq!(
            split_target("a.elf:0x10:0x20").unwrap(),
            (Path::new("a.elf"), "0x10:0x20")
        );
        assert!(split_target("a.elf").is_err());
        assert!(split_target("a.elf:").is_err());
        assert!(split_target(":f").is_err());
    }
}
