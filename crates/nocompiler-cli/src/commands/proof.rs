//! `nocompiler proof …`: Lean proof artifacts on their own.
//!
//! `proof export ELF:FUNC` writes the Lean definitions of a function of a linked program and the
//! obligations a proof of it must discharge, whatever the checkers say about it; `proof check`
//! checks a (possibly hand-written) theorem against those definitions and the ELF bytes; `proof
//! inspect` reports what a proof file states and which axioms it uses.
//!
//! These are front ends of the `nocompiler-proof` library (Lean runner, axiom audit, binding
//! of a theorem to the ELF bytes). Until that library is available they report
//! `not-established` with the reason, and exit 1: a proof command never succeeds without a
//! checked proof.

use std::path::PathBuf;
use std::process::ExitCode;

use clap::{Args, Subcommand};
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

impl ProofCommand {
    fn name(&self) -> &'static str {
        match self {
            Self::Export(_) => "export",
            Self::Check(_) => "check",
            Self::Inspect(_) => "inspect",
        }
    }

    pub fn run(self) -> ExitCode {
        let report = json!({
            "schema_version": 1,
            "command": format!("proof {}", self.name()),
            "status": "not-established",
            "reason": "unsupported",
            "error": "this build has no nocompiler-proof library; \
                      use `replace prove` or `equiv prove` for a checked theorem",
        });
        eprintln!("not-established");
        println!("{report}");
        ExitCode::from(1)
    }
}
