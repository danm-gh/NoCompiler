//! `nocompiler replace …`: may a candidate replace functions of a linked program?
//!
//! `replace prove ORIG.elf:FUNC[,FUNC] CANDIDATE` builds the strongest theorem available for the
//! ELF's instruction set and reports the level reached and the remaining assumptions; it exits 0
//! only when that theorem was built and checked. `replace export` writes the same Lean modules
//! without building them, so it never reports a theorem.

use std::process::ExitCode;

use clap::Subcommand;
use nocompiler_rel::prove::VerifyArgs;

#[derive(Subcommand)]
pub enum ReplaceCommand {
    /// Prove that CANDIDATE may replace FUNC in ORIG.elf (`ORIG.elf:FUNC[,FUNC] CANDIDATE`).
    ///
    /// The ISA comes from the ELF; the JSON report gives the level reached and the remaining
    /// assumptions.
    Prove(VerifyArgs),
    /// Write the Lean modules of `replace prove` without building them (no theorem; RV64).
    Export(VerifyArgs),
}

impl ReplaceCommand {
    pub fn run(self) -> ExitCode {
        match self {
            // `export` carries `--no-build`, added by the alias layer (crate::commands::aliases).
            Self::Prove(args) | Self::Export(args) => args.run(),
        }
    }
}
