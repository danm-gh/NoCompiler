//! `nocompiler equiv …`: equivalence of two functions.
//!
//! The verbs mean the same in every group: `check` runs the fast checkers and never reports a
//! proof, `infer` searches for certificates, and `prove` asks Lean for the theorem and exits 0
//! only when it is established. The options are the relational checker's own
//! (`nocompiler_rel::cli`); `prove` always requires the Lean theorem (the old `--prove` flag is
//! implied), and `check` never asks for one.

use std::process::ExitCode;

use clap::Subcommand;
use nocompiler_rel::cli as rel;

#[derive(Subcommand)]
pub enum EquivCommand {
    /// Run the equivalence checkers on two functions; reports `checker-accepted`, never a proof.
    ///
    /// `equiv check LEFT.s[:F] RIGHT.s[:F]` (or linked `FILE.elf:F`) runs the checkers without
    /// building a theorem. `equiv check --left FILE:ENTRY:SIZE --right FILE:ENTRY:SIZE` runs the
    /// RV64 straight-line checker on linked ranges.
    Check(rel::ProveArgs),
    /// Search for RV64 certificates relating two linked ranges.
    Infer(rel::InferArgs),
    /// Prove equivalence in Lean; exits 0 only when the theorem is established.
    Prove(rel::ProveArgs),
    /// Convert or explain a relational certificate.
    Cert(nocompiler_rel::relcert::CertArgs),
    /// Assemble and link a function and print ELF:ENTRY:SIZE.
    Link {
        source: String,
        dir: String,
        tag: Option<String>,
    },
    /// Print the active SMT solvers.
    Solvers,
    /// Check lemmas and report their provenance.
    Lemmas(rel::LemmaArgs),
    /// Print the regions and input ranges of an RV64 signature as JSON.
    Sig { source: String },
    /// `equiv check --left … --right …` (linked ranges), after alias normalization.
    #[command(hide = true)]
    CheckRanges(rel::CheckArgs),
    /// Deprecated: `replace prove ORIG.elf:FUNC CANDIDATE`.
    #[command(hide = true)]
    Verify(nocompiler_rel::prove::VerifyArgs),
    /// Deprecated: `replace prove ORIG.elf:FUNC CANDIDATE`.
    #[command(hide = true)]
    L4(nocompiler_rel::l4gen::L4Args),
}

impl EquivCommand {
    pub fn run(self) -> ExitCode {
        use rel::EquivCommand as R;
        match self {
            // `check` and `prove` differ only in the `--prove` flag the alias layer adds to
            // `prove` (crate::commands::aliases), so both are the relational checker's `prove`.
            Self::Check(args) | Self::Prove(args) => R::Prove(args).run(),
            Self::Infer(args) => R::Infer(args).run(),
            Self::Cert(args) => R::Cert(args).run(),
            // Through the relational checker's parser, which validates the tag.
            Self::Link { source, dir, tag } => rel::run(
                [String::from("link"), source, dir]
                    .into_iter()
                    .chain(tag)
                    .collect(),
            ),
            Self::Solvers => R::Solvers.run(),
            Self::Lemmas(args) => R::Lemmas(args).run(),
            Self::Sig { source } => R::Sig { source }.run(),
            Self::CheckRanges(args) => R::Check(args).run(),
            Self::Verify(args) => R::Verify(args).run(),
            Self::L4(args) => R::L4(args).run(),
        }
    }
}
