//! `nocompiler equiv …`: equivalence or refinement of an original and a candidate, at every
//! scope: two functions, functions replaced inside a linked program, two whole programs, launch
//! to exit (docs/reference/cli.md, "Equivalence scopes"). L1–L4 are not commands: the report's
//! `scope` says what was proved, and the checker picks the route (region replacement, DAG, …).
//!
//! The verbs mean the same in every group: `check` runs the fast checkers and never reports a
//! proof, `infer` searches for certificates, and `prove` asks Lean for the theorem and exits 0
//! only when it is established. The options are the relational checker's own
//! (`nocompiler_rel::cli`); `prove` always requires the Lean theorem (the old `--prove` flag is
//! implied), and `check` never asks for one.

use std::process::ExitCode;

use clap::{Args, Subcommand};
use nocompiler_rel::cli as rel;
use nocompiler_rel::prove::{Property, Scope, VerifyArgs};

/// `equiv prove`: the relational checker's options, and the scope of the statement.
///
/// Program and deployment scopes are routed to the replacement route before parsing
/// (crate::commands::aliases), so this command only sees two functions.
#[derive(Args)]
#[group(skip)]
pub struct ProveArgs {
    #[command(flatten)]
    args: rel::ProveArgs,
    /// What the theorem covers: `function` (two functions; the default for them), `program` or
    /// `deployment` (from launch or reset to exit). Default: inferred from the inputs.
    #[arg(long, value_enum)]
    scope: Option<Scope>,
    /// The relation: `equivalence` (the default where it is defined) or `refinement`
    /// (deployment results are refinement).
    #[arg(long, value_enum)]
    property: Option<Property>,
    /// Program scope: the functions of ORIG.elf the candidate replaces (`F[,G…]`, one candidate
    /// per function; `F=G` or `F=0xSTART:0xEND` names the candidate ELF's code).
    #[arg(long, value_name = "F[,G…]")]
    function: Option<String>,
}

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
    /// Prove equivalence (or refinement) in Lean; exits 0 only when the theorem is established.
    ///
    /// `equiv prove ORIG.s[:F] CAND.s[:F]`: two functions. `equiv prove ORIG.elf CAND.elf`: two
    /// programs. `equiv prove ORIG.elf CAND.s|CAND.elf --function F[,G]`: the program with F, G
    /// replaced. The report's `scope` (function, region, program, deployment) and `property`
    /// say what was proved.
    Prove(ProveArgs),
    /// Write the Lean modules of a program-scope `equiv prove` without building them (no
    /// theorem).
    Export(VerifyArgs),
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
    /// `equiv prove` at program or deployment scope, after alias normalization (also the old
    /// `verify` and `replace prove`).
    #[command(hide = true)]
    Verify(VerifyArgs),
    /// Deprecated: `equiv prove ORIG.elf CANDIDATE --function FUNC`.
    #[command(hide = true)]
    L4(nocompiler_rel::l4gen::L4Args),
}

impl EquivCommand {
    pub fn run(self) -> ExitCode {
        use rel::EquivCommand as R;
        match self {
            // `check` and `prove` differ only in the `--prove` flag the alias layer adds to
            // `prove` (crate::commands::aliases), so both are the relational checker's `prove`.
            Self::Check(args) => R::Prove(args).run(),
            Self::Prove(ProveArgs {
                args,
                scope,
                property: _,
                function,
            }) => {
                // Two functions prove equivalence, which is also the refinement asked for.
                if function.is_some() || scope.is_some_and(|s| s > Scope::Function) {
                    eprintln!(
                        "error: --scope program|deployment and --function take ORIG.elf CANDIDATE"
                    );
                    return ExitCode::from(2);
                }
                R::Prove(args).run()
            }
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
            Self::Verify(args) | Self::Export(args) => R::Verify(args).run(),
            Self::L4(args) => R::L4(args).run(),
        }
    }
}
