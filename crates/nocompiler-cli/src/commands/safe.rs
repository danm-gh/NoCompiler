//! `nocompiler safe …`: typed-assembly safety commands.

use std::process::ExitCode;

use clap::Subcommand;

use crate::{image_proof, skeleton};

#[derive(Subcommand)]
pub enum SafeCommand {
    /// Check the contracts of a typed assembly file.
    Check(nocompiler_typed::cli::CheckArgs),
    /// Check a group of typed RV64 or Thumb-2 assembly files.
    Link(nocompiler_typed::cli::LinkArgs),
    /// Request kernel-checked safety theorems for selected functions.
    Prove(nocompiler_rel::kernel::Args),
    ImageProof(image_proof::ImageProofArgs),
    Skeleton(skeleton::cli::SkeletonArgs),
    Annotate(skeleton::cli::AnnotateArgs),
    VerifyText(skeleton::cli::VerifyArgs),
}

impl SafeCommand {
    pub fn run(self) -> ExitCode {
        use skeleton::cli;
        ExitCode::from(match self {
            Self::Check(args) => return nocompiler_typed::cli::check_file(args),
            Self::Link(args) => return nocompiler_typed::cli::link(args),
            Self::Prove(args) => return args.run(),
            Self::ImageProof(args) => return args.run(),
            Self::Skeleton(args) => cli::report("skeleton", cli::skeleton(args)),
            Self::Annotate(args) => cli::report("annotate", cli::annotate(args)),
            Self::VerifyText(args) => cli::report("verify-text", cli::verify_text(args)),
        })
    }
}
