//! `nocompiler typed …`: tools that tie typed-assembly text to compiled code.
//!
//! None of these proves anything: `skeleton` writes a function of an object as assembly,
//! `annotate` inserts the annotation lines, `verify-text` checks that the text is exactly the
//! object's function, and `image-proof` writes the Lean step lemmas of a linked address range.

use std::process::ExitCode;

use clap::Subcommand;

use crate::{image_proof, skeleton};

#[derive(Subcommand)]
pub enum TypedCommand {
    Skeleton(skeleton::cli::SkeletonArgs),
    Annotate(skeleton::cli::AnnotateArgs),
    VerifyText(skeleton::cli::VerifyArgs),
    ImageProof(image_proof::ImageProofArgs),
}

impl TypedCommand {
    pub fn run(self) -> ExitCode {
        use skeleton::cli;
        ExitCode::from(match self {
            Self::Skeleton(args) => cli::report("skeleton", cli::skeleton(args)),
            Self::Annotate(args) => cli::report("annotate", cli::annotate(args)),
            Self::VerifyText(args) => cli::report("verify-text", cli::verify_text(args)),
            Self::ImageProof(args) => return args.run(),
        })
    }
}
