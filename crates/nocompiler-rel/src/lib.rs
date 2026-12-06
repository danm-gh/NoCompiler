//! nocompiler-rel: relational (equivalence) checking of RISC-V functions.
//!
//! The command line is `cli::run` (the `nocompiler-rel` binary, and `nocompiler equiv`).

pub mod a64;
mod a64_infer;
pub mod api;
pub mod check;
pub mod checker;
pub mod cli;
pub mod deploy;
pub mod emu;
pub mod equivalence;
pub mod infer;
/// `safe prove` moved to `nocompiler_typed::safe_prove`; this path stays.
pub mod kernel {
    pub use nocompiler_typed::safe_prove::*;
}
pub mod l4gen;
pub mod l4multi;
pub mod linalg;
mod linked_region;
pub mod prove;
pub mod relcert;
pub mod replacement;
pub mod rules;
pub mod sigpre;
pub mod smt;
pub mod thumb;
mod thumb_infer;

/// The relational certificate (layout name of `relcert`, P10).
pub mod certificate {
    pub use crate::relcert::*;
}

/// Certificate inference (layout name of `infer`, P10).
pub mod inference {
    pub use crate::infer::*;
}
