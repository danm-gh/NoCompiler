//! Typed AArch64 assembly: the text front end, the checker whose rules are the
//! Lean checker's (lean/NoCompiler/A64), and the Lean export. Annotations, signatures, the
//! solver and the command line are shared with RISC-V; `crate::target` selects the ISA.

pub mod check;
pub mod cli;
pub mod export;
pub mod parse;
