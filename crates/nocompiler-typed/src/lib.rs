//! Typed RISC-V and AArch64 assembly, v0 (docs/Tab 1.md): the checker for safe functions.
//!
//! The checker is trusted until the Lean-verified one exists (docs/typed/decisions.md,
//! I2): "safe" means "accepted by this crate".

pub mod a64;
pub mod asm;
mod certgen;
pub mod cfg;
pub mod check;
pub mod cli;
pub mod export;
pub mod formula;
pub mod indirect;
pub mod isa;
pub mod lean_runtime;
pub mod ledger;
pub mod lin;
pub mod link;
pub mod object;
pub mod presburger;
pub mod prove;
pub mod sig;
pub mod syntax;
pub mod target;
