//! Typed ARMv7E-M / Thumb-2 assembly checker, Lean exporter, and CLI driver.
//!
//! Reuses the shared annotation grammar (`crate::syntax`), signature resolver (`crate::sig`),
//! linear expressions (`crate::lin`), Presburger solver (`crate::presburger`), and ledger/proof
//! infrastructure (`crate::cli`, `crate::prove`).
//!
//! Without `--prove`, acceptance is checked in Rust; with `--image FILE.elf --export-lean OUT.lean
//! --prove`, the exported `NoCompiler.Armv7em.Fn` is re-checked by the Lean kernel against the
//! real ELF32 halfwords via `Armv7em.Fn.check_sound`.

pub mod check;
pub(crate) mod cli;
pub mod export;
pub mod parse;
