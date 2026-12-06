//! Lean proof infrastructure shared by `nocompiler-typed` and `nocompiler-rel`:
//! - [`lean_runtime`]: one Lean job under a wall-clock and memory limit;
//! - [`lean_dir`]: where the Lean project is;
//! - [`axioms`]: the axiom policy and the in-file axiom report;
//! - [`check`]: `proof check FILE --theorem T [--for …]` as a library call;
//! - [`audit`]: the trusted audit of a built artifact (theorem, statement, axioms, hand modules);
//! - [`artifact`]: sha256 binding of the files a theorem is about;
//! - [`report`]: the unified proof report.

pub mod artifact;
pub mod audit;
pub mod axioms;
pub mod check;
pub mod lean_dir;
pub mod lean_runtime;
pub mod report;
