# Implementation: how the checkers work

The Rust checkers are fast and untrusted for proved results; the Lean checkers are proved
sound, so their acceptance is a theorem. What they establish is specified in
[specification/](../specification/README.md).

| Page | What |
| --- | --- |
| [checker.md](checker.md) | the Rust and Lean type checkers, what Rust exports for Lean |
| [relational-checker.md](relational-checker.md) | the equivalence checker: path, DAG and bit-vector routes, certificate inference, hand-proved goals |
| [isa-adapters.md](isa-adapters.md) | one program-point type and transfer shared by the ISA adapters |
| [layered-soundness.md](layered-soundness.md) | one soundness proof across ISAs: the lowering layers |
| [isa/](isa/README.md) | per-ISA models: RV64, AArch64, Armv7E-M / Thumb-2 |

Design notes (section numbers cited from code comments refer to these):

| Page | What |
| --- | --- |
| [type-guided.md](type-guided.md) | type-guided relational checking: typed facts as equivalence cut points |
| [replacement-notes.md](replacement-notes.md) | whole-program replacement: definitions, derivations of the discharged hypotheses, scans |
| [multi-region.md](multi-region.md) | replacing several regions of one program |
| [rust-shared.md](rust-shared.md) | the shared Rust typed checker |
| [linked-image-reuse.md](linked-image-reuse.md) | reusing proofs across linked images |
