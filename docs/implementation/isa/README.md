# ISA models and adapters

Each ISA has a decoder and instruction semantics (`lean/isa/<isa>/`), a permission-checked step
relation and adapters to the shared typed and relational checkers
(`lean/NoCompiler/ISA/<ISA>/`). The shared part is described in
[isa-adapters.md](../isa-adapters.md) and [layered-soundness.md](../layered-soundness.md).

| ISA | Pages |
| --- | --- |
| RV64 (RV64IM + Zba + Zbb) | [rv64.md](rv64.md): the mixed-width byte-addressed model used by relational and replacement proofs |
| AArch64 | [aarch64.md](aarch64.md): the extension layer beside the vendored Arm model; [aarch64-lowering.md](aarch64-lowering.md): lowering coverage of the two checkers |
| Armv7E-M / Thumb-2 (experimental) | [armv7em.md](armv7em.md): model, status and testing against qemu; [armv7em-capabilities.md](armv7em-capabilities.md): capability features in the Lean checker |

Support per feature: [reference/support-matrix.md](../../reference/support-matrix.md).
