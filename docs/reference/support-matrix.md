# Support matrix

What each ISA supports and by whom it is established. **Rust**: the Rust checker (`safe check`, *checker-accepted*). **Lean**: the Lean checker and its soundness theorem (`safe prove`, a theorem). **Hand**: a hand-written Lean proof on top of the checker's result has been done for this feature. ✓ means supported and covered by a test; — means not supported or not covered. Thumb-2 is experimental.

## Memory safety

| Feature | RV64 Rust | RV64 Lean | RV64 Hand | AArch64 Rust | AArch64 Lean | Thumb-2 Rust | Thumb-2 Lean |
| --- | --- | --- | --- | --- | --- | --- | --- |
| scalar memory | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| loops | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| calls | ✓ | ✓ | — | ✓ | ✓ | ✓ | ✓ |
| partial correctness (no termination) | ✓ | ✓ | — | ✓ | ✓ | ✓ | — |
| capability transfer (`take`/`give`, heap) | ✓ | — | — | ✓ | ✓ | ✓ | — |
| against a linked binary | ✓ | ✓ | — | ✓ | ✓ | ✓ | ✓ |
| whole process (launch or reset to exit) | — | ✓ | ✓ | — | ✓ | — | ✓ |

## Equivalence and replacement

| | RV64 | AArch64 | Thumb-2 |
| --- | --- | --- | --- |
| two functions (Lean) | ✓ | ✓ | ✓ (finished runs only) |
| program / deployment scope (replacement) | ✓ | ✓ | ✓ |

## Compilation (`nocompiler compile`)

| | RV64 | AArch64 | Thumb-2 |
| --- | --- | --- | --- |
| from C/C++ (clang) | ✓ | ✓ | ✓ |
| from Rust | ✓ | ✓ | ✓ |
| `--prove` | ✓ | ✓ | ✓ |

What each kind of result states: [specification/memory-safety.md](../specification/memory-safety.md), [specification/equivalence.md](../specification/equivalence.md), [specification/replacement.md](../specification/replacement.md).
