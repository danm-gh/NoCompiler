# Examples

NoCompiler is a Lean library with a command-line front end
([docs/guides/lean-library.md](../docs/guides/lean-library.md)). The examples come in two kinds.
Command-line examples are inputs for `nocompiler`. Lean examples are proofs written against the
library directly. Both kinds end in theorems the Lean kernel checks.

## Command line

| Directory | What | Command |
| --- | --- | --- |
| [typed/](typed/) | typed assembly for RV64 (`sum.s`, `cobs.s`, `hello.s`) and AArch64 (`a64/`), with the C sources | `nocompiler safe check\|prove` |
| [musl/](musl/) | annotated musl functions (`ann/` holds the annotations) | `nocompiler safe check\|prove` |
| [c-typed/](c-typed/), [rust-typed/](rust-typed/README.md) | contracts for compiled C and Rust | `nocompiler compile` |
| [rel/](rel/) | function pairs for equivalence (RV64; AArch64 in `a64/`), certificates (`*.rel`), lemma files | `nocompiler equiv check\|prove` |
| [rel/goals/](rel/goals/) | a residual goal of the relational checker and its Lean proof | `nocompiler equiv prove … --lemmas parity.lem` |
| [deploy/](deploy/) | linked ELF pairs: function binding, in place, AArch64 Linux start-up (`build.sh`, `check.sh`) | `nocompiler equiv prove ORIG.elf CAND.elf --function F` |
| [l4gen/](l4gen/) | linked programs with functions to replace (`build.sh`) | `nocompiler equiv prove ORIG.elf CAND.s --function F` |
| [elf/](elf/) | linked ELF files for the toolkit and binding tests | `nocompiler analyze …` |

## Lean

| File | What |
| --- | --- |
| `examples/lean/LeanExamples/*.lean` | the library route with the tactics: automatic safety, residual goals, functional correctness, a relational proof with a hand-closed goal, composition ([guide](../docs/guides/lean-library.md#examples)) |
| [lean/Examples/SumCorrect.lean](../lean/Examples/SumCorrect.lean) | safety of `sum` from the typed checker, then what it computes, proved by hand ([guide](../docs/guides/handwritten-proofs.md)) |
| [rel/goals/parity.lean](rel/goals/parity.lean) | a residual goal (`HandGoal`) closed in Lean |
| [rel/tflm/rdpot_Proof.lean](rel/tflm/rdpot_Proof.lean) | an equivalence proof for a TFLM kernel rewrite |
| [benchmarks/memory-safety/musl-rv64/lean/](../benchmarks/memory-safety/musl-rv64/lean/) | musl functions: checker results reused in hand proofs |
