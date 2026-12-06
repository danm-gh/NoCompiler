# Typed assembly: implementation documents

| File | What |
| --- | --- |
| [cli.md](../guides/cli.md) | verification commands, exit codes, result formats; `safe skeleton`/`annotate`/`verify-text` |
| [syntax.md](../specification/typed-assembly.md) | the annotation syntax both checkers read (`#:` comments in ordinary assembly) |
| [checkers.md](../implementation/checker.md) | the Rust and Lean type checkers, what Rust exports for Lean, what is trusted |
| [relational.md](../specification/equivalence.md) | the equivalence checker, its soundness theorem, certificates, `verify` |
| [frontend.md](frontend.md) | `nocompiler compile` for C, C++ and Rust |

The machine model and trust base are in [../isa/](../isa/README.md). The shared test corpus is
[`tests/typed/corpus/`](../../tests/typed/corpus/README.md).
