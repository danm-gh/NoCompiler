# Documentation

Start at [architecture.md](architecture.md): the layers, the specification, guides and
implementation pages.

## Typed RISC-V

- [guides/cli.md](reference/cli.md): the commands; [specification/](specification/): what is proved;
  [implementation/](implementation/): how the checkers work; [typed/frontend.md](guides/compile.md): compiling source.
- [tests/typed/corpus/](../tests/typed/corpus/README.md): the shared corpus, including musl as
  compiled.
- [ROADMAP.md](ROADMAP.md): the order of work.

## The machine model

- [specification/execution.md](specification/execution.md): step relations, `Reach`, `Exec`;
  [specification/memory-safety.md](specification/memory-safety.md): `Spec`, `VerifiedImg`, adequacy to the
  hardware step, and ⟦σ⟧ as a `Spec`.
- [trust.md](trust.md): what a result depends on.
- [isa/environment.md](specification/environment.md): the Linux syscall model.

## Repository layout

| Path | What |
| --- | --- |
| `lean/isa/rv64/` | RV64 instruction definitions, decoder, and evaluator |
| `lean/isa/aarch64/` | AArch64 instruction definitions, decoder, and evaluator, including local instruction extensions |
| `lean/NoCompiler/` | environment and permission-checked step models, specifications, typed and relational checkers, and shared proof logic in `Core/` |
| `lean/tools/` | the AArch64 execution and decoder test tools |
| `lean/TypedTests/` | kernel-checked tests of `Typed/`, kept out of the core library |
| `crates/nocompiler-typed` | the Rust checker (being written) |
| `crates/nocompiler-*` (the rest) | the binary analysis toolkit: loaders, decoders, SLEIGH, IR, analysis, decompiler, differ, annotation store; `nocompiler-cli` is the `nocompiler` binary |
| `tests/typed/corpus/` | typed programs and their expected verdicts, shared by both checkers |
| `examples/musl/` | annotated musl functions for the trial |
| `fixtures/` | the toolkit's test corpus (sources; `scripts/toolkit/build-fixtures.sh` builds it) |
| `scripts/ci/local.sh` | the CI jobs, run locally |
| `benchmarks/` | benchmark drivers, trial reproduction scripts, chart rendering, and musl proof examples in `lean/Examples/Musl/` |
| `scripts/toolkit/` | toolkit fixtures, release tooling, and regression checks |
| `skills/` | an agent skill for the toolkit commands |

Some of these paths appear as the agents land their work; a path that is not in the tree
yet is in progress.

## Binary analysis toolkit

[toolkit/README.md](toolkit/README.md): the [manual](toolkit/MANUAL.md), the
[design](toolkit/design.md) and the [results](../benchmarks/reverse-engineering/toolkit/results.md).
