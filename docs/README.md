# Documentation

NoCompiler is a Lean 4 library for verifying machine code, with a command-line front end
([guides/lean-library.md](guides/lean-library.md)): everything the `nocompiler` command proves
is a Lean theorem you can also state and prove against the library directly. It checks machine
code, not source. For RV64 (RV64IM + Zba + Zbb), AArch64 and
Thumb-2 (Armv7E-M, Cortex-M4/M7; experimental) it proves, in Lean 4 against a formal model of
each instruction set:

- **memory safety**: a function stays within the memory its signature grants, and does not
  fault (`VerifiedImg` of the signature's meaning ⟦σ⟧);
- **functional equivalence**: an original and a rewritten function compute the same result
  (`PartialEquiv`, and total equivalence where termination is shown);
- **whole-program replacement**: a linked ELF with one region replaced behaves like the
  original, under the deployment assumptions the report lists (`TotalRefine`).

A result is either *checker-accepted* (a Rust checker said yes) or *proved* (a theorem the Lean
kernel checked about the bytes of the linked image). [trust.md](trust.md) says what each
depends on; [architecture.md](architecture.md) shows how the layers fit.

## Contents

```
docs/
├── architecture.md          the layers and the pipeline
├── trust.md                 what a result depends on
├── specification/           what is proved
├── guides/                  how to use it
├── reference/               syntax, commands, support matrix
├── implementation/          how the checkers work
│   └── isa/                 per-ISA models and adapters
├── deployment/              from an ELF file to a running process
├── results/                 evaluations (benchmark results live in benchmarks/)
├── audit/                   statement and ISA-model audits
├── toolkit/                 the binary analysis toolkit
└── paper/, blog/, demo/     papers, posts, the demo
```

- [specification/](specification/README.md): what is proved
  - [execution.md](specification/execution.md): the machine, step relations, `Reach`, `Exec`
  - [memory-safety.md](specification/memory-safety.md): `Spec`, `VerifiedImg`, ⟦σ⟧, hardware adequacy
  - [equivalence.md](specification/equivalence.md): equivalence of two functions, per ISA
  - [replacement.md](specification/replacement.md): whole-program replacement
  - [environment.md](specification/environment.md): the Linux system-call model
- [guides/](guides/README.md): how to use it
  - [lean-library.md](guides/lean-library.md): NoCompiler as a Lean library: checkers, tactics, residual goals, export
  - [typed-assembly.md](guides/typed-assembly.md): writing and checking typed assembly
  - [compile.md](guides/compile.md): `nocompiler compile` for C, C++ and Rust
  - [handwritten-proofs.md](guides/handwritten-proofs.md): proving more by hand in Lean
- [reference/](reference/README.md): syntax, commands, coverage
  - [syntax.md](reference/syntax.md): the annotation language
  - [cli.md](reference/cli.md): commands, exit codes, output formats
  - [support-matrix.md](reference/support-matrix.md): ISA × feature, with the backing tests
- [implementation/](implementation/README.md): how the checkers work
  - [checker.md](implementation/checker.md): the Rust and Lean type checkers
  - [relational-checker.md](implementation/relational-checker.md): the equivalence checker
  - [isa-adapters.md](implementation/isa-adapters.md), [layered-soundness.md](implementation/layered-soundness.md): one soundness proof shared by all ISAs
  - [isa/](implementation/isa/README.md): [RV64](implementation/isa/rv64.md), [AArch64](implementation/isa/aarch64.md), [Armv7E-M / Thumb-2](implementation/isa/armv7em.md)
  - design notes: [type-guided.md](implementation/type-guided.md), [replacement-notes.md](implementation/replacement-notes.md), [multi-region.md](implementation/multi-region.md), [rust-shared.md](implementation/rust-shared.md), [linked-image-reuse.md](implementation/linked-image-reuse.md)
- [deployment/](deployment/README.md): ELF images, Linux `execve`, Cortex-M reset
- [results/](results/README.md): evaluations and links to the benchmark results
- [audit/](audit/statements.md), [toolkit/](toolkit/README.md), [demo/](demo/README.md), [ROADMAP.md](ROADMAP.md)

## Repository layout

| Path | What |
| --- | --- |
| `lean/isa/{rv64,aarch64,armv7em}/` | instruction definitions, decoders and evaluators per ISA; `aarch64/Arm64/Trusted/` is the vendored DeepMind Arm model |
| `lean/isa/shared/` | memory and access definitions shared by the ISA models |
| `lean/NoCompiler/ISA/{RV64,AArch64,Armv7EM}/` | per-ISA machine, specification, adequacy, lowering, typed and relational adapters |
| `lean/NoCompiler/Core/` | ISA-independent reachability, calls, composition, refinement |
| `lean/NoCompiler/Typed/` | the type language, ⟦σ⟧, the Lean type checker and its soundness |
| `lean/NoCompiler/Rel/` | the relational (equivalence) checker and its soundness; `Rel/Replacement/`: whole-program replacement, a composition method for equivalence and refinement |
| `lean/NoCompiler/Deployment/` | ELF parsing, code binding, Linux and Cortex-M start-up models |
| `lean/TypedTests/`, `lean/RelTests/` | kernel-checked tests and end-to-end fixtures |
| `lean/Examples/` | hand-written proofs on top of checker results |
| `lean/L4Gen/`, `lean/tools/` | generated replacement certificates; execution and decoder test tools |
| `crates/nocompiler-typed` | the Rust type checker |
| `crates/nocompiler-rel` | the Rust relational checker and the Lean proof driver |
| `crates/nocompiler-proof` | `proof export/check/inspect`: compiling and auditing Lean proofs |
| `crates/nocompiler-frontend` | `nocompiler compile` |
| `crates/nocompiler-cli` | the `nocompiler` binary |
| `crates/nocompiler-*` (the rest) | the binary analysis toolkit: loaders, decoders, SLEIGH, IR, analysis, decompiler, differ |
| `tests/typed/corpus/`, `tests/negative/` | typed programs with expected verdicts; negative tests |
| `examples/` | command-line and Lean examples ([README](../examples/README.md)) |
| `benchmarks/` | memory safety, equivalence, optimization and reverse-engineering benchmarks ([README](../benchmarks/README.md)) |
| `fixtures/` | the toolkit's test corpus |
| `scripts/` | CI (`scripts/ci/local.sh`), compile helpers, toolkit tooling |
| `skills/` | an agent skill for the `nocompiler` commands |
