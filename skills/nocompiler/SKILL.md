---
name: nocompiler
description: Write, check, and prove NoCompiler Typed Assembly for RV64 and AArch64, and prove optimized RV64 functions equivalent to their originals. Use for function contracts, memory capabilities, loop invariants, annotations generated from Rust, C and C++ source (`nocompiler compile`), Lean 4 verification of linked ELF code, and checking that a rewrite (by a compiler, superoptimizer, LLM, or by hand) computes the same as the original machine code.
---

# NoCompiler

NoCompiler checks RV64 and AArch64 machine code with one command, `nocompiler`.
The commands, flags, annotation grammar and messages are the same for both; the
target comes from `--target riscv64|aarch64`, the ELF header of `--image`, or the
file's instructions (AArch64 profile and register names: docs/reference/syntax.md,
"Targets"). For AArch64, `nocompiler safe check|prove` are available; `equiv check`,
`--certs` and `--object` are RISC-V only for now.

- `nocompiler safe`: memory safety of typed assembly under explicit contracts;
- `nocompiler equiv`: equivalence (or refinement) of an original and a candidate:
  two functions (`equiv prove ORIG.s:fn OPT.s:fn`), a linked program with some
  functions replaced (`equiv prove ORIG.elf CAND.s --function fn`), or two whole
  programs (`--scope program|deployment`). The report's `scope` says which.

Each has a fast Rust checker for diagnostics and a Lean 4 proof for the verdict.
Proofs are about the linked ELF, which must match the intended deployment
artifact. `prove` writes and checks Lean modules, so run them inside
a NoCompiler checkout (they use its `lean/` directory).

```sh
cargo build --locked --release -p nocompiler-cli   # target/release/nocompiler
(cd lean && lake build NoCompiler)                 # once, for the Lean proofs
```

## Check an assembly function

```sh
nocompiler safe check examples/typed/sum.s
```

Read the [annotation grammar](../../docs/reference/syntax.md) before writing or
changing contracts. Describe the function's entry registers, accessible regions
and permissions, and stack use. Add invariants at loop entries and a decreases
measure when the proof requires termination. Check call-site obligations
against the callee's contract. For a failed check, inspect the first outstanding
obligation before revising an annotation. Preserve the API's valid inputs
when choosing entry conditions.

## Prove the linked code

```sh
nocompiler safe check annotated.s --image program.elf \
  --export-lean Proof.lean --prove --certs --ledger ledger.json
```

Use `nocompiler safe check A.s B.s ...` to check across assembly files. Read the
[proof export and linking guide](../../docs/implementation/checker.md) for whole-program
proofs and [the Lean checker guide](../../docs/implementation/checker.md) for the
machine model and theorems. Report Rust checker acceptance (`checked`), Lean
proof (`proved`), and Lean proof with external callee contracts
(`proved_assuming`) explicitly. All three are conditional on the function's
entry contract.

## Prove a rewrite equivalent

```sh
nocompiler equiv check ORIG.s:fn OPT.s:fn --outs a0           # the Rust checker's verdict
nocompiler equiv prove ORIG.s:fn OPT.s:fn --outs a0           # the Lean theorem, as JSON
```

`--outs` names the result registers (`--outs ''` for none: memory only). The
verdict is `accept` with a `proof` status (`total`: both functions terminate and
agree on every input satisfying the precondition) or a rejection with the
reasons. When both sides have typed signatures the theorem also covers memory
safety of the candidate under the original's contract. The theorem is conditional on the
precondition: the signatures' entry conditions, or the facts you state with
`--sext a0,a1` (int32 arguments), `--range REG:LO:HI`, `--region REG:OFF:LEN`
(disjoint buffers) and `--pre`. State only what the callers guarantee.

How it proves, by the shape of the code:

- straight-line code: a shared expression graph checked in Lean; for rewrites
  that need algebra (carry splits, reassociated multiplications), add rewrite
  lemmas with `--lemmas FILE.lem` (proved by SMT or given a Lean proof);
- loop-free code with branches: `--bv` (symbolic execution and `bv_decide`);
- loops: a relational certificate (cut points and invariants), inferred
  automatically or given with `--cert FILE` in the text notation of
  `crates/nocompiler-rel/src/relcert.rs`; on a rejection, edit the certificate
  and the reasons it prints.

While iterating, use the fast checker before running Lean:
`nocompiler equiv link FILE.s:fn DIR TAG` prints `ELF:ENTRY:SIZE` for each side,
and `nocompiler equiv check --left L --right R --outs 10` compares loop-free
code in seconds (no proof; "not shown equal" is not a counterexample). Lean
jobs run one at a time under a memory cap (`--mem`, default 8G) and a time
limit (`--timeout`). Read
[the relational checker guide](../../docs/specification/equivalence.md) for the
certificate format, lemmas, preconditions and examples (`examples/rel/`).

## Generate annotations for Rust, C and C++

Use `nocompiler compile` for the supported source-to-RV64 pipeline:
`nocompiler compile foo.c --function foo -o out/` for C (`.cpp`, `.cc`, `.cxx` for
C++), `nocompiler compile --bin my_app --function my_app::foo -o out/` for a Cargo
project. It builds the code, generates annotations from compiler and machine-code
information and type-checks them against the final linked ELF; add `--prove` for the
Lean kernel proof. The output directory’s `current/` holds `linked.elf`, the `annotated.s` the
checker read (`nocompiler safe check out/current/annotated.s --image out/current/linked.elf` checks
it again) and `report.json`. Follow the
[Rust integration guide](../../examples/rust-typed/README.md) for the pinned
toolchain, function selectors, and proof artifacts. Treat MIR and LLVM facts as
annotation candidates. Check public entry conditions and any external
assumptions before using a generated proof. Source-level Rust soundness,
including aliasing and provenance, requires separate reasoning. Use the
[Rust-100 benchmark](../../benchmarks/memory-safety/rust-crates/README.md) to measure coverage and
timing on the recorded cohort.

## Optional development toolkit

Use the disassembler, decompiler, and binary-inspection commands of
`nocompiler` (`info`, `funcs`, `disasm`, `decompile`, `diff`) when debugging
code generation or inspecting a binary. Use the
[toolkit manual](../../docs/toolkit/README.md) for commands and the
[projects section](../../docs/toolkit/README.md#projects) for shared
investigation records. Pseudocode and recovered control flow are development
aids. Use the checkers and proofs as verification evidence.
