# NoCompiler documentation

NoCompiler proves properties of machine code — not source — in Lean 4, against a formal model of each instruction set: RV64 (RV64IM + Zba + Zbb), AArch64, and Thumb-2 (Armv7E-M, Cortex-M4/M7; experimental). It is a Lean library with a command-line front end: everything the `nocompiler` command proves is a Lean theorem you can also state and prove against the library directly.

It proves three kinds of statement:

- **Memory safety**: a function stays within the memory its signature grants, never faults, and (for total results) terminates — `VerifiedImg` of the signature's meaning ⟦σ⟧. [specification/memory-safety.md](specification/memory-safety.md)
- **Functional equivalence**: an original and a rewritten function compute the same result — `PartialEquiv`, total where both sides are typed. [specification/equivalence.md](specification/equivalence.md)
- **Whole-program refinement**: a linked program with some functions replaced behaves like the original — `TotalRefine`, under hypotheses the report lists. [specification/replacement.md](specification/replacement.md)

A result is either *checker-accepted* (a fast Rust checker said yes; not a proof) or *proved* (a Lean theorem about the bytes of the image). [trust.md](trust.md) says what each depends on.

## How the parts fit

```mermaid
flowchart LR
  src["C / C++ / Rust"] -->|"nocompiler compile"| ta["typed assembly (#: annotations)"]
  elf["linked ELF"] --> rust
  ta --> rust["Rust checkers + inference (untrusted, fast)"]
  rust -->|"verdict only"| acc["checker-accepted"]
  rust -->|"program + certificates as Lean definitions"| lean["Lean checkers proved sound"]
  lean -->|"check = true (native_decide or kernel)"| thm["Lean theorem"]
  lean -->|"residual goals"| hand["omega, bv_decide, hand-written lemmas"]
  hand --> thm
  thm --> compose["composition: calls, linked programs, replacement, deployment"]
  compose --> whole["whole-program theorem under listed hypotheses"]
```

The layers, bottom up:

1. **Machine models** (Lean): decoding and semantics per ISA, a permission-checked step relation, and a system-call model. [implementation/isa.md](implementation/isa.md)
2. **Specifications** (Lean): what a signature means (⟦σ⟧, `Meets`), function equivalence, program refinement. [specification/](specification/memory-safety.md)
3. **Checkers**: the Rust checkers search and infer; the Lean checkers (`Typed.Fn.check`, `Rel.check`, …) are proved sound, so their acceptance evaluated in Lean is a theorem. One soundness proof is shared by all ISAs. [implementation/checker.md](implementation/checker.md), [implementation/relational-checker.md](implementation/relational-checker.md), [implementation/soundness.md](implementation/soundness.md)
4. **Composition and deployment** (Lean): calls, linked programs, region replacement, and the ELF loading and process start-up models that turn a function theorem into a whole-program one. [specification/replacement.md](specification/replacement.md), [deployment.md](deployment.md)
5. **CLI**: `safe`, `equiv`, `typed`, `proof`, `compile`, `analyze`. [reference/cli.md](reference/cli.md)

The intended workflow, for people and AI agents alike: a Rust checker or inference writes a certificate → a Lean proof uses it (`nocompiler_safe`, `nocompiler_equiv`) → goals left over are closed by other tactics or by hand → `proof check` audits the axioms. Certificates are untrusted; only the Lean theorem counts.

## Pages

| Page | What |
| --- | --- |
| [trust.md](trust.md) | proof modes, trusted base, untrusted tools, hypothesis kinds |
| [specification/memory-safety.md](specification/memory-safety.md) | step relations, `Reach`/`Exec`, `Spec`, `VerifiedImg`, ⟦σ⟧, adequacy, system calls |
| [specification/equivalence.md](specification/equivalence.md) | equivalence of two functions, per ISA |
| [specification/replacement.md](specification/replacement.md) | whole-program replacement and refinement |
| [deployment.md](deployment.md) | from an ELF file to a running process (Linux, Cortex-M) |
| [guides/typed-assembly.md](guides/typed-assembly.md) | writing and checking typed assembly |
| [guides/compile.md](guides/compile.md) | `nocompiler compile` for C, C++ and Rust |
| [guides/lean-library.md](guides/lean-library.md) | using NoCompiler as a Lean library |
| [guides/handwritten-proofs.md](guides/handwritten-proofs.md) | proving more by hand |
| [reference/syntax.md](reference/syntax.md) | the annotation language |
| [reference/cli.md](reference/cli.md) | commands, exit codes, reports |
| [reference/support-matrix.md](reference/support-matrix.md) | ISA × feature |
| [implementation/checker.md](implementation/checker.md) | the type checkers |
| [implementation/relational-checker.md](implementation/relational-checker.md) | the equivalence checker |
| [implementation/soundness.md](implementation/soundness.md) | one soundness proof for all ISAs |
| [implementation/isa.md](implementation/isa.md) | the ISA models |
| [results.md](results.md) | evaluations |
| [toolkit/](toolkit/README.md) | the binary analysis toolkit (not part of any proof) |
| [audit/statements.md](audit/statements.md) | the statement audit of public theorems |
