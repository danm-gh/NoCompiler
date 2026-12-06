# Architecture

NoCompiler checks machine code, not source. Its inputs are typed assembly (ordinary assembly
with `#:` annotations) and linked ELF files; its results are either *checker-accepted* (a fast
Rust checker said yes) or *proved* (a Lean theorem about the bytes of the linked image, checked
by the Lean kernel).

```
 source ──compile──▶ typed assembly ──safe check──▶ checker-accepted
 (C, C++, Rust)        (#: lines)    ──safe prove──▶ Lean: VerifiedImg / Meets
                                     ──equiv check/prove──▶ Lean: PartialEquiv (+ total)
 linked ELF + candidate ──replace prove──▶ Lean: whole-program TotalRefine under stated assumptions
```

## Layers

1. **Machine model** (Lean). Per ISA: decoding and instruction semantics (RV64IM+Zba+Zbb,
   AArch64 from the vendored DeepMind model, ARMv7E-M experimental), a permission-checked
   step relation, and a Linux system-call model. [specification/execution.md](specification/execution.md).
2. **Specifications** (Lean). What a signature means (⟦σ⟧, `VerifiedImg`, `Meets`), function
   equivalence (`PartialEquiv`), whole-program refinement (`TotalRefine`).
   [specification/](specification/).
3. **Checkers.** The Rust checkers (`crates/nocompiler-typed`, `crates/nocompiler-rel`) are fast
   and untrusted for proved results. The Lean checkers (`Typed.Fn.check`, `Rel.check`, …) are
   proved sound (`check_sound`), so their acceptance, evaluated in Lean, is a theorem.
   The Rust side exports certificates and point tables for the Lean side.
   [implementation/](implementation/).
4. **Composition and deployment** (Lean). Calls, linked programs, region replacement, and the
   ELF loading / process-start models that turn a function theorem into a whole-program one.
   [specification/replacement.md](specification/replacement.md), [guides/deployment.md](deployment/README.md).
5. **CLI** (`crates/nocompiler-cli`): `safe`, `equiv`, `replace`, `typed`, `proof`, `compile`,
   `analyze`. [guides/cli.md](reference/cli.md).

The binary analysis toolkit (`analyze`, [toolkit/](toolkit/README.md)) shares the CLI but
nothing it computes is an input to a proof.

## Documents

| | |
| --- | --- |
| Specification | [execution](specification/execution.md), [memory safety](specification/memory-safety.md), [typed assembly](reference/syntax.md), [equivalence](specification/equivalence.md), [replacement](specification/replacement.md), [support matrix](reference/support-matrix.md) |
| Guides | [CLI](reference/cli.md), [typed assembly](guides/typed-assembly.md), [hand-written proofs](guides/handwritten-proofs.md), [deployment](deployment/README.md), [compiling source](guides/compile.md) |
| Implementation | [type checkers](implementation/checker.md), [relational checker](implementation/relational-checker.md), [ISA adapters](implementation/isa-adapters.md), [layered soundness](implementation/layered-soundness.md) |
| Trust | [trust.md](trust.md): what a result depends on; [isa/environment.md](specification/environment.md): the system-call model |
| ISAs | [ARMv7E-M / Thumb-2](implementation/isa/armv7em.md), [AArch64 extensions](implementation/isa/aarch64.md) |
| Design notes | [rel/](rel/): replacement notes, multi-region, type-guided equivalence, RV64 mixed-width |
