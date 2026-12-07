# Architecture

NoCompiler is a Lean 4 library for verifying machine code, with a command-line front end. It
checks machine code, not source. Its inputs are typed assembly (ordinary assembly
with `#:` annotations) and linked ELF files; its results are either *checker-accepted* (a fast
Rust checker said yes) or *proved* (a Lean theorem about the bytes of the linked image, checked
by the Lean kernel).

```
                ┌───────────────── Lean library (lean/NoCompiler) ─────────────────┐
                │ machine models (RV64, AArch64, Armv7E-M)                         │
 Lean proofs ──▶│ specifications: Meets / VerifiedImg, PartialEquiv, TotalRefine   │──▶ theorems
 (import        │ checkers proved sound: Fn.check, Rel.check, … (+ residual goals) │    (kernel-checked)
  NoCompiler)   │ composition: calls, linked programs, replacement, deployment     │
                └───────────────▲───────────────────────────────────▲──────────────┘
                                │ definitions + certificates        │ residual goals
 nocompiler CLI ────────────────┘ (export, safe/equiv prove)        └── omega, bv_decide, lemmas,
 (Rust: search, inference,                                              hand or AI proofs
  checker-accepted verdicts)
```

The library is the product: everything `nocompiler` proves is a Lean theorem that can be stated
and proved directly against it ([guides/lean-library.md](guides/lean-library.md)). The command
line searches (Rust checkers, certificate inference, solvers), writes the program and its
certificates as Lean definitions, and asks the library's checkers to decide them. Its fast
checks alone give *checker-accepted* verdicts, which are not proofs.

The main workflow, for people and AI agents alike: a Rust checker or inference writes a
certificate → a Lean proof uses it with `nocompiler_safe` / `nocompiler_equiv` → the goals left
over are closed by hand-written Lean or other tactics → `proof check` audits the axioms.
Certificates are untrusted; only the Lean theorem counts
([guides/lean-library.md](guides/lean-library.md#the-workflow)).

```
 source ──compile──▶ typed assembly ──safe check──▶ checker-accepted
 (C, C++, Rust)        (#: lines)    ──safe prove──▶ Lean: VerifiedImg / Meets
                                     ──equiv check/prove──▶ Lean: PartialEquiv (+ total)
 linked ELF + candidate ──equiv prove --function F──▶ Lean: program / deployment refinement (TotalRefine) under stated assumptions
```

## Layers

1. **Machine model** (Lean). Per ISA: decoding and instruction semantics (RV64IM+Zba+Zbb,
   AArch64 from the vendored DeepMind model, ARMv7E-M experimental), a permission-checked
   step relation, and a Linux system-call model. [specification/execution.md](specification/execution.md).
2. **Specifications** (Lean). What a signature means (⟦σ⟧, `VerifiedImg`, `Meets`), function
   equivalence (`PartialEquiv`), whole-program refinement (`TotalRefine`).
   [specification/](specification/README.md).
3. **Checkers.** The Rust checkers (`crates/nocompiler-typed`, `crates/nocompiler-rel`) are fast
   and untrusted for proved results. The Lean checkers (`Typed.Fn.check`, `Rel.check`, …) are
   proved sound (`check_sound`), so their acceptance, evaluated in Lean, is a theorem.
   The Rust side exports certificates and point tables for the Lean side.
   [implementation/](implementation/README.md).
4. **Composition and deployment** (Lean). Calls, linked programs, region replacement, and the
   ELF loading / process-start models that turn a function theorem into a whole-program one.
   [specification/replacement.md](specification/replacement.md), [deployment/README.md](deployment/README.md).
5. **CLI** (`crates/nocompiler-cli`): `safe`, `equiv` (function, program and deployment scope), `typed`, `proof`, `compile`,
   `analyze`. [reference/cli.md](reference/cli.md).

The binary analysis toolkit (`analyze`, [toolkit/](toolkit/README.md)) shares the CLI but
nothing it computes is an input to a proof.

## Documents

The [documentation index](README.md) lists every page by folder:
[specification/](specification/README.md) (what is proved),
[guides/](guides/README.md) (how to use it),
[reference/](reference/README.md) (syntax, commands, support matrix),
[implementation/](implementation/README.md) (how the checkers work, per-ISA models in
[implementation/isa/](implementation/isa/README.md)),
[deployment/](deployment/README.md) (ELF and start-up models) and
[results/](results/README.md).
