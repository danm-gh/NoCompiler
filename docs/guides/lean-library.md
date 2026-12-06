# Using NoCompiler as a Lean library

NoCompiler is a Lean 4 library for verifying machine code. The `nocompiler` command line is one
front end to it. Everything the command line proves can be proved directly in Lean:

- the command line defines no mathematics of its own;
- untrusted search (the Rust checkers, solvers, AI) only produces certificates;
- the library's checkers, proved sound, decide those certificates inside Lean.

This page shows the library route. It starts with RV64; AArch64 and Armv7E-M expose the same
shape under `NoCompiler.ISA.AArch64` and `NoCompiler.ISA.Armv7EM`.

## The workflow

This is the main workflow, for AI agents as well as people. Each step's output feeds the next,
and only the last one decides:

1. **Certificate.** The Rust checker or inference (`nocompiler safe check`, `equiv infer`,
   `equiv prove`, a solver, an AI agent) proposes a certificate: the types at each instruction
   (`Fn`) or a relational certificate (`Cert`). It is written out as Lean definitions next to the
   program (`nocompiler export`, §2).
2. **Lean proof.** A Lean file states the theorem (`Meets …`, `PartialEquiv …`,
   `TotalRefine …`) and proves it with `nocompiler_safe` / `nocompiler_equiv`, given that
   certificate (§3). The library's checker decides the certificate in the kernel.
3. **Remaining goals.** Whatever the checker could not decide is left as ordinary Lean goals
   (§4). Close them with hand-written Lean or other tactics (`omega`, `bv_decide`, lemmas). An
   agent may write these proofs too.
4. **Audit.** `nocompiler proof check FILE --theorem NAME` compiles the file on its own and
   accepts the theorem only with the standard axioms: no `sorry`, no new `axiom`, no
   `native_decide` unless asked for (§6).

Certificates are untrusted. A wrong certificate makes step 2 fail; it cannot make a false
theorem. The same holds for anything an agent writes in step 3. Only the Lean theorem that passes
step 4 counts, together with its stated assumptions and the trusted base in
[trust.md](../trust.md). A *checker-accepted* verdict from step 1 alone is not a proof.

## 1. Set-up

The Lean project is `lean/` (`lakefile.toml`, package `nocompiler`, no dependencies besides Lean
itself). Add it to your project's lakefile as a path or git dependency, then:

```lean
import NoCompiler
open NoCompiler
```

What the definitions mean is in [specification/](../specification/README.md): `Code`, `Dom`, the
step relation and `Exec` ([execution](../specification/execution.md)); `Sig`, ⟦σ⟧, `VerifiedImg`
and `Meets` ([memory safety](../specification/memory-safety.md)); `PartialEquiv`
([equivalence](../specification/equivalence.md)); `TotalRefine`
([replacement](../specification/replacement.md)). What a theorem rests on is in
[trust.md](../trust.md).

## 2. The program as Lean data

A proof is about concrete data: the instruction words of a code region (`Code`), the region
(`Dom`), the signature (`Sig`) and, for the checker, the annotated function (`Fn`, a type at each
instruction) or a relational certificate (`Cert`).

- **By hand or from a test**: write them as Lean terms, as
  [`lean/Examples/SumCorrect.lean`](../../lean/Examples/SumCorrect.lean) does.
- **From a linked ELF**: `nocompiler export ELF[:FUNC] [CAND] -o Generated.lean` writes these
  definitions whatever the checkers say about the code. The file records the ELF's SHA-256 and
  the binding of the definitions to its bytes (the decoder check). `nocompiler proof check`
  re-checks that binding.
- **Today's generators**: `safe prove … --export-lean OUT.lean` (a function and its typed
  certificate) and `proof export ORIG.elf:FUNC CAND.s` (a replacement region and its obligation)
  write the same kind of file for one proof each ([reference/cli.md](../reference/cli.md)).

## 3. Proving with the checkers

Each checker is a Lean function with a soundness theorem. Running it in the kernel turns
acceptance into the semantic statement:

```lean
theorem fn_checked : fn.check code = true := by decide

theorem sum_safe (T : TokEnv) : Meets code D fn.entry T sig :=
  Fn.check_sound_leaf fn code T fn_checked rfl
```

The tactics package this pattern:

- `nocompiler_safe` closes `Meets …` (also written `MeetsTotal` / `MeetsPartial`) from the
  function's `Fn`: `Fn.check_sound` plus kernel evaluation of the checker;
- `nocompiler_equiv` closes `PartialEquiv` / `TotalRefine` goals from a relational certificate,
  passed as an argument or registered with an attribute (`equiv_of_meets` adds the typed facts).

Both run in kernel mode, so the result uses the standard axioms only. `native_decide` (faster,
and it trusts the Lean compiler) is opt-in. The tactics live in `NoCompiler.Tactic`. They are
added for RV64 first; until they are available, use the `decide` + `check_sound` form above.

## 4. Residual goals

A checker does not have to decide everything. Whatever it cannot decide comes back as an
ordinary Lean proposition, a **residual goal**. You close it by any means: `omega`, `bv_decide`,
a lemma, a hand proof, an AI-written proof. The soundness theorem then takes those proofs as
hypotheses:

```
(∀ g ∈ obligations, g) → Meets …        -- typed checker
HandOk hs → PartialEquiv …              -- relational checker (checkVH_soundU)
```

The tactics leave residual goals open as goals of your proof. The command line uses the same
mechanism under several names:

| Command-line feature | Residual goal | Library form |
| --- | --- | --- |
| `equiv prove … --lemmas FILE` (`(goal …)` items) | a path condition the relational checker could not decide | `HandGoal`, closed in `HandOk hs`; `checkVH_soundU` / `checkH_soundU` ([details](../implementation/relational-checker.md#goals-proved-by-hand-goal--in---lemmas)) |
| `equiv prove ORIG.elf CAND --function F --region-proof F=Module.theorem` | the equivalence of one replaced region | the region theorem the composition consumes ([replacement §3](../specification/replacement.md#3-the-region-theorem)) |
| `proof export ORIG.elf:FUNC CAND.s`, then `proof check --for` | the obligation of a replacement region the checkers did not settle | `L4Gen.<NAME>.Obligation` |
| replacement `assumptions` (`input-contract`, `environment`) | hypotheses of the whole-program theorem | binders of the generated theorem, discharged by the caller |
| functional correctness | what a function computes, beyond its signature | a theorem built on `Meets` ([handwritten-proofs.md](handwritten-proofs.md)) |

Residual goals may be proved partly or wholly by hand. They may never replace the comparison of
an original with an optimized program by a specification of one of them.

## 5. Composing

Theorems compose in Lean. Examples:

- calls and linked programs: `Prog.check_sound` and the call rules of
  [implementation/checker.md](../implementation/checker.md);
- equivalence from two typed functions: `equiv_of_meets`;
- a whole program from region theorems and its unchanged context: `NoCompiler.Rel.Replacement`
  ([specification/replacement.md](../specification/replacement.md));
- launch to exit from the start-up models: [deployment/](../deployment/README.md).

The command line's `equiv prove --function` is this composition with the regions proved by the
checker.

## 6. Checking a theorem like the command line does

```sh
nocompiler proof check FILE.lean --theorem NAME [--for ORIG.elf:FUNC --candidate CAND.s]
```

`proof check` compiles the file as its own module and audits it in a separate Lean process. It
reports `proved` only with the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
With `--for`, the theorem must also state exactly what the command line would generate for those
bytes ([reference/cli.md](../reference/cli.md#lean-proofs-proof-export-proof-check-proof-inspect)).

## Examples

- [`lean/Examples/SumCorrect.lean`](../../lean/Examples/SumCorrect.lean): safety from the checker,
  functional correctness by hand on top ([handwritten-proofs.md](handwritten-proofs.md)).
- [`examples/rel/goals/`](../../examples/rel/goals/): a residual goal of the relational checker,
  proved in Lean (`parity.lean`).
- [`examples/README.md`](../../examples/README.md) lists the command-line examples and the Lean
  ones.
