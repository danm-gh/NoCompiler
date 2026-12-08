# Using NoCompiler as a Lean library

NoCompiler is a Lean 4 library for verifying machine code; the `nocompiler` command line is one front end to it. Everything the command line proves can be proved directly in Lean: the command line defines no mathematics of its own, untrusted search (the Rust checkers, solvers, AI) only produces certificates, and the library's checkers, proved sound, decide those certificates inside Lean. The examples use RV64; AArch64 and ARMv7E-M expose the same shape under `NoCompiler.ISA.AArch64` and `NoCompiler.ISA.Armv7EM`.

## The workflow

```mermaid
flowchart LR
  S[search: Rust checker, inference, solver, AI] -->|certificate| L[Lean proof: nocompiler_safe / nocompiler_equiv]
  L -->|residual goals| H[hand or AI proofs, omega, bv_decide]
  H --> A[proof check: audit axioms]
  L --> A
  A --> T[theorem]
```

1. **Certificate.** A search proposes a certificate: a type at each instruction (`Fn`) or a relational certificate (`Cert`). `nocompiler export` writes it as Lean definitions next to the program (§2).
2. **Lean proof.** A Lean file states the theorem (`Meets …`, `PartialEquiv …`) and proves it with `nocompiler_safe` / `nocompiler_equiv` on that certificate (§3). The library's checker decides the certificate in Lean.
3. **Residual goals.** Whatever the checker could not decide is left as ordinary Lean goals `residual_0`, `residual_1`, … (§4), closed by hand, by other tactics or by an agent.
4. **Audit.** `nocompiler proof check FILE --theorem NAME` compiles the file on its own and accepts the theorem only with the allowed axioms: no `sorry`, no user `axiom` (§6).

Certificates and anything written in step 3 are untrusted: a wrong one makes the proof fail, it cannot make a false theorem. Only the theorem that passes step 4 counts, together with its stated hypotheses and the trusted base in [trust.md](../trust.md). A *checker-accepted* verdict from step 1 alone is not a proof.

## 1. Set-up

The Lean project is `lean/` (package `nocompiler`, no dependencies besides Lean). Add it to your lakefile as a path or git dependency, then:

```lean
import NoCompiler
open NoCompiler
```

The definitions (`Code`, `Dom`, `Exec`, `Sig`, ⟦σ⟧, `Meets`, `PartialEquiv`, `TotalRefine`) are explained in [specification/memory-safety.md](../specification/memory-safety.md), [specification/equivalence.md](../specification/equivalence.md) and [specification/replacement.md](../specification/replacement.md).

## 2. The program as Lean data

A proof is about concrete data: the instruction words of a code region (`Code`), the region (`Dom`), the signature (`Sig`) and the certificate (`Fn` or `Cert`). Write them as Lean terms, or export them from a linked ELF whatever the checkers say about the code:

```sh
nocompiler export ORIG.elf[:FUNC|:START:END] [CAND.s[:FN]] -o OUT.lean [--namespace NS]
```

`OUT.lean` imports only library modules (`NS` defaults to the file stem) and contains `NS.codeL` (the region's words) and `NS.dom`; with a candidate also `NS.codeR`, the typed functions `NS.fnL` / `NS.fnR`, the certificate `NS.cert` when the relational checker found one, and `NS.region_obligation`. It binds the data to the file: a first line `-- nocompiler-export: {…}` records the files' SHA-256, and `theorem NS.binding : bindB NS.imgL NS.codeL = true` is checked over the file's bytes, read when `OUT.lean` elaborates. `nocompiler proof check OUT.lean --theorem NS.binding` re-checks hashes and binding.

`safe prove … --export-lean OUT.lean` (a function with its typed certificate) and `proof export ORIG.elf:FUNC CAND.s` (a replacement region with its obligation) write the same kind of definitions together with the theorem.

## 3. Proving with the checkers

Each checker is a Lean function with a soundness theorem. The tactics evaluate the checker on a certificate and apply the soundness theorem:

| Tactic | Closes | From |
| --- | --- | --- |
| `nocompiler_safe fnc` | `Typed.Meets c D e T σ`, `MeetsP` | the typed certificate `fnc : Fn` (`Fn.check_sound`; a function with callees leaves the goals `dom` and `callees`) |
| `nocompiler_check` | `Fn.check f c = true` | the checker alone |
| `nocompiler_equiv X` | `Rel.PartialEquiv cL DL eL cR DR eR …` | the relational certificate `X : Cert` |
| `nocompiler_kernel` | any closed `b = true` | evaluation |

```lean
theorem sum_meets (T : TokEnv) : Meets code [(0x1000#64, 36)] 0x1000#64 T sig := by
  nocompiler_safe fn
```

**Proof mode.** By default the library tactics check by kernel reduction, split as the certificate is split (the structure and the entry edge, then one part per program point), so the theorem uses the standard axioms only. `set_option nocompiler.native true` decides the check with one guarded `native_decide` instead: much faster, and it trusts the Lean compiler ([trust.md](../trust.md)). The command line writes this option into the files it generates unless run with `--kernel-only`. For a relational check too large for one kernel evaluation, `set_option nocompiler.split true` has `nocompiler_kernel` check it part by part (segments, paths, compared registers); every part is still a kernel check.

Without the tactics the same theorem is the plain form:

```lean
theorem fn_checked : fn.check code = true := by decide

theorem sum_safe (T : TokEnv) : Meets code D fn.entry T sig :=
  Fn.check_sound_leaf fn code T fn_checked rfl
```

## 4. Residual goals

A checker does not have to decide everything. What it cannot decide comes back as an ordinary Lean proposition, a **residual goal**, closed by any means: `omega`, `bv_decide`, a lemma, a hand proof, an AI-written proof. Pass the residuals with `assuming`; each becomes a goal `residual_i`:

| Form | Residuals | Each goal `residual_i` |
| --- | --- | --- |
| `nocompiler_safe fnc assuming qs` | `qs : List Query`, entailments over the checker's integer variables | `∀ ι : Var → Int, h₁ ∧ … → goal` |
| `nocompiler_equiv X assuming hs` | `hs : HandRefs`, goals of the relational path checker | `HandGoal e`; close with `goal_unfold; bv_omega` or by hand |

```lean
set_option nocompiler.autoResidual false in
theorem sum_meets (T : TokEnv) : Meets code [(0x1000#64, 36)] 0x1000#64 T sig := by
  nocompiler_safe fn6 assuming residuals
  case residual_0 =>
    intro ι ⟨h1, h2⟩
    have : ι 2 - 1 ≠ 0 := fun h => h2 (by rw [h]; rfl)
    omega
```

With `nocompiler.autoResidual` (default `true`) the tactic first tries `omega` (or `goal_unfold; bv_omega`) and leaves only what they do not close. A finished theorem has no residual left: each was proved.

The command line uses the same mechanism under several names:

| Command-line feature | Residual goal |
| --- | --- |
| `equiv prove … --lemmas FILE` (`(goal …)` items) | a path condition the relational checker could not decide |
| `equiv prove ORIG.elf CAND --function F --region-proof F=Module.theorem` | the equivalence of one replaced region |
| `nocompiler export ORIG.elf:FUNC CAND.s`, `proof export` | the obligation of a replacement region (`NS.region_obligation`) |
| the `assumptions` of a replacement report | hypotheses of the whole-program theorem, discharged by the caller |
| functional correctness | what a function computes beyond its signature ([handwritten-proofs.md](handwritten-proofs.md)) |

Residual goals may be proved partly or wholly by hand. They may never replace the comparison of an original with an optimized program by a specification of one of them.

## 5. Composing

Theorems compose in Lean: calls and linked programs through `Prog.check_sound` and the call rules ([implementation/checker.md](../implementation/checker.md)); total equivalence from two typed functions (`equiv_of_meets`); a whole program from region theorems and its unchanged context ([specification/replacement.md](../specification/replacement.md)); launch to exit from the start-up models ([deployment.md](../deployment.md)). `equiv prove --function` is this composition with the regions proved by the checker.

## 6. Checking a theorem like the command line does

```sh
nocompiler proof check FILE.lean --theorem NAME [--for ORIG.elf:FUNC --candidate CAND.s] [--kernel-only]
```

`proof check` compiles the file as its own module and audits it in a separate Lean process. It reports `proved` only with the allowed axioms: the standard three plus the compiler axioms of `native_decide` / `bv_decide`, or the standard three alone with `--kernel-only`. With `--for`, the theorem must also state exactly what the command line would generate for those bytes ([reference/cli.md](../reference/cli.md#lean-proofs-proof-export-proof-check-proof-inspect)).

## Examples

`examples/lean/LeanExamples/` (build with `cd lean && lake build LeanExamples`): `AutoSafe` (`sum` meets its signature, fully automatic), `Residual` (the same with a residual goal closed by hand), `Functional` (`sum` returns the sum of its words, hand proof on top), `Relational` (two parity functions equal on `a0`, a checker goal closed by hand), `Compose` (total equivalence of two sum functions from typed and relational theorems), `A64Safe` and `ThumbSafe` (the same tactic on AArch64 and Thumb-2, each with a residual goal). A longer walkthrough is [handwritten-proofs.md](handwritten-proofs.md); command-line examples are in [examples/README.md](../../examples/README.md).
