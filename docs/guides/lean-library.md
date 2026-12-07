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
   (`Fn`) or a relational certificate (`Cert`). `nocompiler export` writes it as Lean definitions
   next to the program (§2).
2. **Lean proof.** A Lean file states the theorem (`Meets …`, `PartialEquiv …`) and proves it with `nocompiler_safe` / `nocompiler_equiv`, given that
   certificate, or `… assuming residuals` (§3). The library's checker decides the certificate in
   the kernel.
3. **Remaining goals.** Whatever the checker could not decide is left as ordinary Lean goals,
   `residual_0`, `residual_1`, … (§4). Close them with hand-written Lean or other tactics
   (`omega`, `bv_decide`, lemmas). An agent may write these proofs too.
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
- **From a linked ELF**: `nocompiler export` writes them whatever the checkers say about the code:

  ```sh
  nocompiler export ORIG.elf[:FUNC|:START:END] [CAND.s[:FN]] -o OUT.lean [--namespace NS]
  ```

  `OUT.lean` imports only library modules. `NS` defaults to the file stem. The file contains:
  - always `NS.codeL` (the region's words) and `NS.dom`;
  - with a candidate, `NS.codeR`, the typed functions `NS.fnL` / `NS.fnR`, the certificate
    `NS.cert` when the relational checker produced one, and `NS.region_obligation`;
  - the binding to the ELF bytes: a first line `-- nocompiler-export: {…}` with the files' SHA-256,
    and `theorem NS.binding : bindB NS.imgL NS.codeL = true`. The file's bytes are read when
    `OUT.lean` elaborates and decoded by the kernel.

  `nocompiler proof check OUT.lean --theorem NS.binding` re-checks both the hashes and the
  binding ([replacement §6](../specification/replacement.md#6-cli)).
- **One proof each**: `safe prove … --export-lean OUT.lean` (a function and its typed certificate)
  and `proof export ORIG.elf:FUNC CAND.s` (a replacement region and its obligation) write the
  same kind of definitions together with the theorem ([reference/cli.md](../reference/cli.md)).


## 3. Proving with the checkers

```lean
import NoCompiler   -- includes NoCompiler.Tactic
```

Each checker is a Lean function with a soundness theorem. The tactics run the checker in the
kernel on a certificate and apply the soundness theorem (RV64):

| Tactic | Closes | From |
| --- | --- | --- |
| `nocompiler_safe fnc` | `Typed.Meets c D e T σ`, `MeetsP`, RV64 `MeetsTotal` / `MeetsPartial` | the typed certificate `fnc : Fn` (`Fn.check_sound`; a function with callees leaves the goals `dom` and `callees`) |
| `nocompiler_check` | `Fn.check f c = true` | the checker alone |
| `nocompiler_equiv X` | `Rel.PartialEquiv cL DL eL cR DR eR (fun s => X.Pre s ∧ X.Uni …) X.obs` | the relational certificate `X : Cert` (`checkV`) |
| `nocompiler_kernel` | any closed `b = true` | kernel evaluation |

```lean
theorem sum_meets (T : TokEnv) : Meets code [(0x1000#64, 36)] 0x1000#64 T sig := by
  nocompiler_safe fn
```

The check is split as the certificate generator splits it: one kernel theorem for the structure
and the entry edge, one per program point. Everything runs in kernel mode, so the result uses the
standard axioms only. `set_option nocompiler.native true` decides each part with `native_decide`
instead: faster, and it trusts the Lean compiler.

A relational check (`checkV` / `checkVH`) is one kernel evaluation. When that does not fit in
memory, `set_option nocompiler.split true` has `nocompiler_kernel` check it part by part
(`NoCompiler/Rel/Checker/Split.lean`): the segments, then in a segment each left path, each
right path under its conditions, each compared register at a return, and a register's comparison
at the `ite` it splits on. Evaluating the compiled checker only decides where to split; every part
is still a kernel check, so the axioms stay standard. The memory is freed between parts.

The tactics' meaning is the plain form, which also works without them:

```lean
theorem fn_checked : fn.check code = true := by decide

theorem sum_safe (T : TokEnv) : Meets code D fn.entry T sig :=
  Fn.check_sound_leaf fn code T fn_checked rfl
```


## 4. Residual goals

A checker does not have to decide everything. Whatever it cannot decide comes back as an
ordinary Lean proposition, a **residual goal**. You close it by any means: `omega`, `bv_decide`,
a lemma, a hand proof, an AI-written proof. You pass the residuals to the tactic with
`assuming`, and it leaves each as a goal named `residual_i` (`i` is its position in the list):

| Form | Residuals | Each goal `residual_i` |
| --- | --- | --- |
| `nocompiler_safe fnc assuming qs` | `qs : List Query`, entailments over the checker's integer variables | `∀ ι : Var → Int, h₁ ∧ … → goal` (`Fn.check_sound_leaf_assuming`) |
| `nocompiler_equiv X assuming hs` | `hs : HandRefs`, the path checker's hand goals | `HandGoal e`; close with `goal_unfold; bv_omega` or by hand (`checkVH_soundU`) |

```lean
set_option nocompiler.autoResidual false in
theorem sum_meets (T : TokEnv) : Meets code [(0x1000#64, 36)] 0x1000#64 T sig := by
  nocompiler_safe fn6 assuming residuals
  case residual_0 =>
    intro ι ⟨h1, h2⟩
    have : ι 2 - 1 ≠ 0 := fun h => h2 (by rw [h]; rfl)
    omega
```

With `nocompiler.autoResidual` (default `true`) the tactic first tries `omega`, or
`goal_unfold; bv_omega` for hand goals, and leaves only what they do not close. Set it to
`false` to get every residual as a goal. Until a residual is proved it is a hypothesis of the
theorem, so the finished theorem assumes nothing.

The command line uses the same mechanism under several names:

| Command-line feature | Residual goal | Library form |
| --- | --- | --- |
| `equiv prove … --lemmas FILE` (`(goal …)` items) | a path condition the relational checker could not decide | `nocompiler_equiv X assuming hs` ([details](../implementation/relational-checker.md#goals-proved-by-hand-goal--in---lemmas)) |
| `equiv prove ORIG.elf CAND --function F --region-proof F=Module.theorem` | the equivalence of one replaced region | the region theorem the composition consumes ([replacement §3](../specification/replacement.md#3-the-region-theorem)) |
| `nocompiler export ORIG.elf:FUNC CAND.s`, `proof export` | the obligation of a replacement region | `NS.region_obligation`, `L4Gen.<NAME>.Obligation` |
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

`examples/lean/LeanExamples/` (Lean library `LeanExamples`; `cd lean && lake build LeanExamples`):

| File | Proves |
| --- | --- |
| `AutoSafe.lean` | `sum` meets its signature (`nocompiler_safe`, fully automatic) |
| `Residual.lean` | the same, with a residual goal `residual_0` closed by hand |
| `Functional.lean` | `sum` is safe and returns the sum of its words (hand proof on top) |
| `Relational.lean` | `parity_l` ≡ `parity_r` on `a0`, a checker goal closed by hand (`nocompiler_equiv … assuming`) |
| `Compose.lean` | total equivalence of `sum` and `sum_endptr` from typed and relational theorems |

Also [`lean/Examples/SumCorrect.lean`](../../lean/Examples/SumCorrect.lean)
([handwritten-proofs.md](handwritten-proofs.md)) and the command-line examples in
[`examples/README.md`](../../examples/README.md).
