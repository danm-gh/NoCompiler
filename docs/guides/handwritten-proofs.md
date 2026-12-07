# Hand-written proofs

The checkers decide memory safety and equivalence. What they do not decide — what a function
*computes*, or a goal a checker cannot settle — you can prove by hand in Lean, on top of what the
checker already gave you. This guide walks through one complete example,
[`lean/Examples/SumCorrect.lean`](../../lean/Examples/SumCorrect.lean):

- `sum_safe`: the typed checker accepts `sum`, so it meets its signature — memory safe, terminating,
  callee-saved registers preserved. No hand work.
- `sum_correct`: the value `sum` returns is the sum of its `n` words modulo 2^64. Proved by hand,
  reusing `sum_safe`.

The theorem is about the machine code itself. A hand proof adds a property of the original program;
it never replaces the program by a specification.

## 1. The function and what the checker proves

`sum` is clang's RV64 output for summing `n` 64-bit words at `ρ`: nine instructions at `0x1000`
with a loop from `0x1008` to `0x1018`. The file states it as Lean data:

- `code : Code` — the nine instruction words at base `0x1000`;
- `sig : Sig` — the signature: `a0 = ρ`, `a1 = n`, a read-only borrow `ρ ↦ bytes[8n]`, `8 ∣ ρ`,
  and some integer returned in `a0`. It says nothing about *which* integer;
- `fn : Fn` — the checker's input: the signature, the loop (head, last instruction, measure `m`),
  and a type at each instruction;
- `D : Dom` — the code region, `[(0x1000, 36)]`.

The checker runs inside Lean and its soundness theorem turns the run into the semantic statement:

```lean
theorem fn_checked : fn.check code = true := by decide

theorem sum_safe (T : TokEnv) : Meets code D fn.entry T sig :=
  Fn.check_sound_leaf fn code T fn_checked rfl
```

`Meets code D entry T sig` unfolds to `VerifiedImg code D entry (sig.spec T)`:

```lean
def VerifiedImg (c : Code) (D : Dom) (entry : Word) (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Exec c (sp.perm a s) D (sp.Done a s) s
```

From every entry state `s` (pc at `entry`, return address outside `D`, aligned `sp`, …) that meets
the precondition, every run stays within the permissions `sp.perm a s`, leaves `D`, and is `Done`:
it returned with the postcondition and the frame. `Exec` is `Reach … (Final ∧ Q)`, the inductive
"every run reaches a final state satisfying `Q`" (`NoCompiler/ISA/RV64/Step.lean`). This is where
termination comes from.

In a real project you do not write `fn` by hand: `nocompiler safe prove FILE.s --image LINKED.elf
--export-lean OUT.lean` exports it (with the code words from the linked image) and proves the
`Meets` theorem for you. The example writes it out so the file is self-contained.

## 2. The property to prove

The value, defined in plain Lean over the entry memory:

```lean
def sumTo (mem : Word → Byte) (p : Word) : Nat → Word
  | 0 => 0
  | k + 1 => read64 mem (p + BitVec.ofNat 64 (8 * k)) + sumTo mem p k
```

and the goal: from the same entries as `sum_safe`, every run ends `Done` *and* with
`a0 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat`:

```lean
theorem sum_correct (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (sig.spec T).Done a s0 s ∧
        s.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) s0
```

The hypotheses are exactly those of `VerifiedImg`; the conclusion strengthens its `Exec` goal.

## 3. Reuse the checker's result, add an invariant

You do not prove termination or safety again. Take the `Exec` from `sum_safe` and carry an
invariant along every step with `Reach.inv`:

```lean
theorem Reach.inv (hI : ∀ u u', I u → Step c P u u' → I u')
    (h : Reach c P D Q s) (hs : I s) : Reach c P D (fun u => Q u ∧ I u) s
```

`I` only has to be preserved by single steps — no measure, no loop rule: the checker's proof
already established that every run ends. The proof of `sum_correct` is three lines:

```lean
  have h := sum_safe T a s0 he hpre
  have hI0 : Inv s0 s0 := ⟨rfl, he.live, rfl, Or.inl ⟨he.pc, rfl, rfl⟩⟩
  have h2 := Reach.inv (I := Inv s0) (fun _ _ hu hs => inv_step s0 he.ret he.retAligned hu hs) h hI0
  exact Reach.mono (fun u ⟨⟨hf, hd⟩, hu⟩ => ⟨hf, hd, value_of_final hf hu⟩) h2
```

The work is in the three lemmas it uses.

**`Inv s0 u`** — what holds at each pc of a run from `s0`: memory unchanged, no exit, `ra`
unchanged, and per instruction the registers in terms of the iteration count `k`
(`At s0 k u`: `a0 = ρ + 8k`, `a1 = n − k`, `a2 = sumTo … k`). The last disjunct is the state after
`ret`: `pc = ra` and `a0` holds the sum.

**`inv_step`** — every machine step from an `Inv` state lands in one. The proof is a case split on
the disjunct; each case rewrites the decoded instruction (`i0` … `i8`, each `by decide`),
evaluates `exec`, and closes the arithmetic (`simp`, `omega`, `bv_omega`). Two facts from `Entry`
rule out the remaining steps: the return address is outside `D` (`instr_none`: no instruction
there, so no step), and it is aligned (so `ret` lands exactly on it).

**`value_of_final`** — at a `Final` state (pc outside `D`, or exited) the invariant leaves only the
returned disjunct, so `a0` is the sum.

`sum_correct_nat` restates the result over `Nat` (`Σ_{i<n} mem[ρ + 8i] mod 2^64`) through
`sumTo_toNat`.

## 4. Check it

Build the example (it is the `GuideExamples` library, a default target of `lean/`):

    cd lean && lake build Examples.SumCorrect

Check a theorem the way the CLI checks any hand proof — compiled as its own module, audited in a
separate Lean process, `proved` only with the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

    nocompiler proof check lean/Examples/SumCorrect.lean --theorem Examples.SumCorrect.sum_correct

The report lists the axioms the theorem uses; `sorry`, a user `axiom` or `native_decide` give
`not-established` with `reason: audit-failed` ([CLI](../reference/cli.md#lean-proofs-proof-export-proof-check-proof-inspect)).

## Writing your own

1. Get the `Meets` theorem from the tool (`safe prove … --export-lean`), not by hand.
2. State the property as `Exec … (fun s => Done ∧ P s) s0` under the same hypotheses as
   `VerifiedImg`.
3. Write an invariant over the pcs of the code region, with an explicit disjunct for the state after
   the return; prove it step-preserved; read `P` off the final disjunct.
4. Keep the program as it is. A functional specification next to the code is fine; replacing the
   original by a specification in an original-vs-optimized comparison is not.

Every such hand proof is a *residual goal* of a checker; [lean-library.md](lean-library.md#4-residual-goals)
maps the command-line features to the library form. Other places a hand proof plugs in:
- a region of a replacement: `equiv prove ORIG.elf CAND --function FUNC --region-proof FUNC=Module.theorem`, or
  `proof export ORIG.elf:FUNC CAND.s` then `proof check FILE --theorem T --for ORIG.elf:FUNC
  --candidate CAND.s` ([specification/replacement.md](../specification/replacement.md#3-the-region-theorem));
  for one RV64 function whose candidate leaves caller-saved registers different (the obligation
  observes the ABI outputs and callee-saved registers, `RegionEqV … obsV`), `proof export … --name
  NAME`, then `nocompiler equiv l4 ORIG.elf:FUNC CAND.s --name NAME --overwrite --region-proof
  MODULE:THEOREM` with `MODULE` importing `L4Gen.NAME.Region`;
- goals the relational checker cannot decide
  ([implementation/relational-checker.md](../implementation/relational-checker.md#goals-proved-by-hand-goal--in---lemmas)).
