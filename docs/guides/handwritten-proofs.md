# Hand-written proofs

The checkers decide memory safety and equivalence. What they do not decide — what a function *computes*, or a goal a checker cannot settle — you can prove by hand in Lean, on top of what the checker already gave you. The example is [`lean/Examples/SumCorrect.lean`](../../lean/Examples/SumCorrect.lean):

- `sum_safe`: the typed checker accepts `sum`, so it meets its signature — memory safe, terminating, callee-saved registers preserved. No hand work.
- `sum_correct`: the value `sum` returns is the sum of its `n` words modulo 2^64. Proved by hand, reusing `sum_safe`.

The theorem is about the machine code itself. A hand proof adds a property of the original program; it never replaces the program by a specification.

## 1. The function and what the checker proves

`sum` is clang's RV64 output for summing `n` 64-bit words at `ρ`: nine instructions at `0x1000` with one loop. As Lean data:

- `code : Code` — the nine instruction words at base `0x1000`;
- `sig : Sig` — `a0 = ρ`, `a1 = n`, a read-only borrow `ρ ↦ bytes[8n]`, `8 ∣ ρ`, and some integer returned in `a0`. It says nothing about *which* integer;
- `fn : Fn` — the checker's input: the signature, the loop (head, last instruction, measure) and a type at each instruction;
- `D : Dom` — the code region `[(0x1000, 36)]`.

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

From every entry state `s` that meets the precondition, every run stays within the permission `sp.perm a s`, leaves `D`, and is `Done`: it returned with the postcondition and the frame. `Exec` is the inductive "every run reaches a final state satisfying `Q`", which is where termination comes from ([specification/memory-safety.md](../specification/memory-safety.md)).

In a real project you do not write `fn` by hand: `nocompiler safe prove FILE.s --image LINKED.elf --export-lean OUT.lean` exports it with the code words from the linked image and proves the `Meets` theorem.

## 2. The property to prove

The value, in plain Lean over the entry memory:

```lean
def sumTo (mem : Word → Byte) (p : Word) : Nat → Word
  | 0 => 0
  | k + 1 => read64 mem (p + BitVec.ofNat 64 (8 * k)) + sumTo mem p k
```

The goal: from the same entries as `sum_safe`, every run ends `Done` *and* with `a0 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat`:

```lean
theorem sum_correct (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (sig.spec T).Done a s0 s ∧
        s.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) s0
```

The hypotheses are those of `VerifiedImg`; the conclusion strengthens its `Exec` goal.

## 3. Reuse the checker's result, add an invariant

Termination and safety are not proved again. Take the `Exec` from `sum_safe` and carry an invariant along every step with `Reach.inv`:

```lean
theorem Reach.inv (hI : ∀ u u', I u → Step c P u u' → I u')
    (h : Reach c P D Q s) (hs : I s) : Reach c P D (fun u => Q u ∧ I u) s
```

`I` only has to be preserved by single steps — no measure, no loop rule: the checker's proof already established that every run ends.

```lean
  have h := sum_safe T a s0 he hpre
  have hI0 : Inv s0 s0 := ⟨rfl, he.live, rfl, Or.inl ⟨he.pc, rfl, rfl⟩⟩
  have h2 := Reach.inv (I := Inv s0) (fun _ _ hu hs => inv_step s0 he.ret he.retAligned hu hs) h hI0
  exact Reach.mono (fun u ⟨⟨hf, hd⟩, hu⟩ => ⟨hf, hd, value_of_final hf hu⟩) h2
```

The work is in three lemmas:

- **`Inv s0 u`** — what holds at each pc of a run from `s0`: memory unchanged, no exit, `ra` unchanged, and per instruction the registers in terms of the iteration count `k` (`a0 = ρ + 8k`, `a1 = n − k`, `a2 = sumTo … k`). The last disjunct is the state after `ret`: `pc = ra` and `a0` holds the sum.
- **`inv_step`** — every step from an `Inv` state lands in one. A case split on the disjunct; each case rewrites the decoded instruction (`by decide`), evaluates it and closes the arithmetic (`simp`, `omega`, `bv_omega`). Two facts from `Entry` rule out the other steps: the return address is outside `D` (no instruction there, so no step) and it is aligned (so `ret` lands exactly on it).
- **`value_of_final`** — at a final state the invariant leaves only the returned disjunct, so `a0` is the sum.

`sum_correct_nat` restates the result over `Nat` (`Σ_{i<n} mem[ρ + 8i] mod 2^64`).

## 4. Check it

```sh
cd lean && lake build Examples.SumCorrect
nocompiler proof check lean/Examples/SumCorrect.lean --theorem Examples.SumCorrect.sum_correct
```

`proof check` compiles the theorem as its own module and audits it in a separate Lean process. The report lists the axioms the theorem uses; `sorry` or a user `axiom` gives `not-established` with `reason: audit-failed`, and so does any compiler axiom under `--kernel-only` ([trust.md](../trust.md)).

## Writing your own

1. Get the `Meets` theorem from the tool (`safe prove … --export-lean`), not by hand.
2. State the property as `Exec … (fun s => Done ∧ P s) s0` under the hypotheses of `VerifiedImg`.
3. Write an invariant over the pcs of the code region, with an explicit disjunct for the state after the return; prove it step-preserved; read `P` off the final disjunct.
4. Keep the program as it is. A functional specification next to the code is fine; replacing the original by a specification in an original-vs-optimized comparison is not.

Every such proof closes a *residual goal* ([lean-library.md](lean-library.md#4-residual-goals)). Other places a hand proof plugs in:

- a replaced region: `equiv prove ORIG.elf CAND --function FUNC --region-proof FUNC=Module.theorem`, or `proof export ORIG.elf:FUNC CAND.s` then `proof check FILE --theorem T --for ORIG.elf:FUNC --candidate CAND.s` ([specification/replacement.md](../specification/replacement.md));
- a goal the relational checker cannot decide: a `(goal …)` item in `equiv prove --lemmas FILE` ([reference/cli.md](../reference/cli.md#equivalence-equiv-prove-options)).
