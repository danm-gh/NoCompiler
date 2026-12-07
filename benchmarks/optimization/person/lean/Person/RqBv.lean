import Person.RqTk

/-!
# person requant: the path checker's goals by `bv_decide`, the product abstracted

The goals of the requant pair (`examples/rel/goals/requant_fast.lem`) multiply two
sign-extended 32-bit words (`m * (x <<< s)`). `bv_decide` on the 64 × 64 multiplier exceeds
8 GB, so `rq_bv` replaces each such product by a fresh word `P` that keeps only what the goals
need, proved once here (`prod_facts`, from `RqK.prod`):
`-2^62 + 2^31 ≤ P ≤ 2^62` and, unless both factors are `-2^31` (the saturating case),
`P ≤ 2^62 - 2^31`. The rest (shifts by the symbolic amount `s`, rounding, saturation) is
`bv_decide`'s: no case split on `s`.

Axioms: `bv_decide` adds `Lean.ofReduceBool` (the SAT certificate is checked by compiled code).
-/

open NoCompiler NoCompiler.Rel

namespace Person.RqBv

/-- The facts on the product of a word that is a sign-extended 32-bit value and a
    sign-extended 32-bit value, as `bv_decide` takes them. -/
theorem prod_facts (a : BitVec 64) (y : BitVec 32) :
    a = BitVec.signExtend 64 (BitVec.setWidth 32 a) →
      (BitVec.sle (a * BitVec.signExtend 64 y) 0x4000000000000000#64 = true ∧
        BitVec.sle 0xc000000080000000#64 (a * BitVec.signExtend 64 y) = true ∧
        (¬(BitVec.setWidth 32 a = 0x80000000#32 ∧ y = 0x80000000#32) →
          BitVec.sle (a * BitVec.signExtend 64 y) 0x3fffffff80000000#64 = true)) := by
  intro ha
  generalize hm : BitVec.setWidth 32 a = m at ha
  subst ha
  obtain ⟨hP, hb1, hb2, hb3⟩ := RqK.prod m y
  have c1 : (0x4000000000000000#64 : BitVec 64).toInt = 4611686018427387904 := by decide
  have c2 : (0xc000000080000000#64 : BitVec 64).toInt = -4611686016279904256 := by decide
  have c3 : (0x3fffffff80000000#64 : BitVec 64).toInt = 4611686016279904256 := by decide
  have e : ∀ z : BitVec 32, z = 0x80000000#32 ↔ z.toInt = -2147483648 := by
    intro z
    constructor
    · rintro rfl; decide
    · intro h; apply BitVec.eq_of_toInt_eq; rw [h]; decide
  simp only [BitVec.sle, decide_eq_true_eq, c1, c2, c3, hP, e]
  exact ⟨hb2, hb1, hb3⟩

theorem neg_one_mul (x : BitVec 64) : 18446744073709551615#64 * x = -x := by
  rw [show (18446744073709551615#64 : BitVec 64) = -1#64 by decide, BitVec.neg_mul, BitVec.one_mul]

theorem two_mul (x : BitVec 64) : 2#64 * x = x + x := by
  rw [show (2#64 : BitVec 64) = 1#64 + 1#64 by decide, BitVec.add_mul, BitVec.one_mul]

open Lean Meta Elab Tactic

/-- The products `a * signExtend 64 y` (`y` 32 bits wide, `a` not a constant) in `e`. -/
partial def products (e : Expr) (acc : Array (Expr × Expr × Expr)) :
    MetaM (Array (Expr × Expr × Expr)) := do
  let mut acc := acc
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    match b.getAppFnArgs with
    | (``BitVec.signExtend, #[w, _, y]) =>
      if a.hasFVar && (← isDefEq w (mkNatLit 32)) then
        if !(acc.any fun p => p.1 == e) then acc := acc.push (e, a, y)
    | _ => pure ()
  | _ => pure ()
  for arg in e.getAppArgs do
    acc ← products arg acc
  return acc

/-- Abstract every product of sign-extended 32-bit factors in the hypotheses by a fresh word,
    with `prod_facts` about it. -/
elab "rq_prod_gen" : tactic => withMainContext do
  let mut ps : Array (Expr × Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    ps ← products (← instantiateMVars d.type) ps
  for (prod, a, y) in ps do
    let pf ← mkAppM ``prod_facts #[a, y]
    let ty ← inferType pf
    liftMetaTactic fun g => do
      let g ← g.assert `hP ty pf
      let (_, g) ← g.intro1P
      return [g]
    withMainContext do
      let hyps := (← getLCtx).getFVarIds
      liftMetaTactic fun g => do
        let (_, _, g) ← g.generalizeHyp #[{ expr := prod, xName? := `P }] hyps
        return [g]

end Person.RqBv

set_option hygiene false in
/-- A goal of the requant pair: unfold it to words (`goal_unfold_k`: through `Bv.evp`, which the
    kernel checks cheaply; `goal_unfold`'s `Tm.eval` proof exceeds 8 GB in the kernel), split on
    the sign of the shift amount `s` (the original shifts by `max(s, 0)`, so for `s ≥ 0` both
    products are the same term), abstract the products, `bv_decide`; where the abstraction is too
    weak (goals 3, 5, 6, 7), `bv_decide` with the multiplier. -/
macro "rq_bv" : tactic => `(tactic| (
  goal_unfold_k
  by_cases hc : BitVec.slt (ρ.w 12) 0#64 = true <;>
    simp only [hc, Bool.cond_true, Bool.cond_false, Bool.false_eq_true, BitVec.one_mul] at h <;>
    first
      | (rq_prod_gen
         simp only [Person.RqBv.neg_one_mul, Person.RqBv.two_mul] at *
         bv_decide)
      | bv_decide (config := { timeout := 300 })))
