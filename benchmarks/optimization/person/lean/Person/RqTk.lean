import Lean
import NoCompiler.Rel.Symbolic.HandGoal
import NoCompiler.Rel.Symbolic.BvEquiv
open NoCompiler NoCompiler.Rel

/-! Toolkit for `Person.RqBv`: the exact product of two sign-extended words with its bounds, and
    the unfolding of a goal through `Bv.evp`. -/

namespace RqK

theorem ti_sext {x : BitVec 32} : (BitVec.signExtend 64 x).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by omega)

theorem imul_bounds (a b : Int) (h1 : -2147483648 ≤ a) (h2 : a < 2147483648)
    (h3 : -2147483648 ≤ b) (h4 : b < 2147483648) :
    -4611686016279904256 ≤ a * b ∧ a * b ≤ 4611686018427387904 ∧
      (¬(a = -2147483648 ∧ b = -2147483648) → a * b ≤ 4611686016279904256) := by
  rcases Int.le_total 0 a with ha | ha <;> rcases Int.le_total 0 b with hb | hb
  · have u := Int.mul_le_mul (show a ≤ 2147483647 by omega) (show b ≤ 2147483647 by omega) hb (by omega)
    have l := Int.mul_nonneg ha hb
    generalize a * b = p at *
    omega
  · have u := Int.mul_le_mul (show a ≤ 2147483647 by omega) (show -b ≤ 2147483648 by omega) (by omega) (by omega)
    have l := Int.mul_nonneg ha (show 0 ≤ -b by omega)
    rw [Int.mul_neg] at u l
    generalize a * b = p at *
    omega
  · have u := Int.mul_le_mul (show -a ≤ 2147483648 by omega) (show b ≤ 2147483647 by omega) hb (by omega)
    have l := Int.mul_nonneg (show 0 ≤ -a by omega) hb
    rw [Int.neg_mul] at u l
    generalize a * b = p at *
    omega
  · have l := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -b by omega)
    have u := Int.mul_le_mul (show -a ≤ 2147483648 by omega) (show -b ≤ 2147483648 by omega) (by omega) (by omega)
    rw [Int.neg_mul_neg] at u l
    refine ⟨by omega, by omega, fun hn => ?_⟩
    rcases Int.lt_or_le (-a) 2147483648 with ha' | ha'
    · have := Int.mul_le_mul (show -a ≤ 2147483647 by omega) (show -b ≤ 2147483648 by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg] at this
      omega
    · have := Int.mul_le_mul (show -a ≤ 2147483648 by omega) (show -b ≤ 2147483647 by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg] at this
      omega

/-- The product of two sign-extended words, exactly, with its bounds. -/
theorem prod (m y : BitVec 32) :
    (BitVec.signExtend 64 m * BitVec.signExtend 64 y).toInt = m.toInt * y.toInt ∧
    -4611686016279904256 ≤ m.toInt * y.toInt ∧ m.toInt * y.toInt ≤ 4611686018427387904 ∧
    (¬(m.toInt = -2147483648 ∧ y.toInt = -2147483648) → m.toInt * y.toInt ≤ 4611686016279904256) := by
  have hp1 := BitVec.le_toInt m
  have hp2 := BitVec.toInt_lt (x := m)
  have hq1 := BitVec.le_toInt y
  have hq2 := BitVec.toInt_lt (x := y)
  simp only [Nat.reduceSub] at hp1 hp2 hq1 hq2
  have hb := imul_bounds m.toInt y.toInt (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, hb⟩
  rw [BitVec.toInt_mul, ti_sext, ti_sext]
  apply Int.bmod_eq_of_le <;> simp <;> omega

end RqK

set_option hygiene false in
/-- `goal_unfold` for deep goals (on a hypothesis `h` over an environment `ρ`): the terms are evaluated through `Bv.evp` (the primitive
    recursor, which the kernel unfolds by iota reduction), not `Tm.eval` (`brecOn`: the kernel
    check of the unfolding of a requant goal exceeds 8 GB). -/
macro "goal_unfold_at" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp only [NoCompiler.Rel.Bv.B_evp] at h
  simp only [NoCompiler.Rel.Bv.evp_var, NoCompiler.Rel.Bv.evp_lit, NoCompiler.Rel.Bv.evp_rop,
    NoCompiler.Rel.Bv.evp_rwop, NoCompiler.Rel.Bv.evp_uop, NoCompiler.Rel.Bv.evp_sh,
    NoCompiler.Rel.Bv.evp_shw, NoCompiler.Rel.Bv.evp_b2w, NoCompiler.Rel.Bv.evp_blit,
    NoCompiler.Rel.Bv.evp_br, NoCompiler.Rel.Bv.evp_bnot, NoCompiler.Rel.Bv.evp_ite,
    Bool.cond_true, Bool.cond_false, Bool.cond_decide] at h
  simp only [NoCompiler.evalBr, NoCompiler.evalR,
    NoCompiler.evalRW, NoCompiler.evalU, NoCompiler.w32, NoCompiler.evalSh, NoCompiler.evalShW,
    NoCompiler.bool64, NoCompiler.sext32, NoCompiler.zext32, NoCompiler.mulhUU,
    NoCompiler.Rel.GoalBv.sll_amt, NoCompiler.Rel.GoalBv.srl_amt, NoCompiler.Rel.GoalBv.sra_amt,
    NoCompiler.Rel.GoalBv.sll32_amt, NoCompiler.Rel.GoalBv.srl32_amt,
    NoCompiler.Rel.GoalBv.sra32_amt] at h))

set_option hygiene false in
/-- `goal_unfold_at` after introducing the environment `ρ` and the literals `h`. -/
macro "goal_unfold_k" : tactic => `(tactic| (intro ρ h; goal_unfold_at))
