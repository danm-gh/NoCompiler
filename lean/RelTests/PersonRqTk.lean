import NoCompiler.Rel.HandGoal
import NoCompiler.Rel.Symbolic.BvEquiv
open NoCompiler NoCompiler.Rel

namespace RqK

/-! ## Words to integers -/

theorem ti_add {x y : BitVec 64} (h1 : -9223372036854775808 ≤ x.toInt + y.toInt)
    (h2 : x.toInt + y.toInt < 9223372036854775808) : (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]; apply Int.bmod_eq_of_le <;> simp <;> omega

theorem ti_mul {x y : BitVec 64} (h1 : -9223372036854775808 ≤ x.toInt * y.toInt)
    (h2 : x.toInt * y.toInt < 9223372036854775808) : (x * y).toInt = x.toInt * y.toInt := by
  rw [BitVec.toInt_mul]; apply Int.bmod_eq_of_le <;> simp <;> omega

theorem ti_add32 {x y : BitVec 32} (h1 : -2147483648 ≤ x.toInt + y.toInt)
    (h2 : x.toInt + y.toInt < 2147483648) : (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]; apply Int.bmod_eq_of_le <;> simp <;> omega

theorem ti_sra {w n : Nat} {x : BitVec w} : (x.sshiftRight n).toInt = x.toInt / 2 ^ n := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; push_cast; rfl

theorem ti_sext {x : BitVec 32} : (BitVec.signExtend 64 x).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by omega)

theorem ti_setw {x : BitVec 64} (h1 : -2147483648 ≤ x.toInt) (h2 : x.toInt < 2147483648) :
    (BitVec.setWidth 32 x).toInt = x.toInt := by
  rw [BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_cond] at *
  have := x.isLt
  rw [Int.bmod_def]
  split at h1 <;> split at h2 <;> split <;> simp_all <;> omega

theorem beq_false {w : Nat} {x y : BitVec w} : (x == y) = false ↔ x.toInt ≠ y.toInt := by
  rw [ne_eq, BitVec.toInt_inj]; simp
theorem beq_true {w : Nat} {x y : BitVec w} : (x == y) = true ↔ x.toInt = y.toInt := by
  rw [BitVec.toInt_inj]; simp
theorem slt_true {w : Nat} {x y : BitVec w} : x.slt y = true ↔ x.toInt < y.toInt :=
  BitVec.slt_iff_toInt_lt
theorem slt_false {w : Nat} {x y : BitVec w} : x.slt y = false ↔ ¬ x.toInt < y.toInt := by
  rw [← BitVec.slt_iff_toInt_lt]; simp

end RqK


namespace RqK

theorem sext_of (a : BitVec 64)
    (h : (a + 18446744073709551615#64 * BitVec.signExtend 64 (BitVec.setWidth 32 a + BitVec.setWidth 32 0#64) == 0#64) = true) :
    a = BitVec.signExtend 64 (BitVec.setWidth 32 a) := by
  have h' := eq_of_beq h
  have e0 : BitVec.setWidth 32 a + BitVec.setWidth 32 0#64 = BitVec.setWidth 32 a := by simp
  rw [e0] at h'
  generalize BitVec.signExtend 64 (BitVec.setWidth 32 a) = y at *
  bv_omega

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

theorem toInt_min {q : BitVec 32} : q.toInt = -2147483648 ↔ q = 0x80000000#32 := by
  rw [← BitVec.toInt_inj]; rfl

/-- The saturation test `(m ^ MIN) | (MIN ^ y) == 0` on sign-extended words. -/
theorem sat_iff (p q : BitVec 32) :
    (((BitVec.signExtend 64 p ^^^ 0xffffffff80000000#64) ||| (0xffffffff80000000#64 ^^^ BitVec.signExtend 64 q)) == 0#64) = true ↔
      (p.toInt = -2147483648 ∧ q.toInt = -2147483648) := by
  rw [beq_iff_eq, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff,
    toInt_min, toInt_min]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · apply BitVec.eq_of_toInt_eq; have := congrArg BitVec.toInt h1; rw [ti_sext] at this; rw [this]; rfl
    · apply BitVec.eq_of_toInt_eq; have := congrArg BitVec.toInt h2.symm; rw [ti_sext] at this; rw [this]; rfl
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem sat_false (p q : BitVec 32) :
    (((BitVec.signExtend 64 p ^^^ 0xffffffff80000000#64) ||| (0xffffffff80000000#64 ^^^ BitVec.signExtend 64 q)) == 0#64) = false ↔
      ¬(p.toInt = -2147483648 ∧ q.toInt = -2147483648) := by
  rw [← sat_iff]; simp

theorem amt31 (s : BitVec 32) (h : s.toNat < 32) : s &&& 31#32 = s := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have := Nat.and_two_pow_sub_one_eq_mod s.toNat 5
  simp only [Nat.reducePow, Nat.add_one_sub_one] at this
  simp [this]; omega

/-- `srli(srai(x, 63), 33)`: `2^31 - 1` for a negative `x`, else 0. -/
theorem ti_srl_neg {x : BitVec 64} (h : x.toInt < 0) : ((x.sshiftRight 63) >>> 33).toInt = 2147483647 := by
  have : x.sshiftRight 63 = 18446744073709551615#64 := by
    apply BitVec.eq_of_toInt_eq; rw [ti_sra]; simp
    have := BitVec.le_toInt x; simp at this; omega
  rw [this]; rfl
theorem ti_srl_nonneg {x : BitVec 64} (h : 0 ≤ x.toInt) : ((x.sshiftRight 63) >>> 33).toInt = 0 := by
  have : x.sshiftRight 63 = 0#64 := by
    apply BitVec.eq_of_toInt_eq; rw [ti_sra]; simp
    have := BitVec.toInt_lt (x := x); simp at this; omega
  rw [this]; rfl

end RqK

syntax "rq_disch" : tactic
macro_rules
  | `(tactic| rq_disch) => `(tactic| (
      (try simp (disch := rq_disch) only [RqK.ti_add, RqK.ti_add32, RqK.ti_srl_neg, RqK.ti_srl_nonneg, RqK.ti_mul, RqK.ti_sra, RqK.ti_sext,
        RqK.ti_setw, BitVec.toInt_ofNat, BitVec.reduceToInt, BitVec.sshiftRight', BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToNat, BitVec.add_zero, BitVec.setWidth_setWidth_of_le, Int.reducePow, Nat.reducePow, Int.reduceBmod,
        Int.reduceNeg, Int.reduceDiv]) <;> omega))

/-- Words to integers in `h`, then `omega`. -/
macro "rq_int" h:ident : tactic => `(tactic| (
  simp only [RqK.beq_false, RqK.beq_true, RqK.slt_true, RqK.slt_false] at $h:ident
  simp (disch := rq_disch) only [RqK.ti_add, RqK.ti_add32, RqK.ti_srl_neg, RqK.ti_srl_nonneg, RqK.ti_mul, RqK.ti_sra, RqK.ti_sext, RqK.ti_setw,
    BitVec.toInt_ofNat, BitVec.reduceToInt, BitVec.sshiftRight', BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToNat, BitVec.add_zero, BitVec.setWidth_setWidth_of_le, Int.reducePow, Nat.reducePow, Int.reduceBmod, Int.reduceNeg,
    Int.reduceDiv] at $h:ident))


set_option hygiene false in
/-- `goal_unfold` for deep goals: the terms are evaluated through `Bv.evp` (the primitive
    recursor, which the kernel unfolds by iota reduction), not `Tm.eval` (`brecOn`: the kernel
    check of the unfolding of a requant goal exceeds 8 GB). -/
macro "goal_unfold_k" : tactic => `(tactic| (
  intro ρ h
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
