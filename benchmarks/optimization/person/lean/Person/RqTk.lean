import Lean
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


namespace RqK

/-- `x >>> 31` on a word: its sign bit. -/
theorem ti_srl31_neg {x : BitVec 32} (h : x.toInt < 0) : (x >>> 31).toInt = 1 := by
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  split at h <;> split <;> simp_all <;> omega
theorem ti_srl31_nonneg {x : BitVec 32} (h : 0 ≤ x.toInt) : (x >>> 31).toInt = 0 := by
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  split at h <;> split <;> simp_all <;> omega

end RqK

set_option hygiene false in
/-- `(x &&& (2^k - 1)#64).toInt = x.toInt % 2^k` for a literal mask. -/
macro "mask_tac" k:num : tactic => `(tactic| (
  have hm := Nat.and_two_pow_sub_one_eq_mod (BitVec.toNat x) $k
  simp only [Nat.reducePow, Nat.reduceSub] at hm
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond x, BitVec.toNat_and, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.reduceMod] at hm ⊢
  rw [hm]
  have := x.isLt
  split <;> split <;> omega))

namespace RqK
theorem and_mask_1 (x : BitVec 64) : (x &&& 1#64).toInt = x.toInt % 2 := by mask_tac 1
theorem and_mask_2 (x : BitVec 64) : (x &&& 3#64).toInt = x.toInt % 4 := by mask_tac 2
theorem and_mask_3 (x : BitVec 64) : (x &&& 7#64).toInt = x.toInt % 8 := by mask_tac 3
theorem and_mask_4 (x : BitVec 64) : (x &&& 15#64).toInt = x.toInt % 16 := by mask_tac 4
theorem and_mask_5 (x : BitVec 64) : (x &&& 31#64).toInt = x.toInt % 32 := by mask_tac 5
theorem and_mask_6 (x : BitVec 64) : (x &&& 63#64).toInt = x.toInt % 64 := by mask_tac 6
theorem and_mask_7 (x : BitVec 64) : (x &&& 127#64).toInt = x.toInt % 128 := by mask_tac 7
theorem and_mask_8 (x : BitVec 64) : (x &&& 255#64).toInt = x.toInt % 256 := by mask_tac 8
theorem and_mask_9 (x : BitVec 64) : (x &&& 511#64).toInt = x.toInt % 512 := by mask_tac 9
theorem and_mask_10 (x : BitVec 64) : (x &&& 1023#64).toInt = x.toInt % 1024 := by mask_tac 10
theorem and_mask_11 (x : BitVec 64) : (x &&& 2047#64).toInt = x.toInt % 2048 := by mask_tac 11
theorem and_mask_12 (x : BitVec 64) : (x &&& 4095#64).toInt = x.toInt % 4096 := by mask_tac 12
theorem and_mask_13 (x : BitVec 64) : (x &&& 8191#64).toInt = x.toInt % 8192 := by mask_tac 13
theorem and_mask_14 (x : BitVec 64) : (x &&& 16383#64).toInt = x.toInt % 16384 := by mask_tac 14
theorem and_mask_15 (x : BitVec 64) : (x &&& 32767#64).toInt = x.toInt % 32768 := by mask_tac 15
theorem and_mask_16 (x : BitVec 64) : (x &&& 65535#64).toInt = x.toInt % 65536 := by mask_tac 16
theorem and_mask_17 (x : BitVec 64) : (x &&& 131071#64).toInt = x.toInt % 131072 := by mask_tac 17
theorem and_mask_18 (x : BitVec 64) : (x &&& 262143#64).toInt = x.toInt % 262144 := by mask_tac 18
theorem and_mask_19 (x : BitVec 64) : (x &&& 524287#64).toInt = x.toInt % 524288 := by mask_tac 19
theorem and_mask_20 (x : BitVec 64) : (x &&& 1048575#64).toInt = x.toInt % 1048576 := by mask_tac 20
theorem and_mask_21 (x : BitVec 64) : (x &&& 2097151#64).toInt = x.toInt % 2097152 := by mask_tac 21
theorem and_mask_22 (x : BitVec 64) : (x &&& 4194303#64).toInt = x.toInt % 4194304 := by mask_tac 22
theorem and_mask_23 (x : BitVec 64) : (x &&& 8388607#64).toInt = x.toInt % 8388608 := by mask_tac 23
theorem and_mask_24 (x : BitVec 64) : (x &&& 16777215#64).toInt = x.toInt % 16777216 := by mask_tac 24
theorem and_mask_25 (x : BitVec 64) : (x &&& 33554431#64).toInt = x.toInt % 33554432 := by mask_tac 25
theorem and_mask_26 (x : BitVec 64) : (x &&& 67108863#64).toInt = x.toInt % 67108864 := by mask_tac 26
theorem and_mask_27 (x : BitVec 64) : (x &&& 134217727#64).toInt = x.toInt % 134217728 := by mask_tac 27
theorem and_mask_28 (x : BitVec 64) : (x &&& 268435455#64).toInt = x.toInt % 268435456 := by mask_tac 28
theorem and_mask_29 (x : BitVec 64) : (x &&& 536870911#64).toInt = x.toInt % 536870912 := by mask_tac 29
theorem and_mask_30 (x : BitVec 64) : (x &&& 1073741823#64).toInt = x.toInt % 1073741824 := by mask_tac 30
theorem and_mask_31 (x : BitVec 64) : (x &&& 2147483647#64).toInt = x.toInt % 2147483648 := by mask_tac 31

end RqK

syntax "rq_disch" : tactic
syntax "rq_disch_body" : tactic
macro_rules
  | `(tactic| rq_disch_body) => `(tactic| (
      (try simp (config := { maxDischargeDepth := 12 }) (disch := rq_disch) only [RqK.ti_add, RqK.ti_add32, RqK.ti_srl31_neg, RqK.ti_srl31_nonneg, RqK.and_mask_1, RqK.and_mask_2, RqK.and_mask_3, RqK.and_mask_4, RqK.and_mask_5, RqK.and_mask_6, RqK.and_mask_7, RqK.and_mask_8, RqK.and_mask_9, RqK.and_mask_10, RqK.and_mask_11, RqK.and_mask_12, RqK.and_mask_13, RqK.and_mask_14, RqK.and_mask_15, RqK.and_mask_16, RqK.and_mask_17, RqK.and_mask_18, RqK.and_mask_19, RqK.and_mask_20, RqK.and_mask_21, RqK.and_mask_22, RqK.and_mask_23, RqK.and_mask_24, RqK.and_mask_25, RqK.and_mask_26, RqK.and_mask_27, RqK.and_mask_28, RqK.and_mask_29, RqK.and_mask_30, RqK.and_mask_31, RqK.ti_srl_neg, RqK.ti_srl_nonneg, RqK.ti_mul, RqK.ti_sra, RqK.ti_sext,
        RqK.ti_setw, BitVec.ofNat_eq_ofNat, BitVec.and_zero, BitVec.reduceMul, BitVec.toInt_ofNat, BitVec.reduceToInt, BitVec.sshiftRight', BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToNat, BitVec.add_zero, BitVec.setWidth_setWidth_of_le, Int.reducePow, Nat.reducePow, Int.reduceBmod,
        Int.reduceNeg, Int.reduceDiv]) <;> omega))

open Lean Elab Tactic in
/-- The discharger of `rq_int`, without error recovery: a side goal `omega` cannot prove fails
    the rewrite (in recovery mode `omega` would log the error and close the goal with `sorry`). -/
elab_rules : tactic
  | `(tactic| rq_disch) => do withoutRecover (evalTactic (← `(tactic| rq_disch_body)))

/-- Words to integers in `h`, then `omega`. -/
macro "rq_int" h:ident : tactic => `(tactic| (
  try simp only [RqK.beq_false, RqK.beq_true, RqK.slt_true, RqK.slt_false, BitVec.ofNat_eq_ofNat] at $h:ident
  simp (config := { maxDischargeDepth := 12 }) (disch := rq_disch) only [RqK.ti_add, RqK.ti_add32, RqK.ti_srl31_neg, RqK.ti_srl31_nonneg, RqK.and_mask_1, RqK.and_mask_2, RqK.and_mask_3, RqK.and_mask_4, RqK.and_mask_5, RqK.and_mask_6, RqK.and_mask_7, RqK.and_mask_8, RqK.and_mask_9, RqK.and_mask_10, RqK.and_mask_11, RqK.and_mask_12, RqK.and_mask_13, RqK.and_mask_14, RqK.and_mask_15, RqK.and_mask_16, RqK.and_mask_17, RqK.and_mask_18, RqK.and_mask_19, RqK.and_mask_20, RqK.and_mask_21, RqK.and_mask_22, RqK.and_mask_23, RqK.and_mask_24, RqK.and_mask_25, RqK.and_mask_26, RqK.and_mask_27, RqK.and_mask_28, RqK.and_mask_29, RqK.and_mask_30, RqK.and_mask_31, RqK.ti_srl_neg, RqK.ti_srl_nonneg, RqK.ti_mul, RqK.ti_sra, RqK.ti_sext, RqK.ti_setw,
    BitVec.ofNat_eq_ofNat, BitVec.and_zero, BitVec.reduceMul, BitVec.toInt_ofNat, BitVec.reduceToInt, BitVec.sshiftRight', BitVec.reduceSetWidth, BitVec.reduceAnd, BitVec.reduceToNat, BitVec.add_zero, BitVec.setWidth_setWidth_of_le, Int.reducePow, Nat.reducePow, Int.reduceBmod, Int.reduceNeg,
    Int.reduceDiv] at $h:ident))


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
