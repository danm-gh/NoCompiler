import Arm64.Trusted.ISA.Eval
import NoCompiler.Shared.MOp

/-!
Layer 1 of `docs/implementation/layered-soundness.md`: `AddWithCarry` and the NZCV flags, for a width `w`.

`awc w x y cin` is the architectural `AddWithCarry` (ARM ASL), written once over `BitVec (w+1)`.
AArch64's `AddWithCarry64`/`AddWithCarry32` are it at `w = 64`/`32` by definition, and
ARMv7E-M's `addWithCarry` computes the same result, carry and overflow (`armv7em_awc`). The
flag facts after an addition or subtraction (what C, Z and N ≠ V say about the operands) are
proved here once.
-/
namespace NoCompiler.Shared

/-- `AddWithCarry` at width `w`: the result and NZCV. -/
def awc (w : Nat) (x y : BitVec w) (carryIn : Bool) : BitVec w × Arm64.PState :=
  let cin : BitVec (w + 1) := if carryIn then 1#(w + 1) else 0#(w + 1)
  let usum : BitVec (w + 1) := cin + (y.zeroExtend (w + 1) + x.zeroExtend (w + 1))
  let ssum : BitVec (w + 1) := cin + (y.signExtend (w + 1) + x.signExtend (w + 1))
  let res : BitVec w := usum.truncate w
  (res, { n := res.msb, z := res == 0#w, c := usum.msb, v := ssum.msb != res.msb })

theorem awc64 (x y : BitVec 64) (c : Bool) : Arm64.AddWithCarry64 x y c = awc 64 x y c := rfl
theorem awc32 (x y : BitVec 32) (c : Bool) : Arm64.AddWithCarry32 x y c = awc 32 x y c := rfl

theorem two_pow_succ' (w : Nat) : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega

theorem lt_two_pow_succ {w a : Nat} (h : a < 2 ^ w) : a < 2 ^ (w + 1) := by
  rw [two_pow_succ']; omega

/-- The unsigned sum over `w + 1` bits does not wrap. -/
theorem usum_toNat (w : Nat) (x y : BitVec w) (c : Bool) :
    ((if c then 1#(w + 1) else 0#(w + 1)) + (y.zeroExtend (w + 1) + x.zeroExtend (w + 1))).toNat =
      x.toNat + y.toNat + c.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have e := two_pow_succ' w
  have h1 : (1 : Nat) < 2 ^ (w + 1) := by
    have := Nat.one_le_two_pow (n := w); omega
  have hc : (if c then 1#(w + 1) else 0#(w + 1)).toNat = c.toNat := by
    cases c <;> simp [Nat.mod_eq_of_lt h1]
  rw [BitVec.toNat_add, BitVec.toNat_add, hc]
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_two_pow_succ hx),
    Nat.mod_eq_of_lt (lt_two_pow_succ hy)]
  have hc1 : c.toNat ≤ 1 := Bool.toNat_le c
  generalize 2 ^ (w + 1) = M at *
  rw [Nat.mod_eq_of_lt (show y.toNat + x.toNat < M by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- The result: `x + y + carryIn` modulo `2^w`. -/
theorem awc_toNat (w : Nat) (x y : BitVec w) (c : Bool) :
    (awc w x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ w := by
  simp only [awc, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [usum_toNat]

/-- C: the unsigned sum reaches `2^w`. -/
theorem awc_c (w : Nat) (x y : BitVec w) (c : Bool) :
    (awc w x y c).2.c = decide (2 ^ w ≤ x.toNat + y.toNat + c.toNat) := by
  simp only [awc, BitVec.msb_eq_decide, usum_toNat, Nat.add_sub_cancel]

theorem awc_z (w : Nat) (x y : BitVec w) (c : Bool) :
    (awc w x y c).2.z = ((awc w x y c).1 == 0#w) := rfl

theorem awc_add (w : Nat) (x y : BitVec w) : (awc w x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  rw [awc_toNat, BitVec.toNat_add]; rfl

theorem awc_sub (w : Nat) (x y : BitVec w) : (awc w x (~~~y) true).1 = x - y := by
  apply BitVec.eq_of_toNat_eq
  rw [awc_toNat, BitVec.toNat_sub, BitVec.toNat_not]
  have := y.isLt
  simp only [Bool.toNat_true]
  congr 1; omega

theorem awc_res (w : Nat) (sub : Bool) (x y : BitVec w) :
    (awc w x (if sub then ~~~y else y) sub).1 = if sub then x - y else x + y := by
  cases sub
  · exact awc_add w x y
  · exact awc_sub w x y

/-- C after `x − y`: no borrow, `y ≤ x` unsigned. -/
theorem sub_c (w : Nat) (x y : BitVec w) :
    (awc w x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  rw [awc_c, BitVec.toNat_not]
  have := y.isLt
  simp only [Bool.toNat_true]
  congr 1; apply propext; omega

theorem add_c (w : Nat) (x y : BitVec w) :
    (awc w x y false).2.c = decide (2 ^ w ≤ x.toNat + y.toNat) := by
  rw [awc_c]; rfl

theorem sub_z (w : Nat) (x y : BitVec w) : (awc w x (~~~y) true).2.z = decide (x = y) := by
  rw [awc_z, awc_sub]
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0#w := fun e => h (by rw [← BitVec.sub_add_cancel x y, e, BitVec.zero_add])
    simp [h, this]

theorem add_z (w : Nat) (x y : BitVec w) :
    (awc w x y false).2.z = decide ((x.toNat + y.toNat) % 2 ^ w = 0) := by
  rw [awc_z]
  have e : ((awc w x y false).1 == 0#w) = decide ((awc w x y false).1.toNat = 0) := by
    by_cases h : (awc w x y false).1 = 0#w
    · simp [h]
    · have : (awc w x y false).1.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))
      simp [h, this]
  rw [e, awc_toNat]; rfl

theorem toInt_not (w : Nat) (hw : 0 < w) (y : BitVec w) : (~~~y).toInt = -y.toInt - 1 := by
  have := y.isLt
  have he : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hw]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond (x := y), BitVec.toNat_not,
    Nat.sub_sub, Int.natCast_sub (show 1 + y.toNat ≤ 2 ^ w by omega), Int.natCast_add]
  generalize 2 ^ (w - 1) = H at *
  generalize 2 ^ w = M at *
  generalize y.toNat = Y at *
  subst he
  split <;> split <;> omega

/-- The signed sum over `w + 1` bits does not wrap (`w ≥ 1`). -/
theorem ssum_toInt (w : Nat) (hw : 0 < w) (x y : BitVec w) (c : Bool) :
    ((if c then 1#(w + 1) else 0#(w + 1)) + (y.signExtend (w + 1) + x.signExtend (w + 1))).toInt =
      x.toInt + y.toInt + (c.toNat : Int) := by
  have hx1 := x.toInt_lt; have hx0 := x.le_toInt; have hy1 := y.toInt_lt; have hy0 := y.le_toInt
  have hp : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    rw [Int.pow_succ]; simp; omega
  have hq : ((2 ^ (w + 1) : Nat) : Int) = 4 * 2 ^ (w - 1) := by
    rw [Int.natCast_pow]; push_cast; rw [Int.pow_succ, hp]; omega
  have hpos : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
  rw [BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega)]
  have hc : (if c then 1#(w + 1) else 0#(w + 1)).toInt = (c.toNat : Int) := by
    cases c
    · simp
    · simp only [ite_true, Bool.toNat_true]
      rw [BitVec.toInt_eq_toNat_cond]
      have h1 : (1 : Nat) < 2 ^ (w + 1) := Nat.one_lt_two_pow (by omega)
      have h2 : 2 * 1 < 2 ^ (w + 1) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ w + 1 by omega); omega
      simp [Nat.mod_eq_of_lt h1, h2]
  have e1 : (y.toInt + x.toInt).bmod (2 ^ (w + 1)) = y.toInt + x.toInt :=
    Int.bmod_eq_of_le (by rw [hq]; omega) (by rw [hq]; omega)
  rw [e1, hc]
  have e2 : ((c.toNat : Int) + (y.toInt + x.toInt)).bmod (2 ^ (w + 1)) =
      (c.toNat : Int) + (y.toInt + x.toInt) := by
    have : (c.toNat : Int) ≤ 1 := by cases c <;> simp
    have : (0 : Int) ≤ c.toNat := Int.natCast_nonneg _
    exact Int.bmod_eq_of_le (by rw [hq]; omega) (by rw [hq]; omega)
  rw [e2]; omega

/-- N ≠ V: the signed sum is negative. -/
theorem awc_nv (w : Nat) (hw : 0 < w) (x y : BitVec w) (c : Bool) :
    ((awc w x y c).2.n != (awc w x y c).2.v) = decide (x.toInt + y.toInt + (c.toNat : Int) < 0) := by
  simp only [awc]
  have hb : ∀ a b : Bool, (a != (b != a)) = b := by decide
  rw [hb, BitVec.msb_eq_toInt, ssum_toInt w hw]

/-- N ≠ V after `x − y`: `x < y` signed. -/
theorem sub_nv (w : Nat) (hw : 0 < w) (x y : BitVec w) :
    ((awc w x (~~~y) true).2.n != (awc w x (~~~y) true).2.v) = decide (x.toInt < y.toInt) := by
  rw [awc_nv w hw, toInt_not w hw]
  congr 1; apply propext; simp only [Bool.toNat_true]; omega

theorem add_nv (w : Nat) (hw : 0 < w) (x y : BitVec w) :
    ((awc w x y false).2.n != (awc w x y false).2.v) = decide (x.toInt + y.toInt < 0) := by
  rw [awc_nv w hw]; simp


private theorem dec_eq_not {p q : Prop} [Decidable p] [Decidable q] (h : decide p = !decide q) :
    p ↔ ¬q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- V: the result, read signed, is not the signed sum (`w ≥ 1`). -/
theorem awc_v (w : Nat) (hw : 0 < w) (x y : BitVec w) (c : Bool) :
    (awc w x y c).2.v = decide ((awc w x y c).1.toInt ≠ x.toInt + y.toInt + (c.toNat : Int)) := by
  have hnv := awc_nv w hw x y c
  have hn : (awc w x y c).2.n = (awc w x y c).1.msb := rfl
  rw [hn, BitVec.msb_eq_toInt] at hnv
  have ht := awc_toNat w x y c
  have he : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hw]
  have hx := x.isLt; have hy := y.isLt; have hr := (awc w x y c).1.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  rw [BitVec.toInt_eq_toNat_cond] at hnv ⊢
  rw [BitVec.toInt_eq_toNat_cond x, BitVec.toInt_eq_toNat_cond y] at hnv ⊢
  revert hnv
  generalize (awc w x y c).2.v = V
  generalize (awc w x y c).1.toNat = RN at *
  generalize x.toNat = XN at *
  generalize y.toNat = YN at *
  generalize c.toNat = C at *
  generalize 2 ^ (w - 1) = H at *
  generalize 2 ^ w = N at *
  subst he
  have hmod : (XN + YN + C) % (2 * H) = if XN + YN + C < 2 * H then XN + YN + C else XN + YN + C - 2 * H := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at ht
  have hR : (RN = XN + YN + C ∧ XN + YN + C < 2 * H) ∨ (RN + 2 * H = XN + YN + C ∧ 2 * H ≤ XN + YN + C) := by
    split at ht <;> omega
  clear ht hmod
  intro hnv
  push_cast at hnv ⊢
  by_cases h1 : 2 * RN < 2 * H <;> by_cases h2 : 2 * XN < 2 * H <;> by_cases h3 : 2 * YN < 2 * H <;>
    simp only [h1, h2, h3, ite_true, ite_false] at hnv ⊢ <;> cases V <;> simp at hnv ⊢
  all_goals first | omega | (have := dec_eq_not hnv; omega)

/-- The micro-operations' `awcFlags` (`Shared/MOp`) is `awc`'s NZCV. -/
theorem awcFlags_eq (w : Nat) (hw : 0 < w) (x y : BitVec w) (cin : Bool) (f : Flags) :
    awcFlags x y cin f =
      ⟨(awc w x y cin).2.n, (awc w x y cin).2.z, (awc w x y cin).2.c, (awc w x y cin).2.v, f.q⟩ := by
  have hres : BitVec.ofNat w (x.toNat + y.toNat + (if cin then 1 else 0)) = (awc w x y cin).1 := by
    apply BitVec.eq_of_toNat_eq
    rw [awc_toNat, BitVec.toNat_ofNat]; cases cin <;> rfl
  have hc : ((if cin then 1 else 0) : Nat) = cin.toNat := by cases cin <;> rfl
  unfold awcFlags
  simp only [hc] at hres ⊢
  rw [hres]
  rw [awc_c, awc_v w hw, awc_z]
  rfl

end NoCompiler.Shared
