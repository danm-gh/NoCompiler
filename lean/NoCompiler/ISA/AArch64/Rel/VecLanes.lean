import NoCompiler.ISA.AArch64.Rel.VecDefs

/-!
Lanes of 128-bit values: upstream's lane loops (`zipSimdLanes`, `mapSimdLanes` and the like, a
`for` over the lanes that ORs each result lane in at its place) and `getSimdLane`, read back
lane by lane as `laneN`.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-- Upstream's lane mask, `(1 << e) - 1`. -/
abbrev lmask (e : Nat) : BitVec 128 := (1#128 <<< e) - 1#128

theorem lmask_toNat {e : Nat} (he : e < 128) : (lmask e).toNat = 2 ^ e - 1 := by
  have h1 : (1#128 <<< e).toNat = 2 ^ e := by
    rw [BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.one_mod_two_pow (show 0 < 128 by omega), Nat.shiftLeft_eq,
      Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) he)
  have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  rw [BitVec.toNat_sub, h1]
  simp only [BitVec.toNat_ofNat]
  have : 2 ^ e < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) he
  rw [show (2 ^ 128 - 1 % 2 ^ 128 + 2 ^ e) = 2 ^ 128 + (2 ^ e - 1) by
    rw [Nat.one_mod_two_pow (by omega)]; omega]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem lmask_getLsbD {e : Nat} (he : e < 128) (j : Nat) : (lmask e).getLsbD j = decide (j < e) := by
  rw [BitVec.getLsbD, lmask_toNat he, Nat.testBit_two_pow_sub_one]

/-- The bits of a lane. -/
theorem laneN_getLsbD (v : BitVec 128) (e i j : Nat) :
    (laneN v e i).getLsbD j = (decide (j < 64) && decide (j < e) && v.getLsbD (j + e * i)) := by
  rw [laneN, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [BitVec.getLsbD, Bool.and_assoc]

theorem laneN_ext {v : BitVec 128} {e i : Nat} {w : Word}
    (h : ∀ j, j < 64 → w.getLsbD j = (decide (j < e) && v.getLsbD (j + e * i))) : laneN v e i = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [laneN_getLsbD, h j hj]; simp [hj]

/-- One step of upstream's lane loops: lane `i`'s result ORed in at its place. -/
def packStep (e : Nat) (g : Nat → BitVec 128) (acc : BitVec 128) (i : Nat) : BitVec 128 :=
  acc ||| ((g i &&& lmask e) <<< (i * e))

/-- Upstream's lane loop over lanes `0 … n-1`. -/
def pack (e : Nat) (g : Nat → BitVec 128) (n : Nat) : BitVec 128 :=
  (List.range' 0 n).foldl (packStep e g) 0#128

theorem pack_getLsbD {e : Nat} (he : 0 < e) (he' : e < 128) (g : Nat → BitVec 128) (n b : Nat) :
    (pack e g n).getLsbD b = (decide (b < 128) && decide (b < n * e) && (g (b / e)).getLsbD (b % e)) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    unfold pack at ih ⊢
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, packStep, BitVec.getLsbD_or, ih,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, lmask_getLsbD he']
    have hs : (n + 1) * e = n * e + e := by rw [Nat.add_mul, Nat.one_mul]
    by_cases h1 : b < n * e
    · have : b < (n + 1) * e := by omega
      simp [h1, this]
    · by_cases h2 : b < (n + 1) * e
      · have hd : b / e = n := Nat.div_eq_of_lt_le (by omega) h2
        have hm : b % e = b - n * e := by
          rw [Nat.mod_eq_sub_mul_div, hd, Nat.mul_comm]
        have : b - n * e < e := by omega
        simp [h1, h2, hd, hm, this]
      · have : ¬ b - n * e < e := by omega
        simp [h1, h2, this]

/-- Lane `i` of a lane loop over `n` lanes: the loop's result for it, or zero past them. -/
theorem laneN_pack {e : Nat} (he : 0 < e) (he' : e ≤ 64) (g : Nat → BitVec 128) {n : Nat}
    (hn : n * e ≤ 128) (i : Nat) :
    laneN (pack e g n) e i = if i < n then BitVec.ofNat 64 ((g i).toNat % 2 ^ e) else 0 := by
  apply laneN_ext
  intro j hj
  rw [pack_getLsbD he (by omega)]
  split
  · rename_i hi
    have h3 : (i + 1) * e ≤ n * e := Nat.mul_le_mul_right e hi
    have h4 : (i + 1) * e = e * i + e := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    by_cases hje : j < e
    · have hb : j + e * i < n * e := by omega
      have hd : (j + e * i) / e = i := by
        rw [Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt hje, Nat.zero_add]
      have hm : (j + e * i) % e = j := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hje]
      rw [hd, hm]
      simp [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, hj, hje, hb, BitVec.getLsbD,
        show j + e * i < 128 by omega]
      rw [show (18446744073709551616 : Nat) = 2 ^ 64 by rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_mod_two_pow]; simp [hj, hje]
    · simp [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, hje]
  · rename_i hi
    have : ¬ j + e * i < n * e := by
      have : n * e ≤ e * i := by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left e (by omega)
      omega
    simp [this]

/-- Upstream's lane read, `(v >>> i·e) &&& mask`, as a number. -/
theorem getSimdLane_toNat {e : Nat} (he : e < 128) (v : BitVec 128) (i : Nat) :
    (getSimdLane v e i).toNat = v.toNat / 2 ^ (i * e) % 2 ^ e := by
  unfold getSimdLane
  rw [BitVec.toNat_and, lmask_toNat he, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

theorem getSimdLane_laneN {e : Nat} (he : e ≤ 64) (v : BitVec 128) (i : Nat) :
    (getSimdLane v e i).toNat = (laneN v e i).toNat := by
  rw [getSimdLane_toNat (by omega), laneN, BitVec.toNat_ofNat, Nat.mul_comm i e]
  have : v.toNat / 2 ^ (e * i) % 2 ^ e < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos e)) (Nat.pow_le_pow_right (by omega) he)
  rw [Nat.mod_eq_of_lt this]

theorem laneN_lt (v : BitVec 128) {e : Nat} (he : e ≤ 64) (i : Nat) : (laneN v e i).toNat < 2 ^ e := by
  rw [laneN, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos e))

end NoCompiler.A64.Rel
