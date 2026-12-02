import NoCompiler.A64.Rel.SoundVecAcross
import NoCompiler.A64.Rel.SoundVecMem

/-!
Moves between general and vector registers: `fmov` of a w, x or the upper half of a vector
register in either direction (`fmovGprVec`).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

theorem laneN_64_0 (V : BitVec 128) : laneN V 64 0 = V.truncate 64 := by
  apply BitVec.eq_of_toNat_eq; simp [laneN, BitVec.toNat_setWidth]

theorem laneN_64_1 (V : BitVec 128) : laneN V 64 1 = V.extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq; simp [laneN, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem laneN_32_0 (V : BitVec 128) : laneN V 32 0 = (V.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [laneN, BitVec.toNat_setWidth]

theorem laneN_zext64 (x : Word) (i : Nat) :
    laneN (x.zeroExtend 128) 64 i = if i = 0 then x else 0 := by
  have hx := x.isLt
  split
  · rename_i h; subst h; apply BitVec.eq_of_toNat_eq; simp [laneN, Nat.mod_eq_of_lt hx]
  · rename_i h
    apply BitVec.eq_of_toNat_eq
    simp only [laneN, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_zero]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp

theorem laneN_zext32 (x : Word) (i : Nat) :
    laneN ((x.truncate 32).zeroExtend 128) 32 i = if i = 0 then BitVec.ofNat 64 (x.toNat % 2 ^ 32) else 0 := by
  have hx : x.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  split
  · rename_i h; subst h; apply BitVec.eq_of_toNat_eq; simp [laneN, BitVec.toNat_setWidth]
  · rename_i h
    apply BitVec.eq_of_toNat_eq
    simp only [laneN, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_zero]
    rw [Nat.mod_eq_of_lt (show x.toNat % 2 ^ 32 < 2 ^ 128 by omega),
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp

theorem laneN_app64 (hi lo : Word) (i : Nat) (hi2 : i < 2) :
    laneN (hi ++ lo) 64 i = if i = 0 then lo else hi := by
  have := hi.isLt; have := lo.isLt
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [laneN, toNat_app]; simp; omega
  · rw [laneN, toNat_app]; simp
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by assumption)]
    simp; omega

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

end

end NoCompiler.A64.Rel
