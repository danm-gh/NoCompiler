import NoCompiler.ISA.AArch64.Lower.VectorProjection

namespace NoCompiler.A64.Lower

theorem three_same_result (s : Arm64.State) (hs : s.status = .Running)
    (q u : Bool) (size : BitVec 2) (rm : Arm64.VReg) (opc : BitVec 5) (rn rd : Arm64.VReg) :
    let i := Arm64.Instr.simdThreeSame q u size rm opc rn rd
    let out := A64.exec i (vectorInput s)
    A64.exec i s =
      if out.status = .Running then (vectorResult s out).advancePC else vectorResult s out := by
  simp only [A64.exec, Arm64.execInstWithSvc, Arm64.State.readVReg128]
  by_cases hbit : (opc == 0b00011#5) = true
  · simp only [hbit, ↓reduceIte]
    have hsz : size = 0#2 ∨ size = 1#2 ∨ size = 2#2 ∨ size = 3#2 := by bv_omega
    rcases hsz with rfl | rfl | rfl | rfl <;> cases u <;>
      first | exact vector_write s hs rd _ | exact vector_apply_sat s hs rd _ _
  simp only [hbit, Bool.false_eq_true, ↓reduceIte]
  by_cases hbad : (size == 0b11#2 && !q) = true
  · simp only [hbad, ↓reduceIte]
    exact vector_apply_sat s hs rd _ _
  simp only [hbad, Bool.false_eq_true, ↓reduceIte]
  by_cases ha : (opc == 0b10000#5) = true
  · simp only [ha, ↓reduceIte]
    exact vector_write s hs rd _
  simp only [ha, Bool.false_eq_true, ↓reduceIte]
  by_cases he : (opc == 0b10001#5) = true
  · simp only [he, ↓reduceIte]
    exact vector_write s hs rd _
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  by_cases hge : (opc == 0b00111#5) = true
  · simp only [hge, ↓reduceIte]
    exact vector_write s hs rd _
  simp only [hge, Bool.false_eq_true, ↓reduceIte]
  by_cases hgt : (opc == 0b00110#5) = true
  · simp only [hgt, ↓reduceIte]
    exact vector_write s hs rd _
  simp only [hgt, Bool.false_eq_true, ↓reduceIte]
  by_cases hh : (opc == 0b01000#5) = true
  · simp only [hh, ↓reduceIte]
    exact vector_write s hs rd _
  simp only [hh, Bool.false_eq_true, ↓reduceIte]
  by_cases hp : (!u && opc == 0b10111#5) = true
  · simp only [hp, ↓reduceIte]
    exact vector_write s hs rd _
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    exact vector_apply_sat s hs rd _ _

end NoCompiler.A64.Lower
