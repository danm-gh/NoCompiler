import NoCompiler.ISA.AArch64.Lower.VectorProjection

namespace NoCompiler.A64.Lower

theorem across_result (s : Arm64.State) (hs : s.status = .Running)
    (q u : Bool) (size : BitVec 2) (opc : BitVec 5) (rn rd : Arm64.VReg) :
    let i := Arm64.Instr.simdAcrossLanes q u size opc rn rd
    let out := A64.exec i (vectorInput s)
    A64.exec i s =
      if out.status = .Running then (vectorResult s out).advancePC else vectorResult s out := by
  simp only [A64.exec, Arm64.execInstWithSvc, Arm64.State.readVReg128]
  by_cases hmax : (u && opc == 0b01010#5 && !(size == 0b10#2 && !q) && size != 0b11#2) = true
  · simp only [hmax, ↓reduceIte]
    exact vector_write s hs rd _
  simp only [hmax, Bool.false_eq_true, ↓reduceIte]
  by_cases hfp : (opc == 0b01100#5 || opc == 0b11100#5 || opc == 0b01111#5 || opc == 0b11111#5) = true
  · simp only [hfp, ↓reduceIte, vectorResult, exception_not_running] <;> rfl
  simp only [hfp, Bool.false_eq_true, ↓reduceIte]
  by_cases hb : ((size == 0b10#2 && !q) || size == 0b11#2) = true
  · simp only [hb, ↓reduceIte, vectorResult, exception_not_running] <;> rfl
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  by_cases ha : (opc == 0b00011#5 || (!u && opc == 0b11011#5)) = true
  · simp only [ha, ↓reduceIte]
    exact vector_write s hs rd _
  simp only [ha, Bool.false_eq_true, ↓reduceIte]
  by_cases hl : (opc == 0b01010#5 || opc == 0b11010#5) = true
  · simp only [hl, ↓reduceIte]
    exact vector_write s hs rd _
  · simp only [hl, vectorResult] <;> rfl

end NoCompiler.A64.Lower
