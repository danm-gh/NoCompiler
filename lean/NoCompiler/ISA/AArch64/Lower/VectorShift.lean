import NoCompiler.ISA.AArch64.Lower.VectorProjection

namespace NoCompiler.A64.Lower

theorem immediate_shift_result (s : Arm64.State) (hs : s.status = .Running)
    (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5) (rn rd : Arm64.VReg) :
    let i := Arm64.Instr.simdImmShift q op immh immb opc rn rd
    let out := A64.exec i (vectorInput s)
    A64.exec i s =
      if out.status = .Running then (vectorResult s out).advancePC else vectorResult s out := by
  simp only [A64.exec, Arm64.execInstWithSvc, Arm64.State.readVReg128]
  by_cases hz : (immh == 0#4) = true
  · simp only [hz, ↓reduceIte]
    by_cases hb : opc.getLsbD 0 = true
    · simp only [hb, ↓reduceIte]
      exact vector_apply s hs rd _
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    let cm := opc.extractLsb' 1 4
    by_cases h0 : (!op && cm == 0b1110#4) = true
    · simp only [cm] at h0
      simp only [h0, ↓reduceIte]
      exact vector_write s hs rd _
    simp only [cm] at h0
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (op && cm == 0b1110#4) = true
    · simp only [cm] at h1
      simp only [h1, ↓reduceIte]
      exact vector_write s hs rd _
    simp only [cm] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!op && (cm &&& 0b1001#4) == 0b0000#4) = true
    · simp only [cm] at h2
      simp only [h2, ↓reduceIte]
      exact vector_write s hs rd _
    simp only [cm] at h2
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : (!op && (cm &&& 0b1101#4) == 0b1000#4) = true
    · simp only [cm] at h3
      simp only [h3, ↓reduceIte]
      exact vector_write s hs rd _
    · simp only [cm] at h3
      simp only [h3, Bool.false_eq_true, ↓reduceIte]
      exact vector_apply s hs rd _
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : (!op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)) = true
    · simp only [h0, ↓reduceIte]
      exact vector_write s hs rd _
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (op && opc == 0b10100#5 && !immh.getLsbD 3) = true
    · simp only [h1, ↓reduceIte]
      exact vector_write s hs rd _
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q)) = true
    · simp only [h2, ↓reduceIte]
      exact vector_write s hs rd _
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : (op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q)) = true
    · simp only [h3, ↓reduceIte]
      exact vector_write s hs rd _
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      exact vector_apply_sat s hs rd _ _

end NoCompiler.A64.Lower
