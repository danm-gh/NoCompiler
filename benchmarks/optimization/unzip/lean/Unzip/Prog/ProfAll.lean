import Unzip.Prog.Prof

/-! The profile check of `Prof.lean`, over the whole domain in ten ranges (kernel). -/
namespace NoCompiler.Unzip.Prog

theorem prof0 : profRange 0 2534 = true := by decide +kernel
theorem prof1 : profRange 2534 2534 = true := by decide +kernel
theorem prof2 : profRange 5068 2534 = true := by decide +kernel
theorem prof3 : profRange 7602 2534 = true := by decide +kernel
theorem prof4 : profRange 10136 2534 = true := by decide +kernel
theorem prof5 : profRange 12670 2534 = true := by decide +kernel
theorem prof6 : profRange 15204 2534 = true := by decide +kernel
theorem prof7 : profRange 17738 2534 = true := by decide +kernel
theorem prof8 : profRange 20272 2534 = true := by decide +kernel
theorem prof9 : profRange 22806 2529 = true := by decide +kernel

/-- **Every aligned pc of `.text` holds an instruction of the profile** (in the original). -/
theorem prof_text {p : Word} (ht : inText p = true) (ha : p.toNat % 4 = 0) :
    ∃ i, cWL p = some i ∧ profOk i = true := by
  obtain ⟨k, hk, rfl⟩ := domPc_of ht ha
  by_cases h0 : k < 2534
  · exact profRange_spec prof0 (by omega) h0
  by_cases h1 : k < 5068
  · exact profRange_spec prof1 (by omega) h1
  by_cases h2 : k < 7602
  · exact profRange_spec prof2 (by omega) h2
  by_cases h3 : k < 10136
  · exact profRange_spec prof3 (by omega) h3
  by_cases h4 : k < 12670
  · exact profRange_spec prof4 (by omega) h4
  by_cases h5 : k < 15204
  · exact profRange_spec prof5 (by omega) h5
  by_cases h6 : k < 17738
  · exact profRange_spec prof6 (by omega) h6
  by_cases h7 : k < 20272
  · exact profRange_spec prof7 (by omega) h7
  by_cases h8 : k < 22806
  · exact profRange_spec prof8 (by omega) h8
  exact profRange_spec prof9 (by omega) (by omega)

end NoCompiler.Unzip.Prog
