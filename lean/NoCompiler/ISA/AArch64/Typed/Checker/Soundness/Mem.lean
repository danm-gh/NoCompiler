import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Values

/-!
Bytes of upstream's memory: a byte write changes only its byte, and an 8-byte write reads back
as the word written (little-endian). What the stack slots of `Holds` need.
-/
namespace NoCompiler.A64
open Arm64

theorem read8_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Memory.read8 Memory.write8
  by_cases h : b = a <;> simp [h]

theorem cat8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  repeat' split
  all_goals (rw [← BitVec.getLsbD_eq_getElem]; congr 1; omega)

theorem add_ofNat_ne (a : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (h : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have ha := a.isLt
  omega

/-- A store's bytes miss `b`: `b` reads as before. -/
theorem read8_writeSized (m : Memory) (sz : MemWidth) (ea v b : Word)
    (h : ∀ j < sz.bytes, b ≠ ea + BitVec.ofNat 64 j) : (m.writeSized sz ea v).read8 b = m.read8 b := by
  have h0 := h 0 (by cases sz <;> decide)
  cases sz
  · simp [Memory.writeSized, read8_write8, show b ≠ ea by simpa using h0]
  · have h1 := h 1 (by decide)
    simp only [Memory.writeSized, Memory.write16, read8_write8]
    simp_all
  · have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
    simp only [Memory.writeSized, Memory.write32, read8_write8]
    simp_all
  · have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
    have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide)
    have h7 := h 7 (by decide)
    simp only [Memory.writeSized, Memory.write64, read8_write8]
    simp_all

theorem read64_congr {m m' : Memory} {a : Word}
    (h : ∀ i < 8, m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    m'.read64 a = m.read64 a := by
  simp only [Memory.read64]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- The word an 8-byte store wrote reads back. -/
theorem read64_write64 (m : Memory) (a v : Word) : (m.write64 a v).read64 a = v := by
  have ne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j :=
    fun i j hi hj h => add_ofNat_ne a (by omega) (by omega) h
  have n01 := ne 0 1 (by decide) (by decide) (by decide)
  have n02 := ne 0 2 (by decide) (by decide) (by decide)
  have n03 := ne 0 3 (by decide) (by decide) (by decide)
  have n04 := ne 0 4 (by decide) (by decide) (by decide)
  have n05 := ne 0 5 (by decide) (by decide) (by decide)
  have n06 := ne 0 6 (by decide) (by decide) (by decide)
  have n07 := ne 0 7 (by decide) (by decide) (by decide)
  have n12 := ne 1 2 (by decide) (by decide) (by decide)
  have n13 := ne 1 3 (by decide) (by decide) (by decide)
  have n14 := ne 1 4 (by decide) (by decide) (by decide)
  have n15 := ne 1 5 (by decide) (by decide) (by decide)
  have n16 := ne 1 6 (by decide) (by decide) (by decide)
  have n17 := ne 1 7 (by decide) (by decide) (by decide)
  have n23 := ne 2 3 (by decide) (by decide) (by decide)
  have n24 := ne 2 4 (by decide) (by decide) (by decide)
  have n25 := ne 2 5 (by decide) (by decide) (by decide)
  have n26 := ne 2 6 (by decide) (by decide) (by decide)
  have n27 := ne 2 7 (by decide) (by decide) (by decide)
  have n34 := ne 3 4 (by decide) (by decide) (by decide)
  have n35 := ne 3 5 (by decide) (by decide) (by decide)
  have n36 := ne 3 6 (by decide) (by decide) (by decide)
  have n37 := ne 3 7 (by decide) (by decide) (by decide)
  have n45 := ne 4 5 (by decide) (by decide) (by decide)
  have n46 := ne 4 6 (by decide) (by decide) (by decide)
  have n47 := ne 4 7 (by decide) (by decide) (by decide)
  have n56 := ne 5 6 (by decide) (by decide) (by decide)
  have n57 := ne 5 7 (by decide) (by decide) (by decide)
  have n67 := ne 6 7 (by decide) (by decide) (by decide)
  simp only [Memory.read64, Memory.write64, read8_write8, n01, n02, n03, n04, n05, n06, n07,
    n12, n13, n14, n15, n16, n17, n23, n24, n25, n26, n27, n34, n35, n36, n37, n45, n46, n47,
    n56, n57, n67, n01.symm, n02.symm, n03.symm, n04.symm, n05.symm, n06.symm, n07.symm,
    n12.symm, n13.symm, n14.symm, n15.symm, n16.symm, n17.symm, n23.symm, n24.symm, n25.symm,
    n26.symm, n27.symm, n34.symm, n35.symm, n36.symm, n37.symm, n45.symm, n46.symm, n47.symm,
    n56.symm, n57.symm, n67.symm, ↓reduceIte]
  exact cat8 v

theorem read32_congr {m m' : Memory} {a : Word}
    (h : ∀ i < 4, m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    m'.read32 a = m.read32 a := by
  simp only [Memory.read32]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem cat4 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  repeat' split
  all_goals (rw [← BitVec.getLsbD_eq_getElem]; congr 1; omega)

/-- The word a 4-byte store wrote reads back. -/
theorem read32_write32 (m : Memory) (a : Word) (v : BitVec 32) : (m.write32 a v).read32 a = v := by
  have ne : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j :=
    fun i j hi hj h => add_ofNat_ne a (by omega) (by omega) h
  have n01 := ne 0 1 (by decide) (by decide) (by decide)
  have n02 := ne 0 2 (by decide) (by decide) (by decide)
  have n03 := ne 0 3 (by decide) (by decide) (by decide)
  have n12 := ne 1 2 (by decide) (by decide) (by decide)
  have n13 := ne 1 3 (by decide) (by decide) (by decide)
  have n23 := ne 2 3 (by decide) (by decide) (by decide)
  simp only [Memory.read32, Memory.write32, read8_write8, n01, n02, n03, n12, n13, n23,
    n01.symm, n02.symm, n03.symm, n12.symm, n13.symm, n23.symm, ↓reduceIte]
  exact cat4 v

end NoCompiler.A64
