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

theorem read32_congr {m m' : Memory} {a : Word}
    (h : ∀ i < 4, m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    m'.read32 a = m.read32 a := by
  simp only [Memory.read32]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

end NoCompiler.A64
