import NoCompiler.Crc.Arm64
import NoCompiler.ISA.AArch64.Machine

/-!
The data facts that relate the two loops: one table step of the original is `crcByte`, given the
table (`TableOk`); a 64-bit load is its eight bytes; eight readable bytes are one readable
doubleword.
-/
namespace NoCompiler.Unzip

open Arm64 NoCompiler.Crc

/-- **The original's table**: the low word of entry `i` (8 bytes each, from `x0`) is `tab i`
    (the reflected IEEE table). An obligation on the original program (zlib's `crc_table`, which
    `get_crc_table` returns), not on the candidate, which does not read it. -/
def TableOk (m : Memory) (x0 : BitVec 64) : Prop :=
  ∀ i, i < 256 → (m.read64 (x0 + BitVec.ofNat 64 (8 * i))).setWidth 32 = tab i

theorem idx_eq (c : BitVec 32) (b : BitVec 8) :
    (((b.setWidth 64).setWidth 32 ^^^ c).setWidth 64 &&& 255#64) =
      ((c ^^^ b.setWidth 32) &&& 0xFF#32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_and, Bool.xor_comm]

theorem shl3 (v : BitVec 64) : v <<< 3 = BitVec.ofNat 64 (8 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- **One byte of the original's loop** (`eor; and #0xff; ldr [x0, x9, lsl #3]; eor .., lsr #8`)
    is `crcByte` of the low word of `x8`. -/
theorem byte_step {m : Memory} {x0 : BitVec 64} (tok : TableOk m x0) (x8 : BitVec 64)
    (b : BitVec 8) :
    ((m.read64 (x0 + extendVal .W64
        ((((b.setWidth 64).setWidth 32 ^^^ x8.setWidth 32).setWidth 64) &&& 255#64) .UXTX 3)).setWidth 32
      ^^^ (x8.setWidth 32 >>> 8)).setWidth 64 =
      (crcByte (x8.setWidth 32) b).setWidth 64 := by
  rw [idx_eq]
  simp only [extendVal, shl3]
  have hlt : (((x8.setWidth 32 ^^^ b.setWidth 32) &&& 0xFF#32).setWidth 64).toNat < 256 := by
    simp [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [tok _ hlt, ← crcByte_table, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]

@[simp] theorem sw_sw (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

@[simp] theorem sw_sw8 (x : BitVec 8) : (x.setWidth 64).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

/-- A 64-bit load is its eight bytes, least significant first. -/
theorem read64_bytes (m : Memory) (a : BitVec 64) :
    (List.range 8).map (fun i => (m.read64 a >>> (8 * i)).setWidth 8) =
      [m.read8 a, m.read8 (a + 1#64), m.read8 (a + 2#64), m.read8 (a + 3#64), m.read8 (a + 4#64),
        m.read8 (a + 5#64), m.read8 (a + 6#64), m.read8 (a + 7#64)] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.cons.injEq, and_true, Memory.read64]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true,
      Bool.true_and]
    repeat rw [BitVec.getLsbD_append]
    simp only [BitVec.add_zero]
    repeat' split
    all_goals first | omega | (congr 1; omega)

/-- Eight readable bytes are a readable doubleword. -/
theorem canRead8 {m : Memory} {a : BitVec 64} (h0 : m.canRead (a + 0#64) 1 = true)
    (h1 : m.canRead (a + 1#64) 1 = true) (h2 : m.canRead (a + 2#64) 1 = true)
    (h3 : m.canRead (a + 3#64) 1 = true) (h4 : m.canRead (a + 4#64) 1 = true)
    (h5 : m.canRead (a + 5#64) 1 = true) (h6 : m.canRead (a + 6#64) 1 = true)
    (h7 : m.canRead (a + 7#64) 1 = true) : m.canRead a 8 = true := by
  simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Bool.and_true,
    Bool.and_eq_true, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at *
  simp_all

end NoCompiler.Unzip
