import NoCompiler.Crc.Linear

/-
Reflected CRC-32 with polynomial `p`: CRC-32 (IEEE 802.3, `ieee = 0xEDB88320`, zlib and
Info-ZIP) and CRC-32C (`castagnoli = 0x82F63B78`), as table-driven C code computes them.

* `stepP p` is one bit of the reflected shift register; `crcByteP p c b` feeds one byte.
  `step`, `crcByte`, `crcBytes` are the IEEE instances.
* `tab i` is entry `i` of the 256-entry table: exactly what Info-ZIP's `make_crc_table`
  (crc32.c) and zlib store (`c = c & 1 ? 0xedb88320 ^ (c >> 1) : c >> 1`, eight times).
* `crcByte_table`: the table-driven update `tab[(c ^ b) & 0xff] ^ (c >> 8)` is `crcByte c b`.

The crc32 of a buffer is `~~~ crcBytes (~~~ c) bytes` (the pre- and post-inversion of the C
code). Proofs are by GF(2)-linearity and a basis check in the kernel (`Crc/Linear.lean`).
-/
namespace NoCompiler.Crc

/-- The reflected CRC-32 (IEEE 802.3) polynomial. -/
def ieee : BitVec 32 := 0xEDB88320#32
/-- The reflected CRC-32C (Castagnoli) polynomial. -/
def castagnoli : BitVec 32 := 0x82F63B78#32

/-- One bit of the reflected shift register with polynomial `p`. -/
def stepP (p c : BitVec 32) : BitVec 32 :=
  if c.getLsbD 0 then (c >>> 1) ^^^ p else c >>> 1

/-- Eight bits: the table entry function. -/
def step8P (p c : BitVec 32) : BitVec 32 :=
  stepP p (stepP p (stepP p (stepP p (stepP p (stepP p (stepP p (stepP p c)))))))

/-- Feed one byte into the (inverted) CRC register. -/
def crcByteP (p c : BitVec 32) (b : BitVec 8) : BitVec 32 := step8P p (c ^^^ b.setWidth 32)

abbrev step := stepP ieee
abbrev step8 := step8P ieee
abbrev crcByte := crcByteP ieee

/-- Entry `i` of the CRC-32 table (`make_crc_table`). -/
def tab (i : Nat) : BitVec 32 := step8 (BitVec.ofNat 32 i)

/-- Feed a byte list, first byte first. -/
def crcBytes (c : BitVec 32) (bs : List (BitVec 8)) : BitVec 32 := bs.foldl crcByte c

/-- Feed the low `k` bytes of `v`, least significant first (a little-endian load of `k`
    bytes from memory is `v`). -/
def crcLE (p : BitVec 32) : Nat → BitVec 32 → BitVec 64 → BitVec 32
  | 0, c, _ => c
  | k + 1, c, v => crcLE p k (crcByteP p c (v.setWidth 8)) (v >>> 8)

@[simp] theorem crcBytes_nil (c : BitVec 32) : crcBytes c [] = c := rfl

@[simp] theorem crcBytes_cons (c : BitVec 32) (b : BitVec 8) (bs : List (BitVec 8)) :
    crcBytes c (b :: bs) = crcBytes (crcByte c b) bs := rfl

theorem crcBytes_append (c : BitVec 32) (xs ys : List (BitVec 8)) :
    crcBytes c (xs ++ ys) = crcBytes (crcBytes c xs) ys := by
  simp [crcBytes, List.foldl_append]

theorem linear_stepP (p : BitVec 32) : Linear (stepP p) := by
  have := linear_condXor 0 p (fun c : BitVec 32 => c >>> 1) (linear_ushiftRight 1)
  intro x y; exact this x y

theorem linear_step8P (p : BitVec 32) : Linear (step8P p) := by
  have h := linear_stepP p
  intro x y
  simp only [step8P, h _ _]

theorem linear_step8 : Linear step8 := linear_step8P ieee

/-- `crcByteP` is linear in the register and the byte together. -/
theorem crcByteP_xor (p c₁ c₂ : BitVec 32) (b₁ b₂ : BitVec 8) :
    crcByteP p (c₁ ^^^ c₂) (b₁ ^^^ b₂) = crcByteP p c₁ b₁ ^^^ crcByteP p c₂ b₂ := by
  simp only [crcByteP, BitVec.setWidth_xor]
  rw [← linear_step8P p]
  congr 1
  ac_rfl

/-- `crcLE` is linear in the register and the value together. -/
theorem crcLE_xor (p : BitVec 32) :
    ∀ (k : Nat) (c₁ c₂ : BitVec 32) (v₁ v₂ : BitVec 64),
      crcLE p k (c₁ ^^^ c₂) (v₁ ^^^ v₂) = crcLE p k c₁ v₁ ^^^ crcLE p k c₂ v₂
  | 0, _, _, _, _ => rfl
  | k + 1, c₁, c₂, v₁, v₂ => by
    simp only [crcLE, BitVec.setWidth_xor, crcByteP_xor, BitVec.ushiftRight_xor_distrib]
    exact crcLE_xor p k _ _ _ _

/-- `crcLE` on `k` bytes is `crcBytes` on the list of those bytes. -/
theorem crcLE_ieee (k : Nat) (c : BitVec 32) (v : BitVec 64) :
    crcLE ieee k c v = crcBytes c ((List.range k).map fun i => (v >>> (8 * i)).setWidth 8) := by
  induction k generalizing c v with
  | zero => rfl
  | succ k ih =>
    rw [crcLE, ih, List.range_succ_eq_map, List.map_cons, List.map_map, crcBytes_cons]
    congr 2
    funext i
    simp only [Function.comp_apply, ← BitVec.shiftRight_add]
    congr 2
    omega

/-- The 256 entries as stored by `make_crc_table`; the first ones are the familiar constants. -/
example : tab 1 = 0x77073096#32 ∧ tab 255 = 0x2D02EF8D#32 := by decide

/-- A byte of input enters only the low 8 bits; the rest of the register is shifted out by
    eight steps without feedback. Both sides are linear in `x`. -/
theorem step8_split (x : BitVec 32) : step8 x = step8 (x &&& 0xFF#32) ^^^ (x >>> 8) := by
  refine Linear.ext (f := step8) (g := fun x => step8 (x &&& 0xFF#32) ^^^ (x >>> 8))
    linear_step8 ((linear_step8.comp (linear_and _)).xor (linear_ushiftRight 8)) ?_ x
  decide

/-- The table-driven update of the C code is `crcByte`. The index is masked to a byte, so
    `tab` is only read at `0..255`. -/
theorem crcByte_table (c : BitVec 32) (b : BitVec 8) :
    tab ((c ^^^ b.setWidth 32) &&& 0xFF#32).toNat ^^^ (c >>> 8) = crcByte c b := by
  have hb : (b.setWidth 32) >>> 8 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    rcases Nat.lt_or_ge (8 + i) 8 with h | h
    · omega
    · simp
  have hc : c >>> 8 = (c ^^^ b.setWidth 32) >>> 8 := by
    rw [BitVec.ushiftRight_xor_distrib, hb, BitVec.xor_zero]
  show _ = step8 (c ^^^ b.setWidth 32)
  rw [step8_split (c ^^^ b.setWidth 32), tab, BitVec.ofNat_toNat, BitVec.setWidth_eq, hc]

/-- The table index is below 256. -/
theorem table_index_lt (x : BitVec 32) : (x &&& 0xFF#32).toNat < 256 := by
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

end NoCompiler.Crc
