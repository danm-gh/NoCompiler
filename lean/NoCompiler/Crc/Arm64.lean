import NoCompiler.Crc.Basic
import Arm64.Trusted.ISA.Eval

/-
The AArch64 `CRC32{B,H,W,X}` and `CRC32C{B,H,W,X}` instructions, as upstream's evaluator
defines them (`Arm64.evalCrc32`, the ASL `Poly32Mod2` over bit-reversed operands), are the
byte-at-a-time reflected CRC of `Crc/Basic.lean`:

  `evalCrc32 c sz acc v = crcLE (if c then castagnoli else ieee) sz.bytes acc v`

so `crc32x w, w, x` feeds the 8 bytes of `x`, least significant first, which is what eight
table lookups of the C loop do (`crcByte_table`).

Proof: upstream's loops (`reverseBits`, `poly32Mod2`) are `Std.Range` loops (well-founded
recursion, which the kernel does not evaluate); they are first rewritten into list folds.
Both sides are GF(2)-linear in `(acc, v)` together, so by `Linear.ext` they are equal once
they agree on the 96 basis vectors, which the kernel evaluates (`decide`).
-/
namespace NoCompiler.Crc

open Arm64

theorem forIn_id_ite {α β : Type} (l : List α) (init : β) (p : α → β → Bool) (f g : α → β → β) :
    (forIn (m := Id) l init (fun a b =>
      if p a b = true then pure (ForInStep.yield (f a b)) else pure (ForInStep.yield (g a b)))).run =
    l.foldl (fun b a => if p a b = true then f a b else g a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    split <;> exact ih _

/-! ### Upstream's loops as folds -/

/-- `poly32Mod2` as a list fold. -/
def polyF (n : Nat) (data : BitVec 96) (poly : BitVec 32) : BitVec 32 :=
  ((List.range' 0 (n - 32)).foldl
    (fun d j => if d.getLsbD (n - 1 - j) then d ^^^ (poly.zeroExtend 96 <<< (n - 1 - j - 32)) else d)
    data).truncate 32

theorem poly32Mod2_eq (n : Nat) (data : BitVec 96) (poly : BitVec 32) :
    poly32Mod2 n data poly = polyF n data poly := by
  simp [poly32Mod2, polyF, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  exact congrArg (BitVec.setWidth 32)
    (forIn_id_ite _ _ (fun j (d : BitVec 96) => d.getLsbD (n - 1 - j)) _ (fun _ d => d))

/-- `reverseBits` as a list fold. -/
def revF {n : Nat} (bv : BitVec n) : BitVec n :=
  (List.range' 0 n).foldl (fun acc i => if bv.getLsbD i then acc ||| 1#n <<< (n - 1 - i) else acc) 0

theorem reverseBits_eq {n : Nat} (bv : BitVec n) : reverseBits bv = revF bv := by
  simp [reverseBits, revF, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  exact forIn_id_ite _ _ (fun i _ => bv.getLsbD i) _ (fun _ d => d)

theorem getLsbD_revF_aux {n : Nat} (bv : BitVec n) (j : Nat) (hj : j < n) :
    ∀ (k s : Nat) (acc : BitVec n), s + k ≤ n →
    ((List.range' s k).foldl
        (fun acc i => if bv.getLsbD i then acc ||| 1#n <<< (n - 1 - i) else acc) acc).getLsbD j =
      (acc.getLsbD j ||
        (decide (s ≤ n - 1 - j) && decide (n - 1 - j < s + k) && bv.getLsbD (n - 1 - j)))
  | 0, s, acc, _ => by simp; omega
  | k + 1, s, acc, h => by
    rw [List.range'_succ, List.foldl_cons, getLsbD_revF_aux bv j hj k (s + 1) _ (by omega)]
    by_cases hs : s = n - 1 - j
    · subst hs
      have : n - 1 - (n - 1 - j) = j := by omega
      cases hb : bv.getLsbD (n - 1 - j) <;> simp [this, hj]
    · have h1 : decide (s + 1 ≤ n - 1 - j) = decide (s ≤ n - 1 - j) := by
        apply decide_eq_decide.mpr; omega
      have h2 : s + 1 + k = s + (k + 1) := by omega
      have h3 : (1#n <<< (n - 1 - s)).getLsbD j = false := by
        simp [BitVec.getLsbD_shiftLeft]; omega
      split <;> simp [h1, h2, h3]

/-- `reverseBits` moves bit `n - 1 - j` to bit `j`. -/
theorem getLsbD_revF {n : Nat} (bv : BitVec n) (j : Nat) (hj : j < n) :
    (revF bv).getLsbD j = bv.getLsbD (n - 1 - j) := by
  rw [revF, getLsbD_revF_aux bv j hj n 0 0 (by omega)]
  simp
  omega

theorem linear_revF {n : Nat} : Linear (revF (n := n)) := by
  intro x y
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_xor, getLsbD_revF _ j hj]

theorem linear_polyF (n : Nat) (poly : BitVec 32) : Linear (fun d => polyF n d poly) := by
  have := (Linear.foldl (fun j (d : BitVec 96) =>
      if d.getLsbD (n - 1 - j) then d ^^^ (poly.zeroExtend 96 <<< (n - 1 - j - 32)) else d)
    (fun j => linear_condXor (n - 1 - j) _ (fun d => d) linear_id) (List.range' 0 (n - 32)))
  exact (linear_setWidth 32).comp this

theorem polyF_xor (n : Nat) (poly : BitVec 32) (x y : BitVec 96) :
    polyF n (x ^^^ y) poly = polyF n x poly ^^^ polyF n y poly := linear_polyF n poly x y

theorem revF_xor {n : Nat} (x y : BitVec n) : revF (x ^^^ y) = revF x ^^^ revF y :=
  linear_revF x y

theorem xor_swap4 {n : Nat} (a b c d : BitVec n) : a ^^^ b ^^^ (c ^^^ d) = a ^^^ c ^^^ (b ^^^ d) := by
  ac_rfl

/-- `evalCrc32` with the folds in place of upstream's loops. -/
def evalF (c : Bool) (sz : MemWidth) (acc : BitVec 32) (val : BitVec 64) : BitVec 32 :=
  let size := sz.bytes * 8
  let poly : BitVec 32 := if c then 0x1EDC6F41#32 else 0x04C11DB7#32
  let tempacc : BitVec 96 := ((revF acc).zeroExtend 96) <<< size
  let revVal : BitVec 64 := (revF val) >>> (64 - size)
  let tempval : BitVec 96 := (revVal.zeroExtend 96) <<< 32
  revF (polyF (size + 32) (tempacc ^^^ tempval) poly)

theorem evalCrc32_eq (c : Bool) (sz : MemWidth) (acc : BitVec 32) (val : BitVec 64) :
    evalCrc32 c sz acc val = evalF c sz acc val := by
  simp only [evalCrc32, evalF, reverseBits_eq, poly32Mod2_eq]

/-- `evalF` is linear in the accumulator and the value together. -/
theorem evalF_xor (c : Bool) (sz : MemWidth) (a₁ a₂ : BitVec 32) (v₁ v₂ : BitVec 64) :
    evalF c sz (a₁ ^^^ a₂) (v₁ ^^^ v₂) = evalF c sz a₁ v₁ ^^^ evalF c sz a₂ v₂ := by
  unfold evalF
  dsimp only
  simp only [BitVec.zeroExtend_eq_setWidth]
  rw [revF_xor a₁ a₂, revF_xor v₁ v₂, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor,
    BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib, BitVec.shiftLeft_xor_distrib,
    ← revF_xor, ← polyF_xor, xor_swap4]

/-! ### Packing `(acc, v)` into one vector -/

/-- The accumulator and value packed as `v ++ acc`. -/
def pack (z : BitVec 96) : BitVec 32 × BitVec 64 := (z.setWidth 32, (z >>> 32).setWidth 64)

theorem pack_append (acc : BitVec 32) (v : BitVec 64) : pack (v ++ acc) = (acc, v) := by
  simp only [pack, Prod.mk.injEq]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    simp [hi]

theorem pack_xor (x y : BitVec 96) :
    pack (x ^^^ y) = ((pack x).1 ^^^ (pack y).1, (pack x).2 ^^^ (pack y).2) := by
  simp [pack, BitVec.setWidth_xor, BitVec.ushiftRight_xor_distrib]

/-- The instruction and the byte-wise CRC agree on the 96 basis vectors (kernel evaluation). -/
theorem evalF_basis (c : Bool) (sz : MemWidth) :
    ∀ i, i < 96 → evalF c sz (pack (BitVec.twoPow 96 i)).1 (pack (BitVec.twoPow 96 i)).2 =
      crcLE (if c then castagnoli else ieee) sz.bytes
        (pack (BitVec.twoPow 96 i)).1 (pack (BitVec.twoPow 96 i)).2 := by
  cases c <;> cases sz <;> decide +kernel

/-- **The AArch64 CRC32 instructions are the byte-wise reflected CRC.** `CRC32{B,H,W,X}`
    (`c = false`) feed the low 1, 2, 4, 8 bytes of `v` into the IEEE CRC register `acc`,
    least significant byte first; `CRC32C*` (`c = true`) do the same with CRC-32C. -/
theorem evalCrc32_eq_crcLE (c : Bool) (sz : MemWidth) (acc : BitVec 32) (v : BitVec 64) :
    evalCrc32 c sz acc v = crcLE (if c then castagnoli else ieee) sz.bytes acc v := by
  rw [evalCrc32_eq]
  have h := Linear.ext
    (f := fun z => evalF c sz (pack z).1 (pack z).2)
    (g := fun z => crcLE (if c then castagnoli else ieee) sz.bytes (pack z).1 (pack z).2)
    (fun x y => by simp only [pack_xor, evalF_xor])
    (fun x y => by simp only [pack_xor, crcLE_xor])
    (evalF_basis c sz) (v ++ acc)
  simpa only [pack_append] using h

/-- `CRC32X` (the instruction of the rewritten unzip loop): eight table steps of the C code. -/
theorem crc32x_eq (acc : BitVec 32) (v : BitVec 64) :
    evalCrc32 false .X64 acc v =
      crcBytes acc ((List.range 8).map fun i => (v >>> (8 * i)).setWidth 8) := by
  rw [evalCrc32_eq_crcLE, ← crcLE_ieee]
  rfl

/-- `CRC32B`: one table step of the C code. -/
theorem crc32b_eq (acc : BitVec 32) (v : BitVec 64) :
    evalCrc32 false .B8 acc v = crcByte acc (v.setWidth 8) := by
  rw [evalCrc32_eq_crcLE]
  rfl

end NoCompiler.Crc
