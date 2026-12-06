import NoCompiler.ISA.AArch64.Machine
import NoCompiler.Typed.Checker.Bytes

/-!
Facts about upstream's evaluator in the terms of the relational checker (Rel/Term.lean's word
operations): the flags of an add or subtract as comparisons, and memory as bytes
(`Memory.readSized` is `loadVal`, `Memory.writeSized` is `writeLE`).
-/
namespace NoCompiler.A64.Rel
open Arm64

/-! ## Memory -/

theorem toNat_app {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

def view (m : Memory) : Word → Byte := fun a => m.read8 a

theorem one64' : (1 : Word) = 1#64 := rfl

theorem read8_write8' (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Memory.read8 Memory.write8
  by_cases h : b = a <;> simp [h]

theorem eq_add_iff (p a : Word) {k : Nat} (hk : k < 2 ^ 64) :
    p = a + BitVec.ofNat 64 k ↔ (p - a).toNat = k := by
  constructor
  · intro h; subst h
    have e : a + BitVec.ofNat 64 k - a = BitVec.ofNat 64 k := by bv_omega
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  · intro h
    have e : p - a = BitVec.ofNat 64 k := by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← e]; bv_omega

theorem read8_write8_add (m : Memory) (a : Word) (k : Nat) (hk : k < 2 ^ 64) (v : BitVec 8)
    (p : Word) : (m.write8 (a + BitVec.ofNat 64 k) v).read8 p =
      if (p - a).toNat = k then v else m.read8 p := by
  rw [read8_write8']; simp only [eq_add_iff p a hk]

theorem byte_of (v : Word) (i : Nat) (h : 8 * i + 8 ≤ 64) :
    v.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (v.toNat / 256 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_mul]

theorem view_writeSized (m : Memory) (sz : MemWidth) (a v : Word) :
    view (m.writeSized sz a v) = writeLE (view m) a v.toNat sz.bytes := by
  funext p
  rw [Typed.Bytes.writeLE_apply _ _ _ (by cases sz <;> decide)]
  have hd := (p - a).isLt
  generalize hd' : (p - a).toNat = d at *
  cases sz
  · simp only [view, Memory.writeSized, MemWidth.bytes]
    have := read8_write8_add m a 0 (by decide) (v.truncate 8) p
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, hd'] at this
    rw [this]
    by_cases h : d = 0
    · subst h; simp only [Nat.lt_one_iff, if_true]
      apply BitVec.eq_of_toNat_eq; simp
    · simp [h]
  all_goals
    simp only [view, Memory.writeSized, Memory.write16, Memory.write32, Memory.write64,
      read8_write8', MemWidth.bytes,
      eq_add_iff p a (show 0 < 2 ^ 64 by decide), eq_add_iff p a (show 1 < 2 ^ 64 by decide),
      eq_add_iff p a (show 2 < 2 ^ 64 by decide), eq_add_iff p a (show 3 < 2 ^ 64 by decide),
      eq_add_iff p a (show 4 < 2 ^ 64 by decide), eq_add_iff p a (show 5 < 2 ^ 64 by decide),
      eq_add_iff p a (show 6 < 2 ^ 64 by decide), eq_add_iff p a (show 7 < 2 ^ 64 by decide), hd']
    clear hd'
    repeat' split
    all_goals first | rfl | omega |
      (subst_vars; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; try omega)

theorem readLE_view1 (m : Memory) (a : Word) : readLE (view m) a 1 = (m.read8 a).toNat := by
  simp [readLE, view]

theorem readLE_view2 (m : Memory) (a : Word) : readLE (view m) a 2 = (m.read16 a).toNat := by
  simp only [Memory.read16, toNat_app, readLE, view, BitVec.add_assoc, one64']
  simp only [BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem readLE_view4 (m : Memory) (a : Word) : readLE (view m) a 4 = (m.read32 a).toNat := by
  simp only [Memory.read32, toNat_app, readLE, view, BitVec.add_assoc, one64']
  simp only [BitVec.reduceAdd, BitVec.add_zero]
  omega

theorem readLE_view8 (m : Memory) (a : Word) : readLE (view m) a 8 = (m.read64 a).toNat := by
  simp only [Memory.read64, toNat_app, readLE, view, BitVec.add_assoc, one64']
  simp only [BitVec.reduceAdd, BitVec.add_zero]
  omega

/-! ## Flags -/

theorem toInt_not64 (y : Word) : (~~~y).toInt = -y.toInt - 1 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond (x := y), BitVec.toNat_not]
  have := y.isLt
  split <;> split <;> omega

theorem toInt_not32 (y : BitVec 32) : (~~~y).toInt = -y.toInt - 1 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond (x := y), BitVec.toNat_not]
  have := y.isLt
  split <;> split <;> omega

theorem awc64_sub (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub]
  omega

theorem awc64_add (x y : Word) : (AddWithCarry64 x y false).1 = x + y := by
  simp only [AddWithCarry64]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem awc32_sub (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry32]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub]
  omega

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  simp only [AddWithCarry32]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem awc64_z (x y : Word) (c : Bool) :
    (AddWithCarry64 x y c).2.z = ((AddWithCarry64 x y c).1 == 0#64) := by
  simp [AddWithCarry64]

theorem awc32_z (x y : BitVec 32) (c : Bool) :
    (AddWithCarry32 x y c).2.z = ((AddWithCarry32 x y c).1 == 0#32) := by
  simp [AddWithCarry32]

theorem awc64_n (x y : Word) (c : Bool) :
    (AddWithCarry64 x y c).2.n = (AddWithCarry64 x y c).1.msb := by
  simp [AddWithCarry64]

theorem awc32_n (x y : BitVec 32) (c : Bool) :
    (AddWithCarry32 x y c).2.n = (AddWithCarry32 x y c).1.msb := by
  simp [AddWithCarry32]

theorem sub64_c (x y : Word) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, BitVec.msb_eq_decide]
  congr 1
  apply propext
  simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not]
  omega

theorem sub32_c (x y : BitVec 32) :
    (AddWithCarry32 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry32, BitVec.msb_eq_decide]
  congr 1
  apply propext
  simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not]
  omega

theorem sub64_nv (x y : Word) :
    ((AddWithCarry64 x (~~~y) true).2.n != (AddWithCarry64 x (~~~y) true).2.v) =
      decide (x.toInt < y.toInt) := by
  simp only [AddWithCarry64]
  have hb : ∀ a b : Bool, (a != (b != a)) = b := by decide
  rw [hb, BitVec.msb_eq_toInt]
  congr 1
  apply propext
  have h1 : (1#65 : BitVec 65).toInt = 1 := by decide
  simp only [ite_true]
  rw [BitVec.toInt_add, BitVec.toInt_add, h1, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), toInt_not64]
  have := x.toInt_lt; have := x.le_toInt; have := y.toInt_lt; have := y.le_toInt
  simp only [Nat.reducePow] at *
  have e1 : (-y.toInt - 1 + x.toInt).bmod 36893488147419103232 = -y.toInt - 1 + x.toInt :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1]
  have e2 : (1 + (-y.toInt - 1 + x.toInt)).bmod 36893488147419103232 = 1 + (-y.toInt - 1 + x.toInt) :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e2]
  omega

theorem sub32_nv (x y : BitVec 32) :
    ((AddWithCarry32 x (~~~y) true).2.n != (AddWithCarry32 x (~~~y) true).2.v) =
      decide (x.toInt < y.toInt) := by
  simp only [AddWithCarry32]
  have hb : ∀ a b : Bool, (a != (b != a)) = b := by decide
  rw [hb, BitVec.msb_eq_toInt]
  congr 1
  apply propext
  have h1 : (1#33 : BitVec 33).toInt = 1 := by decide
  simp only [ite_true]
  rw [BitVec.toInt_add, BitVec.toInt_add, h1, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), toInt_not32]
  have := x.toInt_lt; have := x.le_toInt; have := y.toInt_lt; have := y.le_toInt
  simp only [Nat.reducePow] at *
  have e1 : (-y.toInt - 1 + x.toInt).bmod 8589934592 = -y.toInt - 1 + x.toInt :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1]
  have e2 : (1 + (-y.toInt - 1 + x.toInt)).bmod 8589934592 = 1 + (-y.toInt - 1 + x.toInt) :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e2]
  omega

theorem add64_c (x y : Word) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry64, BitVec.msb_eq_decide]
  congr 1
  apply propext
  simp [BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

theorem add32_c (x y : BitVec 32) :
    (AddWithCarry32 x y false).2.c = decide (2 ^ 32 ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry32, BitVec.msb_eq_decide]
  congr 1
  apply propext
  simp [BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

theorem add64_nv (x y : Word) :
    ((AddWithCarry64 x y false).2.n != (AddWithCarry64 x y false).2.v) =
      decide (x.toInt + y.toInt < 0) := by
  simp only [AddWithCarry64]
  have hb : ∀ a b : Bool, (a != (b != a)) = b := by decide
  rw [hb, BitVec.msb_eq_toInt]
  congr 1
  apply propext
  have h0 : (0#65 : BitVec 65).toInt = 0 := by decide
  simp only [Bool.false_eq_true, ite_false]
  rw [BitVec.toInt_add, BitVec.toInt_add, h0, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega)]
  have := x.toInt_lt; have := x.le_toInt; have := y.toInt_lt; have := y.le_toInt
  simp only [Nat.reducePow] at *
  have e1 : (y.toInt + x.toInt).bmod 36893488147419103232 = y.toInt + x.toInt :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1]
  have e2 : (0 + (y.toInt + x.toInt)).bmod 36893488147419103232 = 0 + (y.toInt + x.toInt) :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e2]
  omega

theorem add32_nv (x y : BitVec 32) :
    ((AddWithCarry32 x y false).2.n != (AddWithCarry32 x y false).2.v) =
      decide (x.toInt + y.toInt < 0) := by
  simp only [AddWithCarry32]
  have hb : ∀ a b : Bool, (a != (b != a)) = b := by decide
  rw [hb, BitVec.msb_eq_toInt]
  congr 1
  apply propext
  have h0 : (0#33 : BitVec 33).toInt = 0 := by decide
  simp only [Bool.false_eq_true, ite_false]
  rw [BitVec.toInt_add, BitVec.toInt_add, h0, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega)]
  have := x.toInt_lt; have := x.le_toInt; have := y.toInt_lt; have := y.le_toInt
  simp only [Nat.reducePow] at *
  have e1 : (y.toInt + x.toInt).bmod 8589934592 = y.toInt + x.toInt :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1]
  have e2 : (0 + (y.toInt + x.toInt)).bmod 8589934592 = 0 + (y.toInt + x.toInt) :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e2]
  omega

end NoCompiler.A64.Rel
