import NoCompiler.Generic.TypedMemory
import NoCompiler.Shared.Cap
import NoCompiler.Shared.MOp

/-!
M6 (docs/implementation/layered-soundness.md): the stack slots of the shared typed state, for
every address width `w`. A slot `(c, e)` says the `k`-byte word at `sp₀ + c`, inside the frame
`[sp₀ − stack, sp₀)`, is `e` modulo `2^w` (`SlotsHold`). A store of `n` bytes at `sp₀ + c`
keeps the slots it misses and, for a `k`-byte store of a known value, adds that slot
(`SlotsHold.after`); a store outside the frame keeps them all (`SlotsHold.write_far`).
-/
namespace NoCompiler.Generic.Typed
open NoCompiler.Typed NoCompiler.Shared

variable {w : Nat}

/-- The slots hold: each is a `k`-byte word inside the frame of `stack` bytes below `sp0`, at an
    offset divisible by `align`, with the slot's value. -/
abbrev SlotsHold (w k align stack : Nat) (sp0 : BitVec w) (m : BitVec w → Byte)
    (slots : Slots Int) (ι : Val) : Prop :=
  ∀ p ∈ slots, -(Int.ofNat stack) ≤ p.1 ∧ p.1 + k ≤ 0 ∧ p.1 % align = 0 ∧
    HasIntW w ι (readW w k m (sp0 + BitVec.ofInt w p.1)) p.2

/-- An address `d` bytes from `sp0`, inside the address space, as a number. -/
theorem toNat_add_ofInt {sp0 : BitVec w} {d : Int} (h0 : 0 ≤ (sp0.toNat : Int) + d)
    (h1 : (sp0.toNat : Int) + d < 2 ^ w) :
    (((sp0 + BitVec.ofInt w d).toNat : Nat) : Int) = sp0.toNat + d := by
  have e := natCast_two_pow w
  have hlt := sp0.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  have hd : 0 ≤ d % ((2 ^ w : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have ht : (((d % ((2 ^ w : Nat) : Int)).toNat : Nat) : Int) = d % ((2 ^ w : Nat) : Int) :=
    Int.toNat_of_nonneg hd
  generalize (d % ((2 ^ w : Nat) : Int)).toNat = t at ht
  generalize hN : 2 ^ w = N at *
  rw [← e] at h1
  by_cases hdn : 0 ≤ d
  · rw [Int.emod_eq_of_lt hdn (by omega)] at ht
    rw [Nat.mod_eq_of_lt (by omega)]; push_cast; omega
  · have : d % (N : Int) = d + N := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this] at ht
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Byte `i` of the word at frame offset `c`, as a number. -/
theorem frame_byte_toNat {sp0 : BitVec w} {stack : Nat} (hst : stack ≤ sp0.toNat)
    {c : Int} {i : Nat} (hc : -(Int.ofNat stack) ≤ c) (h1 : c + i < 0) :
    (((sp0 + BitVec.ofInt w c + BitVec.ofNat w i).toNat : Nat) : Int) = sp0.toNat + (c + i) := by
  have hlt := sp0.isLt
  have e := natCast_two_pow w
  have hX := toNat_add_ofInt (sp0 := sp0) (d := c) (by simp at hc; omega) (by omega)
  rw [toNat_add_ofNat (by omega)]
  push_cast; omega

/-- Bytes `i` and `j` of two words in the frame at offsets `c` and `d` are different addresses
    when their offsets differ. -/
theorem frame_byte_ne {sp0 : BitVec w} {stack : Nat} (hst : stack ≤ sp0.toNat)
    {c d : Int} {i j : Nat} (hc0 : -(Int.ofNat stack) ≤ c) (hc1 : c + i < 0)
    (hd0 : -(Int.ofNat stack) ≤ d) (hd1 : d + j < 0) (hne : c + i ≠ d + j) :
    sp0 + BitVec.ofInt w c + BitVec.ofNat w i ≠ sp0 + BitVec.ofInt w d + BitVec.ofNat w j := by
  intro heq
  have := congrArg (fun x : BitVec w => ((x.toNat : Nat) : Int)) heq
  rw [frame_byte_toNat hst hc0 hc1, frame_byte_toNat hst hd0 hd1] at this
  omega

/-- A store of `n` bytes at `sp0 + c` in the frame keeps the slots it misses. -/
theorem SlotsHold.keep_write {k align stack : Nat} {sp0 : BitVec w} {m : BitVec w → Byte}
    {slots : Slots Int} {ι : Val} (h : SlotsHold w k align stack sp0 m slots ι)
    (hst : stack ≤ sp0.toNat) {c : Int} {n v : Nat}
    (hc1 : -(Int.ofNat stack) ≤ c) (hc2 : c + n ≤ 0) :
    SlotsHold w k align stack sp0 (writeLE m (sp0 + BitVec.ofInt w c) v n)
      (Slots.keep slots k c (c + n)) ι := by
  intro p hp
  obtain ⟨hm, hsep⟩ := Slots.mem_keep.mp hp
  obtain ⟨hp1, hp2, hp4, hval⟩ := h p hm
  refine ⟨hp1, hp2, hp4, ?_⟩
  have : readW w k (writeLE m (sp0 + BitVec.ofInt w c) v n) (sp0 + BitVec.ofInt w p.1) =
      readW w k m (sp0 + BitVec.ofInt w p.1) := by
    unfold readW; congr 1
    apply readLE_congr
    intro i hi
    apply writeLE_other
    apply Nat.le_of_not_lt
    intro hlt
    refine frame_byte_ne hst (c := p.1) (d := c) (i := i)
      (j := ((sp0 + BitVec.ofInt w p.1 + BitVec.ofNat w i) - (sp0 + BitVec.ofInt w c)).toNat)
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (sp0 + BitVec.ofInt w c),
      BitVec.sub_add_cancel]
  rw [this]; exact hval

/-- `x = a + (x − a)`. -/
theorem eq_add_ofNat_sub (a x : BitVec w) : x = a + BitVec.ofNat w (x - a).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Byte `i` of the word at frame offset `c` is in the frame `[sp0 − stack, sp0)`. -/
theorem frame_byte_mem {sp0 : BitVec w} {stack : Nat} (hst : stack ≤ sp0.toNat)
    {c : Int} {i : Nat} (hc : -(Int.ofNat stack) ≤ c) (h1 : c + i < 0) :
    (Region.below sp0 stack).mem (sp0 + BitVec.ofInt w c + BitVec.ofNat w i) := by
  have hlt := sp0.isLt
  have hx := frame_byte_toNat (w := w) hst hc h1
  have hB : (sp0 - BitVec.ofNat w stack).toNat = sp0.toNat - stack := by
    have hs : (BitVec.ofNat w stack).toNat = stack := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [diff_toNat _ _ (by omega), hs]
  unfold Region.below Region.mem
  simp only
  rw [sub_lt_iff _ _ _ (by rw [hB]; omega), hB]
  simp at hc
  omega

/-- A store whose bytes are all outside the frame keeps every slot. -/
theorem SlotsHold.write_far {k align stack : Nat} {sp0 : BitVec w} {m : BitVec w → Byte}
    {slots : Slots Int} {ι : Val} (h : SlotsHold w k align stack sp0 m slots ι)
    (hst : stack ≤ sp0.toNat) {addr : BitVec w} {v n : Nat}
    (hfar : ∀ j < n, ¬ (Region.below sp0 stack).mem (addr + BitVec.ofNat w j)) :
    SlotsHold w k align stack sp0 (writeLE m addr v n) slots ι := by
  intro p hp
  obtain ⟨hp1, hp2, hp4, hval⟩ := h p hp
  refine ⟨hp1, hp2, hp4, ?_⟩
  have : readW w k (writeLE m addr v n) (sp0 + BitVec.ofInt w p.1) =
      readW w k m (sp0 + BitVec.ofInt w p.1) := by
    unfold readW; congr 1
    apply readLE_congr
    intro i hi
    apply writeLE_other
    apply Nat.le_of_not_lt
    intro hlt
    apply hfar _ hlt
    rw [← eq_add_ofNat_sub]
    exact frame_byte_mem hst hp1 (by omega)
  rw [this]; exact hval

/-- A word store of a known value at an aligned frame offset sets that slot and keeps the
    slots it misses (`8 * k = w`: a slot word is a machine word). -/
theorem SlotsHold.set_write {k align stack : Nat} (hkw : 8 * k = w) {sp0 : BitVec w}
    {m : BitVec w → Byte} {slots : Slots Int} {ι : Val}
    (h : SlotsHold w k align stack sp0 m slots ι) (hst : stack ≤ sp0.toNat) {c : Int}
    {V : BitVec w} {e : IExpr} (hc1 : -(Int.ofNat stack) ≤ c) (hc2 : c + k ≤ 0)
    (hca : c % align = 0) (hv : HasIntW w ι V e) :
    SlotsHold w k align stack sp0 (writeLE m (sp0 + BitVec.ofInt w c) V.toNat k)
      ((c, e) :: Slots.keep slots k c (c + k)) ι := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hkept
  · refine ⟨hc1, hc2, hca, ?_⟩
    have hVlt := V.isLt
    have hpow : (256 : Nat) ^ k = 2 ^ w := by rw [← hkw, Nat.pow_mul]
    have hnle : k ≤ 2 ^ w := by have := Nat.lt_two_pow_self (n := w); omega
    unfold readW
    rw [readLE_writeLE_same _ _ _ hnle, hpow, Nat.mod_eq_of_lt hVlt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact hv
  · exact h.keep_write hst hc1 hc2 p hkept

/-- The slots hold under any valuation that agrees on their values. -/
theorem SlotsHold.congr {k align stack : Nat} {sp0 : BitVec w} {m : BitVec w → Byte}
    {slots : Slots Int} {ι ι' : Val} (h : SlotsHold w k align stack sp0 m slots ι)
    (he : ∀ p ∈ slots, p.2.eval ι' = p.2.eval ι) : SlotsHold w k align stack sp0 m slots ι' := by
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := h p hp
  refine ⟨h1, h2, h3, ?_⟩
  unfold HasIntW at h4 ⊢; rw [he p hp]; exact h4

/-- A word load of a slot reads the slot's value (signed or not: the slot is a machine word). -/
theorem SlotsHold.load {k align stack : Nat} (hkw : 8 * k = w) {sp0 : BitVec w}
    {m : BitVec w → Byte} {slots : Slots Int} {ι : Val}
    (h : SlotsHold w k align stack sp0 m slots ι) {c : Int} {e : IExpr} (hp : (c, e) ∈ slots)
    {acc : Shared.Access} (hn : acc.bytes = k) :
    HasIntW w ι (Shared.loadVal m acc (sp0 + BitVec.ofInt w c)) e := by
  have h3 := (h _ hp).2.2.2
  unfold readW at h3
  unfold Shared.loadVal
  simp only [hn]
  split
  · subst hkw
    rw [hn, BitVec.signExtend_eq]; exact h3
  · exact h3

end NoCompiler.Generic.Typed
