import NoCompiler.Generic.TypedMemory
import NoCompiler.Shared.Cap
import NoCompiler.Shared.MOp

/-!
M6 (docs/implementation/layered-soundness.md): the stack slots of the shared typed state, for
every address width `w`. A slot `(c, e)` says the `k`-byte word at `sp₀ + c`, inside the frame
`[sp₀ − stack, sp₀)`, is `e` modulo `2^(8k)` (`SlotsHold`; `k` need not be the machine
word: AArch64 has 8- and 4-byte slots). A store of `n` bytes at `sp₀ + c`
keeps the slots it misses and, for a `k`-byte store of a known value, adds that slot
(`SlotsHold.after`); a store outside the frame keeps them all (`SlotsHold.write_far`).
-/
namespace NoCompiler.Generic.Typed
open NoCompiler.Typed NoCompiler.Shared

variable {w : Nat}

/-- The `k` bytes at `a` are `e` modulo `2^(8k)`. -/
abbrev SlotVal (k : Nat) (m : BitVec w → Byte) (a : BitVec w) (e : IExpr) (ι : Val) : Prop :=
  ((readLE m a k : Nat) : Int) % 2 ^ (8 * k) = e.eval ι % 2 ^ (8 * k)

/-- The slots hold: each is a `k`-byte word inside the frame of `stack` bytes below `sp0`, at an
    offset divisible by `align`, with the slot's value modulo `2^(8k)`. -/
abbrev SlotsHold (w k align stack : Nat) (sp0 : BitVec w) (m : BitVec w → Byte)
    (slots : Slots Int) (ι : Val) : Prop :=
  ∀ p ∈ slots, -(Int.ofNat stack) ≤ p.1 ∧ p.1 + k ≤ 0 ∧ p.1 % align = 0 ∧
    SlotVal k m (sp0 + BitVec.ofInt w p.1) p.2 ι

/-- A slot word of the machine width as a machine word: `HasIntW`. -/
theorem SlotVal.hasIntW {k : Nat} (hkw : 8 * k = w) {m : BitVec w → Byte} {a : BitVec w}
    {e : IExpr} {ι : Val} (h : SlotVal k m a e ι) : HasIntW w ι (readW w k m a) e := by
  have hp : (2 : Nat) ^ w = 2 ^ (8 * k) := by rw [hkw]
  have hpi : (2 : Int) ^ w = 2 ^ (8 * k) := by rw [hkw]
  have hlt : readLE m a k < 2 ^ w := by
    have := readLE_lt m a k; rw [hp, Nat.pow_mul]; simpa using this
  unfold HasIntW readW
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hpi]
  exact h

/-- And back. -/
theorem SlotVal.of_hasIntW {k : Nat} (hkw : 8 * k = w) {m : BitVec w → Byte} {a : BitVec w}
    {e : IExpr} {ι : Val} (h : HasIntW w ι (readW w k m a) e) : SlotVal k m a e ι := by
  have hp : (2 : Nat) ^ w = 2 ^ (8 * k) := by rw [hkw]
  have hpi : (2 : Int) ^ w = 2 ^ (8 * k) := by rw [hkw]
  have hlt : readLE m a k < 2 ^ w := by
    have := readLE_lt m a k; rw [hp, Nat.pow_mul]; simpa using this
  unfold HasIntW readW at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hpi] at h
  exact h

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
  have : readLE (writeLE m (sp0 + BitVec.ofInt w c) v n) (sp0 + BitVec.ofInt w p.1) k =
      readLE m (sp0 + BitVec.ofInt w p.1) k := by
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
  unfold SlotVal; rw [this]; exact hval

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
  have : readLE (writeLE m addr v n) (sp0 + BitVec.ofInt w p.1) k =
      readLE m (sp0 + BitVec.ofInt w p.1) k := by
    apply readLE_congr
    intro i hi
    apply writeLE_other
    apply Nat.le_of_not_lt
    intro hlt
    apply hfar _ hlt
    rw [← eq_add_ofNat_sub]
    exact frame_byte_mem hst hp1 (by omega)
  unfold SlotVal; rw [this]; exact hval

/-- A `k`-byte store of a value `V` (a number, `e` modulo `2^(8k)`) at an aligned frame offset
    sets that slot and keeps the slots it misses. -/
theorem SlotsHold.set_writeN {k align stack : Nat} (hkw : 8 * k ≤ w) {sp0 : BitVec w}
    {m : BitVec w → Byte} {slots : Slots Int} {ι : Val}
    (h : SlotsHold w k align stack sp0 m slots ι) (hst : stack ≤ sp0.toNat) {c : Int}
    {V : Nat} {e : IExpr} (hc1 : -(Int.ofNat stack) ≤ c) (hc2 : c + k ≤ 0)
    (hca : c % align = 0) (hv : (V : Int) % 2 ^ (8 * k) = e.eval ι % 2 ^ (8 * k)) :
    SlotsHold w k align stack sp0 (writeLE m (sp0 + BitVec.ofInt w c) V k)
      ((c, e) :: Slots.keep slots k c (c + k)) ι := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hkept
  · refine ⟨hc1, hc2, hca, ?_⟩
    have hpow : (256 : Nat) ^ k = 2 ^ (8 * k) := by rw [Nat.pow_mul]
    have hnle : k ≤ 2 ^ w := by
      have := Nat.lt_two_pow_self (n := w); omega
    unfold SlotVal
    rw [readLE_writeLE_same _ _ _ hnle, hpow]
    have h2 : ((2 ^ (8 * k) : Nat) : Int) = 2 ^ (8 * k) := by simp
    rw [Int.natCast_emod, h2, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
    exact hv
  · exact h.keep_write hst hc1 hc2 p hkept

/-- A word store of a known machine word at an aligned frame offset sets that slot and keeps
    the slots it misses (`8 * k = w`). -/
theorem SlotsHold.set_write {k align stack : Nat} (hkw : 8 * k = w) {sp0 : BitVec w}
    {m : BitVec w → Byte} {slots : Slots Int} {ι : Val}
    (h : SlotsHold w k align stack sp0 m slots ι) (hst : stack ≤ sp0.toNat) {c : Int}
    {V : BitVec w} {e : IExpr} (hc1 : -(Int.ofNat stack) ≤ c) (hc2 : c + k ≤ 0)
    (hca : c % align = 0) (hv : HasIntW w ι V e) :
    SlotsHold w k align stack sp0 (writeLE m (sp0 + BitVec.ofInt w c) V.toNat k)
      ((c, e) :: Slots.keep slots k c (c + k)) ι :=
  h.set_writeN (by omega) hst hc1 hc2 hca (by
    have hpi : (2 : Int) ^ w = 2 ^ (8 * k) := by rw [hkw]
    unfold HasIntW at hv; rw [← hpi]; exact hv)

/-- A store of `n` bytes of `V` at frame offset `c` (when the checker knows the offset, `off`)
    gives `Slots.after`: the slots it misses, and the stored one for a `k`-byte store of a known
    value. -/
theorem SlotsHold.after {k align stack : Nat} (hkw : 8 * k ≤ w) {sp0 : BitVec w}
    {m : BitVec w → Byte} {slots : Slots Int} {ι : Val}
    (h : SlotsHold w k align stack sp0 m slots ι) (hst : stack ≤ sp0.toNat) {off : Option Int}
    {c : Int} (hoff : ∀ c', off = some c' → c' = c) {n V : Nat} {vopt : Option IExpr}
    (hc1 : -(Int.ofNat stack) ≤ c) (hc2 : c + n ≤ 0) (hca : n = k → c % align = 0)
    (hv : ∀ e, vopt = some e → n = k → (V : Int) % 2 ^ (8 * k) = e.eval ι % 2 ^ (8 * k)) :
    SlotsHold w k align stack sp0 (writeLE m (sp0 + BitVec.ofInt w c) V n)
      (Slots.after slots k off n vopt) ι := by
  unfold Slots.after
  cases off with
  | none => intro p hp; cases hp
  | some c' =>
    obtain rfl := hoff c' rfl
    simp only
    cases vopt with
    | none => exact h.keep_write hst hc1 hc2
    | some e =>
      simp only
      split
      · rename_i hnk
        subst hnk
        exact h.set_writeN hkw hst hc1 hc2 (hca rfl) (hv e rfl rfl)
      · exact h.keep_write hst hc1 hc2

/-- Memory unchanged on the frame keeps every slot. -/
theorem SlotsHold.frame_congr {k align stack : Nat} {sp0 : BitVec w} {m m' : BitVec w → Byte}
    {slots : Slots Int} {ι : Val} (h : SlotsHold w k align stack sp0 m slots ι)
    (hst : stack ≤ sp0.toNat) (hm : ∀ x, (Region.below sp0 stack).mem x → m' x = m x) :
    SlotsHold w k align stack sp0 m' slots ι := by
  intro p hp
  obtain ⟨hp1, hp2, hp4, hval⟩ := h p hp
  refine ⟨hp1, hp2, hp4, ?_⟩
  unfold SlotVal at hval ⊢
  rw [readLE_congr (m' := m) (fun i hi => hm _ (frame_byte_mem hst hp1 (by omega)))]
  exact hval

/-- The slots hold under any valuation that agrees on their values. -/
theorem SlotsHold.congr {k align stack : Nat} {sp0 : BitVec w} {m : BitVec w → Byte}
    {slots : Slots Int} {ι ι' : Val} (h : SlotsHold w k align stack sp0 m slots ι)
    (he : ∀ p ∈ slots, p.2.eval ι' = p.2.eval ι) : SlotsHold w k align stack sp0 m slots ι' := by
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := h p hp
  refine ⟨h1, h2, h3, ?_⟩
  unfold SlotVal at h4 ⊢; rw [he p hp]; exact h4

/-- A word load of a slot reads the slot's value (signed or not: the slot is a machine word). -/
theorem SlotsHold.load {k align stack : Nat} (hkw : 8 * k = w) {sp0 : BitVec w}
    {m : BitVec w → Byte} {slots : Slots Int} {ι : Val}
    (h : SlotsHold w k align stack sp0 m slots ι) {c : Int} {e : IExpr} (hp : (c, e) ∈ slots)
    {acc : Shared.Access} (hn : acc.bytes = k) :
    HasIntW w ι (Shared.loadVal m acc (sp0 + BitVec.ofInt w c)) e := by
  have h3 := ((h _ hp).2.2.2).hasIntW hkw
  unfold readW at h3
  unfold Shared.loadVal
  simp only [hn]
  split
  · subst hkw
    rw [hn, BitVec.signExtend_eq]; exact h3
  · exact h3

end NoCompiler.Generic.Typed
