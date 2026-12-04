import NoCompiler.Arith

/-
Memory lemmas for proofs about compiled code: a load after a store, stores
outside a region, and arrays of words.
-/
namespace NoCompiler

theorem mod_pow_succ_256 (v n : Nat) :
    v % 256 + 256 * (v / 256 % 256 ^ n) = v % 256 ^ (n + 1) := by
  rw [Nat.pow_succ', Nat.mod_mul]

/-- Reading back the `n` bytes just stored. -/
theorem readLE_writeLE_same (m : Word → Byte) (a : Word) (v : Nat) {n : Nat} (hn : n ≤ 8) :
    readLE (writeLE m a v n) a n = v % 256 ^ n := by
  induction n generalizing a v with
  | zero => simp [readLE, Nat.mod_one]
  | succ n ih =>
    simp only [readLE, writeLE, ite_true]
    have hc : readLE (fun x => if x = a then BitVec.ofNat 8 v else writeLE m (a + 1) (v / 256) n x)
        (a + 1) n = readLE (writeLE m (a + 1) (v / 256) n) (a + 1) n := by
      apply readLE_congr
      intro k hk
      have : a + 1 + BitVec.ofNat 64 k ≠ a := by
        intro e
        have := congrArg BitVec.toNat (show a + 1 + BitVec.ofNat 64 k - a = 0 by rw [e]; simp)
        have e2 : a + 1 + BitVec.ofNat 64 k - a = BitVec.ofNat 64 (1 + k) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [e2, toNat_ofNat_of_lt (by omega)] at this
        simp at this
      simp only [ite_eq_right_iff]
      intro e; exact absurd e this
    rw [hc, ih _ _ (by omega), BitVec.toNat_ofNat]
    exact mod_pow_succ_256 v n

theorem read64_writeLE_same (m : Word → Byte) (a : Word) (v : Word) :
    read64 (writeLE m a v.toNat 8) a = v := by
  unfold read64
  rw [readLE_writeLE_same m a v.toNat (by omega)]
  apply BitVec.eq_of_toNat_eq
  have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
  rw [BitVec.toNat_ofNat, h64, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]

/-- A store to one region leaves memory outside it alone. -/
theorem writeLE_of_not_mem {r : Region} {m : Word → Byte} {b : Word} {v n : Nat} {x : Word}
    (hc : r.covers b n) (hx : ¬ r.mem x) : writeLE m b v n x = m x :=
  writeLE_other m b v n x (Nat.le_of_not_lt fun h => hx (Region.covers_mem hc h))

/-- Two 8-byte slots at offsets `i` and `j` from the same base do not overlap. -/
theorem read64_writeLE_other (m : Word → Byte) (base : Word) (v : Nat) {i j : Nat}
    (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) (hij : i + 8 ≤ j ∨ j + 8 ≤ i) :
    read64 (writeLE m (base + BitVec.ofNat 64 j) v 8) (base + BitVec.ofNat 64 i) =
      read64 m (base + BitVec.ofNat 64 i) := by
  unfold read64
  apply congrArg (BitVec.ofNat 64)
  apply readLE_congr
  intro k hk
  apply writeLE_other
  have e : base + BitVec.ofNat 64 i + BitVec.ofNat 64 k - (base + BitVec.ofNat 64 j) =
      BitVec.ofNat 64 (i + k) - BitVec.ofNat 64 j := by bv_omega
  rw [e, BitVec.toNat_sub, toNat_ofNat_of_lt (by omega), toNat_ofNat_of_lt (by omega)]
  omega

theorem readBytes_congr {m m' : Word → Byte} {a : Word} {n : Nat}
    (h : ∀ k, k < n → m (a + BitVec.ofNat 64 k) = m' (a + BitVec.ofNat 64 k)) :
    readBytes m a n = readBytes m' a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [readBytes]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    rw [h0, ih]
    intro k hk
    have e : a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e]; exact h (k + 1) (by omega)

/-- Memory holds `xs` as consecutive little-endian words from `a`. -/
def arr64 (m : Word → Byte) (a : Word) (xs : List Word) : Prop :=
  ∀ i (h : i < xs.length), read64 m (a + BitVec.ofNat 64 (8 * i)) = xs[i]

/-- The region `arr64` reads. -/
def arrRegion (a : Word) (xs : List Word) : Region := ⟨a, 8 * xs.length⟩

/-- An array survives any change to memory outside it. -/
theorem arr64_congr {m m' : Word → Byte} {a : Word} {xs : List Word}
    (hlen : 8 * xs.length < 2 ^ 64) (h : arr64 m a xs)
    (hm : ∀ x, (arrRegion a xs).mem x → m' x = m x) : arr64 m' a xs := by
  intro i hi
  rw [← h i hi]
  unfold read64
  apply congrArg (BitVec.ofNat 64)
  apply readLE_congr
  intro k hk
  apply hm
  show (_ - a).toNat < 8 * xs.length
  have e : a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k - a = BitVec.ofNat 64 (8 * i + k) := by
    bv_omega
  rw [e, toNat_ofNat_of_lt (by omega)]
  omega

/-- Two byte windows can agree even when their base addresses differ. -/
def BytesAgree (left right : Word → Byte) (baseL baseR : Word) (size : Nat) : Prop :=
  ∀ i, i < size → left (baseL + BitVec.ofNat 64 i) = right (baseR + BitVec.ofNat 64 i)

theorem BytesAgree.readLE {left right : Word → Byte} {baseL baseR : Word} {size : Nat}
    (same : BytesAgree left right baseL baseR size) :
    NoCompiler.readLE left baseL size = NoCompiler.readLE right baseR size := by
  induction size generalizing baseL baseR with
  | zero => rfl
  | succ n ih =>
    have first := same 0 (by omega)
    simp only [BitVec.add_zero] at first
    simp only [NoCompiler.readLE, first]
    rw [ih]
    intro i hi
    have e (a : Word) : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm 1]
      rfl
    rw [e, e]
    exact same (i+1) (by omega)

theorem BytesAgree.readLE_at {left right : Word → Byte} {baseL baseR : Word} {size offset width : Nat}
    (same : BytesAgree left right baseL baseR size) (fits : offset + width ≤ size) :
    NoCompiler.readLE left (baseL + BitVec.ofNat 64 offset) width =
      NoCompiler.readLE right (baseR + BitVec.ofNat 64 offset) width := by
  apply BytesAgree.readLE
  intro i hi
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same (offset+i) (by omega)

/-- A store depends on the byte's modular displacement from its address
and its former value. This lets corresponding stores use different bases. -/
private theorem writeLE_relocated {m₁ m₂ : Word → Byte} {a₁ a₂ x₁ x₂ : Word}
    (displacement : x₁ - a₁ = x₂ - a₂) (value width : Nat)
    (initial : width ≤ (x₁ - a₁).toNat → m₁ x₁ = m₂ x₂) :
    writeLE m₁ a₁ value width x₁ = writeLE m₂ a₂ value width x₂ := by
  induction width generalizing a₁ a₂ value with
  | zero => exact initial (Nat.zero_le _)
  | succ n ih =>
    have atStart : x₁ = a₁ ↔ x₂ = a₂ := by
      constructor <;> intro h <;> bv_omega
    change (if x₁ = a₁ then BitVec.ofNat 8 value else writeLE m₁ (a₁ + 1) (value / 256) n x₁) =
      (if x₂ = a₂ then BitVec.ofNat 8 value else writeLE m₂ (a₂ + 1) (value / 256) n x₂)
    by_cases h : x₁ = a₁
    · rw [ite_eq_left h, ite_eq_left (atStart.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h₂ => h (atStart.mpr h₂))]
      apply ih
      · bv_omega
      · intro outside
        apply initial
        rw [sub_succ_toNat x₁ a₁ h] at outside
        have positive : 0 < (x₁ - a₁).toNat := Nat.pos_of_ne_zero fun zero =>
          h (by have bits := BitVec.eq_of_toNat_eq (y := (0 : Word)) zero; bv_omega)
        omega

/-- Applying equal stores at equal offsets preserves a window relation,
including bytes outside the store. -/
theorem BytesAgree.writeLE_at {m₁ m₂ : Word → Byte} {base₁ base₂ : Word} {size : Nat}
    (same : BytesAgree m₁ m₂ base₁ base₂ size) (offset value width : Nat) :
    BytesAgree (writeLE m₁ (base₁ + BitVec.ofNat 64 offset) value width)
      (writeLE m₂ (base₂ + BitVec.ofNat 64 offset) value width) base₁ base₂ size := by
  intro i hi
  exact writeLE_relocated (by bv_omega) value width (fun _ => same i hi)

/-- Equal stores establish agreement on every byte they overwrite,
independently of the initial contents of those bytes. -/
theorem bytesAgree_writeLE {mL mR : Word → Byte} (aL aR : Word) (value width : Nat)
    (addressable : width ≤ 2 ^ 64) :
    BytesAgree (writeLE mL aL value width) (writeLE mR aR value width) aL aR width := by
  intro i hi
  apply writeLE_relocated (by bv_omega) value width
  intro outside
  have e : aL + BitVec.ofNat 64 i - aL = BitVec.ofNat 64 i := by bv_omega
  rw [e, toNat_ofNat_of_lt (by omega)] at outside
  omega

/-- An equal store immediately after an agreed prefix extends that prefix. -/
theorem BytesAgree.writeLE_extend {mL mR : Word → Byte} {aL aR : Word} {initialized : Nat}
    (before : BytesAgree mL mR aL aR initialized) (value width : Nat) (addressable : width ≤ 2 ^ 64) :
    BytesAgree (writeLE mL (aL + BitVec.ofNat 64 initialized) value width)
      (writeLE mR (aR + BitVec.ofNat 64 initialized) value width) aL aR (initialized + width) := by
  intro i hi
  by_cases prior : i < initialized
  · exact before.writeLE_at initialized value width i prior
  · have tail := bytesAgree_writeLE (mL := mL) (mR := mR) (aL + BitVec.ofNat 64 initialized)
      (aR + BitVec.ofNat 64 initialized) value width addressable (i - initialized) (by omega)
    have join : initialized + (i - initialized) = i := by omega
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, join] using tail

/-- A word copied independently on both sides has equal destination contents.
    Each copy preserves the original bytes outside its own destination. -/
theorem BytesAgree.copy64 {left right : Word → Byte} {srcL srcR dstL dstR : Word}
    (same : BytesAgree left right srcL srcR 8) :
    let outL := writeLE left dstL (read64 left srcL).toNat 8
    let outR := writeLE right dstR (read64 right srcR).toNat 8
    read64 outL dstL = read64 outR dstR ∧
    (∀ x, ¬ (Region.mk dstL 8).mem x → outL x = left x) ∧
    (∀ x, ¬ (Region.mk dstR 8).mem x → outR x = right x) := by
  dsimp only
  rw [read64_writeLE_same, read64_writeLE_same]
  refine ⟨congrArg (BitVec.ofNat 64) same.readLE, ?_, ?_⟩
  · intro x outside
    exact writeLE_of_not_mem (by simp [Region.covers]) outside
  · intro x outside
    exact writeLE_of_not_mem (by simp [Region.covers]) outside

theorem writeBytesAt (bytes : List Byte) (base : Word) (mem : Word → Byte)
    (i : Nat) (inside : i < bytes.length) (nowrap : i < 2^64) :
    writeBytes mem base bytes (base + BitVec.ofNat 64 i) = bytes[i] := by
  induction bytes generalizing base i with
  | nil => simp at inside
  | cons byte tail ih =>
    cases i with
    | zero => simp [writeBytes]
    | succ j =>
      have delta : BitVec.ofNat 64 (j+1) ≠ 0 := by
        intro eq
        have pos := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nowrap] at pos
        simp at pos
      have ne : base + BitVec.ofNat 64 (j+1) ≠ base := by
        intro eq
        apply delta
        bv_omega
      have step : base + BitVec.ofNat 64 (j+1) = (base+1) + BitVec.ofNat 64 j := by
        rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      simp only [writeBytes, ne, ite_false, List.getElem_cons_succ]
      rw [step]
      exact ih (base+1) j (by simpa using inside) (by omega)

theorem readBytes_length (m : Word → Byte) (base : Word) (n : Nat) :
    (readBytes m base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

theorem readBytes_at (m : Word → Byte) (base : Word) (n i : Nat) (hi : i < n) :
    (readBytes m base n)[i]'(by simpa [readBytes_length] using hi) =
      m (base + BitVec.ofNat 64 i) := by
  induction n generalizing base i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ j =>
      simp only [readBytes, List.getElem_cons_succ]
      rw [ih (base+1) j (by omega)]
      rw [Nat.add_comm j, BitVec.ofNat_add, BitVec.add_assoc]
      rfl

/-- A byte copy from a snapshot. A forward in-place implementation must
    establish that its source reads still agree with the snapshot. -/
def copyBytes (mem : Word → Byte) (src dst : Word) (n : Nat) : Word → Byte :=
  writeBytes mem dst (readBytes mem src n)

theorem copyBytes_at {mem : Word → Byte} {src dst : Word} {n i : Nat}
    (bound : n ≤ 2^64) (hi : i < n) :
    copyBytes mem src dst n (dst + BitVec.ofNat 64 i) = mem (src + BitVec.ofNat 64 i) := by
  unfold copyBytes
  rw [writeBytesAt _ _ _ i (by simpa [readBytes_length] using hi) (by omega)]
  exact readBytes_at mem src n i hi

theorem copyBytes_outside {mem : Word → Byte} {src dst : Word} {n : Nat} {x : Word}
    (outside : ¬ (Region.mk dst n).mem x) : copyBytes mem src dst n x = mem x := by
  apply writeBytes_other
  rw [readBytes_length]
  exact Nat.le_of_not_lt outside

theorem BytesAgree.copyBytes {left right : Word → Byte} {srcL srcR dstL dstR : Word} {n : Nat}
    (same : BytesAgree left right srcL srcR n) (bound : n ≤ 2^64) :
    BytesAgree (NoCompiler.copyBytes left srcL dstL n) (NoCompiler.copyBytes right srcR dstR n)
      dstL dstR n := by
  intro i hi
  rw [copyBytes_at bound hi, copyBytes_at bound hi]
  exact same i hi

/-- The read at `src` and the write at `dst` of one forward loop iteration. -/
def copyByteStep (mem : Word → Byte) (src dst : Word) : Word → Byte :=
  fun x => if x = dst then mem src else mem x

/-- A forward byte loop, with each iteration reading the current memory. -/
def copyForward (mem : Word → Byte) (src dst : Word) : Nat → (Word → Byte)
  | 0 => mem
  | n + 1 => copyForward (copyByteStep mem src dst) (src+1) (dst+1) n

private theorem writeBytes_override (m : Word → Byte) (a x : Word) (b : Byte) (bs : List Byte) :
    writeBytes (fun p => if p = x then b else m p) a bs =
      fun p => if p = x ∧ bs.length ≤ (x-a).toNat then b else writeBytes m a bs p := by
  funext p
  by_cases hp : p = x
  · subst p
    by_cases out : bs.length ≤ (x-a).toNat
    · rw [writeBytes_other _ _ _ _ out]
      simp only [true_and, out, ↓reduceIte]
    · have idx : (x-a).toNat < bs.length := Nat.lt_of_not_ge out
      have addr : a + BitVec.ofNat 64 (x-a).toNat = x := by
        rw [BitVec.ofNat_toNat]
        bv_omega
      have l := writeBytesAt bs a (fun p => if p = x then b else m p)
        (x-a).toNat idx (x-a).isLt
      have r := writeBytesAt bs a m (x-a).toNat idx (x-a).isLt
      rw [addr] at l r
      simp only [true_and, out, ↓reduceIte, l, r]
  · simp only [hp, false_and, ↓reduceIte]
    induction bs generalizing a with
    | nil => simp [writeBytes, hp]
    | cons _ tail ih =>
      simp only [writeBytes]
      rw [ih]

/-- A forward byte loop implements snapshot copying when the windows are
    disjoint. The bound excludes repeating a destination byte through wraparound. -/
theorem copyForward_eq_copyBytes (m : Word → Byte) (src dst : Word) {n : Nat}
    (bound : n ≤ 2^64)
    (separate : ∀ i < n, ∀ j < n,
      src + BitVec.ofNat 64 i ≠ dst + BitVec.ofNat 64 j) :
    copyForward m src dst n = copyBytes m src dst n := by
  induction n generalizing m src dst with
  | zero => rfl
  | succ n ih =>
    rw [copyForward, ih _ _ _ (by omega)]
    · have stable : readBytes (copyByteStep m src dst) (src+1) n = readBytes m (src+1) n := by
        apply readBytes_congr
        intro k hk
        have ne := separate (k+1) (by omega) 0 (by omega)
        simp only [Nat.add_comm k, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_zero] at ne
        exact ite_eq_right ne
      unfold copyBytes
      rw [stable]
      change writeBytes (fun x => if x = dst then m src else m x) (dst+1)
          (readBytes m (src+1) n) =
        writeBytes m dst (m src :: readBytes m (src+1) n)
      rw [writeBytes_override, readBytes_length]
      funext x
      simp only [writeBytes]
      by_cases near : x = dst
      · subst x
        have h : (dst - (dst+1)).toNat = 2^64-1 := by
          rw [show dst - (dst+1) = (-1 : Word) by bv_omega]
          decide
        simp only [h, show n ≤ 2^64-1 by omega, and_self, ↓reduceIte]
      · simp only [near, false_and, ↓reduceIte]
    · intro i hi j hj
      have h := separate (i+1) (by omega) (j+1) (by omega)
      change src + 1#64 + BitVec.ofNat 64 i ≠ dst + 1#64 + BitVec.ofNat 64 j
      simpa only [Nat.add_comm i, Nat.add_comm j, BitVec.ofNat_add, ← BitVec.add_assoc] using h

end NoCompiler
