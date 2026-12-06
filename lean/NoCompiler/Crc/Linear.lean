/-
GF(2)-linear maps between bit vectors, and their extensionality on the standard basis: two
linear maps that agree on the `n` vectors `twoPow n i` agree everywhere. With it, an equation
between linear maps over `2^n` inputs reduces to `n` closed instances that the kernel
evaluates (`decide`), with no `bv_decide` (whose proofs add `Lean.ofReduceBool`).
-/
namespace NoCompiler.Crc

/-- `f` is additive over GF(2): it maps xor to xor. -/
def Linear {n m : Nat} (f : BitVec n → BitVec m) : Prop := ∀ x y, f (x ^^^ y) = f x ^^^ f y

theorem Linear.map_zero {n m : Nat} {f : BitVec n → BitVec m} (h : Linear f) : f 0 = 0 := by
  have := h 0 0
  rwa [BitVec.xor_self, BitVec.xor_self] at this

theorem Linear.comp {n m k : Nat} {f : BitVec m → BitVec k} {g : BitVec n → BitVec m}
    (hf : Linear f) (hg : Linear g) : Linear (fun x => f (g x)) := by
  intro x y; simp only [hg x y, hf (g x) (g y)]

theorem Linear.xor {n m : Nat} {f g : BitVec n → BitVec m} (hf : Linear f) (hg : Linear g) :
    Linear (fun x => f x ^^^ g x) := by
  intro x y
  simp only [hf x y, hg x y]
  ac_rfl

theorem linear_id {n : Nat} : Linear (fun x : BitVec n => x) := fun _ _ => rfl

theorem linear_ushiftRight {n : Nat} (s : Nat) : Linear (fun x : BitVec n => x >>> s) :=
  fun x y => BitVec.ushiftRight_xor_distrib x y s

theorem linear_shiftLeft {n : Nat} (s : Nat) : Linear (fun x : BitVec n => x <<< s) :=
  fun x y => BitVec.shiftLeft_xor_distrib x y s

theorem linear_setWidth {n : Nat} (m : Nat) : Linear (fun x : BitVec n => x.setWidth m) :=
  fun _ _ => BitVec.setWidth_xor

theorem linear_and {n : Nat} (k : BitVec n) : Linear (fun x : BitVec n => x &&& k) := by
  intro x y
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases k.getLsbD i <;> rfl

/-- A map that xors `k` in when bit `i` is set (one reduction step of polynomial division,
    one bit of a reflected CRC) is linear. -/
theorem linear_condXor {n : Nat} (i : Nat) (k : BitVec n) (g : BitVec n → BitVec n)
    (hg : Linear g) : Linear (fun x : BitVec n => if x.getLsbD i then g x ^^^ k else g x) := by
  intro x y
  dsimp only
  rw [BitVec.getLsbD_xor, hg x y]
  cases x.getLsbD i <;> cases y.getLsbD i <;> simp only [Bool.xor_false, Bool.xor_true,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · ac_rfl
  · ac_rfl
  · rw [show g x ^^^ k ^^^ (g y ^^^ k) = g x ^^^ g y ^^^ (k ^^^ k) by ac_rfl,
      BitVec.xor_self, BitVec.xor_zero]

theorem Linear.foldl {n : Nat} {α : Type} (step : α → BitVec n → BitVec n)
    (h : ∀ a, Linear (step a)) :
    ∀ (l : List α), Linear (fun x : BitVec n => l.foldl (fun acc a => step a acc) x)
  | [] => linear_id
  | a :: l => by
    intro x y
    simp only [List.foldl_cons, h a x y]
    exact Linear.foldl step h l (step a x) (step a y)

/-! ### Extensionality on the basis -/

/-- The low `k` bits of `x`, as a sum of basis vectors. -/
def lowBits {n : Nat} (x : BitVec n) : Nat → BitVec n
  | 0 => 0
  | k + 1 => lowBits x k ^^^ (if x.getLsbD k then BitVec.twoPow n k else 0)

theorem getLsbD_lowBits {n : Nat} (x : BitVec n) (k j : Nat) :
    (lowBits x k).getLsbD j = (decide (j < k) && x.getLsbD j) := by
  induction k with
  | zero => simp [lowBits]
  | succ k ih =>
    simp only [lowBits, BitVec.getLsbD_xor, ih]
    by_cases hjk : j = k
    · subst hjk
      cases hx : x.getLsbD j
      · simp
      · have : j < n := by
          rcases Nat.lt_or_ge j n with h | h
          · exact h
          · simp [BitVec.getLsbD_of_ge x j h] at hx
        simp [this]
    · have h1 : decide (j < k + 1) = decide (j < k) := by
        apply decide_eq_decide.mpr; omega
      cases hx : x.getLsbD k
      · simp [h1]
      · simp [BitVec.getLsbD_twoPow, h1, Ne.symm hjk]

theorem lowBits_self {n : Nat} (x : BitVec n) : lowBits x n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lowBits]
  simp [hi]

/-- Two linear maps that agree on the basis are equal. -/
theorem Linear.ext {n m : Nat} {f g : BitVec n → BitVec m} (hf : Linear f) (hg : Linear g)
    (h : ∀ i, i < n → f (BitVec.twoPow n i) = g (BitVec.twoPow n i)) (x : BitVec n) :
    f x = g x := by
  suffices ∀ k, k ≤ n → f (lowBits x k) = g (lowBits x k) by
    simpa [lowBits_self] using this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => simp only [lowBits]; rw [hf.map_zero, hg.map_zero]
  | succ k ih =>
    simp only [lowBits, hf _ _, hg _ _, ih (by omega)]
    split
    · rw [h k (by omega)]
    · rw [hf.map_zero, hg.map_zero]

end NoCompiler.Crc
