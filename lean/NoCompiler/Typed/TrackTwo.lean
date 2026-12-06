import NoCompiler.Typed.Track

/-!
# Writes from both ends (memset)

Compiled `memset` stores from the start and from the end of `d[0, n)` at once. `Written2` says
the prefix `d[0, c)` and the suffix `d[n − c2, n)` hold the pattern `G`, the rest of memory the
entry's; the two ranges may overlap (both say `G` there). A store extends either end, and once
`c + c2 ≥ n` the whole range is written (`Written2.full`).
-/
namespace NoCompiler.Typed.Track
open NoCompiler NoCompiler.Typed.Bytes

/-- `d[0, c)` and `d[n − c2, n)` hold the pattern, the rest is the entry memory. -/
def Written2 (m0 m : Word → Byte) (d : Word) (G : Nat → Byte) (c c2 n : Nat) : Prop :=
  ∀ p, m p = if (p - d).toNat < c ∨ (n - c2 ≤ (p - d).toNat ∧ (p - d).toNat < n)
    then G (p - d).toNat else m0 p

theorem Written2.zero (m0 : Word → Byte) (d : Word) (G : Nat → Byte) (n : Nat) :
    Written2 m0 m0 d G 0 0 n := by
  intro p
  rw [if_neg (by omega)]

/-- Both ends together cover the range: everything is written. -/
theorem Written2.full {m0 m : Word → Byte} {d : Word} {G : Nat → Byte} {c c2 n : Nat}
    (h : Written2 m0 m d G c c2 n) (hcov : n ≤ c + c2) (hc : c ≤ n) : Written m0 m d G n := by
  intro p
  rw [h p]
  by_cases h1 : (p - d).toNat < n
  · rw [if_pos (by omega), if_pos h1]
  · rw [if_neg (by omega), if_neg h1]

/-- A prefix alone is a two-ended write with an empty suffix. -/
theorem Written.two {m0 m : Word → Byte} {d : Word} {G : Nat → Byte} {c : Nat}
    (h : Written m0 m d G c) (n : Nat) : Written2 m0 m d G c 0 n := by
  intro p
  rw [h p]
  by_cases h1 : (p - d).toNat < c
  · rw [if_pos h1, if_pos (Or.inl h1)]
  · rw [if_neg h1, if_neg (by omega)]

/-- The base memory of a two-ended write: the entry memory with the suffix written so far. -/
def base2 (m0 : Word → Byte) (d : Word) (G : Nat → Byte) (c2 n : Nat) : Word → Byte :=
  fun p => if n - c2 ≤ (p - d).toNat ∧ (p - d).toNat < n then G (p - d).toNat else m0 p

end NoCompiler.Typed.Track
