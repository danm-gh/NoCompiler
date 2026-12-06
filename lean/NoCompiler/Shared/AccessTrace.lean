import NoCompiler.Shared.MOp

namespace NoCompiler.Shared

private theorem range_append {w : Nat} (allowed : BitVec w → Prop) (a : BitVec w)
    (m n : Nat) :
    (∀ i < m + n, allowed (a + BitVec.ofNat w i)) ↔
      (∀ i < m, allowed (a + BitVec.ofNat w i)) ∧
      (∀ i < n, allowed (a + BitVec.ofNat w m + BitVec.ofNat w i)) := by
  constructor
  · intro h
    refine ⟨fun i hi => h i (by omega), fun i hi => ?_⟩
    rw [add_ofNat_add]
    exact h (m + i) (by omega)
  · rintro ⟨hl, hr⟩ i hi
    by_cases hm : i < m
    · exact hl i hm
    · have he := hr (i - m) (by omega)
      rwa [add_ofNat_add, show m + (i - m) = i by omega] at he

/-- Permission for one contiguous read is equivalent to permission for its two pieces. -/
theorem Ev.read_append {w : Nat} (P : Perm w) (a : BitVec w) (m n : Nat) :
    (Ev.rd a (m + n)).allowedBy P ↔
      (Ev.rd a m).allowedBy P ∧ (Ev.rd (a + BitVec.ofNat w m) n).allowedBy P :=
  range_append P.readable a m n

/-- Permission for one contiguous write is equivalent to permission for its two pieces. -/
theorem Ev.write_append {w : Nat} (P : Perm w) (a : BitVec w) (m n : Nat) :
    (Ev.wr a (m + n)).allowedBy P ↔
      (Ev.wr a m).allowedBy P ∧ (Ev.wr (a + BitVec.ofNat w m) n).allowedBy P :=
  range_append P.writable a m n

end NoCompiler.Shared
