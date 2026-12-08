/-
A Lean proof of the goal in `parity.lem`, named there with `(proof lean parity.lean
low_bit_parity)`. `prove … --lemmas parity.lem` checks that the theorem states that goal
(`hg_low_bit_ok : HandGoal hg_low_bit := @…low_bit_parity`). Standard axioms only, so the proof
also serves `--kernel`.
-/
import NoCompiler.Rel.Symbolic.HandGoal

open NoCompiler NoCompiler.Rel

/-- The low bit of a product of a word with itself is the low bit of the word. -/
theorem low_bit_sq (x : BitVec 64) : x &&& 1#64 = 1#64 &&& x * x := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#64).toNat = 1 := rfl
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_mul, h1, Nat.and_one_is_mod,
    Nat.one_and_eq_mod_two, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]

/-- The goal: `(a0 & 1) - (1 & a0 * a0) == 0` does not fail. -/
theorem low_bit_parity : HandGoal [(.br .beq (.rop .add (.rop .and (.var 10) (.lit 0x1#64))
    (.rop .mul (.lit 0xffffffffffffffff#64) (.rop .and (.lit 0x1#64) (.rop .mul (.var 10) (.var 10)))))
    (.lit 0x0#64), false)] := by
  goal_unfold
  rw [← low_bit_sq] at h
  simp only [beq_eq_false_iff_ne, ne_eq] at h
  exact h (by generalize ρ.w 10 &&& 1#64 = y; bv_omega)
