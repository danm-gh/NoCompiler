import NoCompiler.Tactic

/-!
# Equivalence with a goal closed by hand

**Proves**: `parity_l` (`mul a0, a0, a0; andi a0, a0, 1; ret`) and `parity_r` (`andi a0, a0, 1;
ret`), examples/rel/goals/parity_{l,r}.s linked at 0x11120, are equivalent on `a0`: from every
entry state, whenever both return, they return the same `a0` with the same memory
(`Rel.PartialEquiv`, the observation of the certificate `cert`).

**The workflow**: `nocompiler-rel prove parity_l.s:parity_l parity_r.s:parity_r --outs a0 --keep DIR`
proposes the certificate `cert` (no cut, no table) and reports the one condition its linear
arithmetic cannot decide, the low bit of `x·x`, as a goal: a list of literals no environment
satisfies (`hg_low_bit`). `nocompiler_equiv cert assuming [hg_low_bit]` checks the certificate
in the kernel with that goal assumed and leaves it as `residual_0` (`Rel.HandGoal`), closed here
by hand (`goal_unfold` turns it into a fact about machine words). Soundness: `Rel.checkVH_soundU`.
-/
namespace LeanExamples.Relational
open NoCompiler NoCompiler.Rel

def codeL : Code := ⟨0x11120#64, #[0x02a50533#32, 0x00157513#32, 0x00008067#32]⟩
def DL : Dom := [(0x11120, 12)]
def eL : Word := 0x11120

def codeR : Code := ⟨0x11120#64, #[0x00157513#32, 0x00008067#32]⟩
def DR : Dom := [(0x11120, 8)]
def eR : Word := 0x11120

/-- The certificate (`nocompiler-rel prove … --keep DIR`, `DIR/cert.lean`). -/
def cert : Cert := { outs := [10], zone := 0, fuel := 4096, search := false, table := [], pre := [], cuts := [] }

/-- The goal the checker cannot decide: `(a0 & 1) − (1 & a0·a0) = 0` fails for no `a0`. -/
def hg_low_bit : List (Tm × Bool) := [(.br .beq (.rop .add (.rop .and (.var 10) (.lit 0x1#64))
  (.rop .mul (.lit 0xffffffffffffffff#64) (.rop .and (.lit 0x1#64) (.rop .mul (.var 10) (.var 10)))))
  (.lit 0x0#64), false)]

/-- The low bit of a word's square is the low bit of the word. -/
theorem low_bit_sq (x : BitVec 64) : x &&& 1#64 = 1#64 &&& x * x := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#64).toNat = 1 := rfl
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_mul, h1, Nat.and_one_is_mod,
    Nat.one_and_eq_mod_two, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]

set_option nocompiler.autoResidual false in
theorem parity_equiv : PartialEquiv codeL DL eL codeR DR eR
    (fun s => cert.Pre s ∧ cert.Uni codeL DL codeR DR eR s) cert.obs := by
  nocompiler_equiv cert assuming [hg_low_bit]
  case residual_0 =>
    goal_unfold
    rw [← low_bit_sq] at h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    exact h (by generalize ρ.w 10 &&& 1#64 = y; bv_omega)

end LeanExamples.Relational
