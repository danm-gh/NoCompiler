import NoCompiler.ISA.AArch64.Machine
import NoCompiler.Rel.Checker.Gen.Check

/-
The vector registers in the AArch64 symbolic state (docs/specification/equivalence.md, "AArch64", "Vector
registers").

Register `vj` (j < 32) takes 17 slots from 64 on: its layout at `vL j`, then its lanes at
`vS j i`. The layout is the lane size the lanes are in, as a literal 8, 16 or 32; any other term
(the entry's `var`, a cut's `hv`) means 64. Lane `i` (i < 128 / size) is a word holding the
lane's bits zero-extended (`laneN`). So the entry state and a cut, whose slots from 64 on hold
unknown words, see each register as its two 64-bit halves.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-- The slot of `vj`'s layout. -/
def vL (j : Nat) : Nat := 64 + 17 * j

/-- The slot of `vj`'s lane `i`. -/
def vS (j i : Nat) : Nat := 64 + 17 * j + 1 + i

/-- The lane size a layout slot says. -/
def esOf : Tm → Nat
  | .lit w => if w = 8 then 8 else if w = 16 then 16 else if w = 32 then 32 else 64
  | _ => 64

/-- Lane `i` of size `e` of a 128-bit value, zero-extended to a word. -/
def laneN (v : BitVec 128) (e i : Nat) : Word := BitVec.ofNat 64 (v.toNat / 2 ^ (e * i) % 2 ^ e)

/-- The vector register `vj` of a state. -/
def vreg (s : Arm64.State) (j : Nat) : BitVec 128 := s.vregs.read (BitVec.ofNat 5 j)

/-- What a symbolic state's slots from 64 on say about the vector registers. -/
def VRep (ρ : Env) (regs : Nat → Tm) (s : Arm64.State) : Prop :=
  ∀ j, j < 32 → ∀ i, i < 128 / esOf (regs (vL j)) →
    (regs (vS j i)).W ρ = laneN (vreg s j) (esOf (regs (vL j))) i

/-- The words of the slots from 64 on at the entry and at a cut: each register's halves. -/
def vxw (s : Arm64.State) (r : Nat) : Word :=
  if 64 ≤ r ∧ (r - 64) / 17 < 32 ∧ 1 ≤ (r - 64) % 17 ∧ (r - 64) % 17 ≤ 2 then
    laneN (vreg s ((r - 64) / 17)) 64 ((r - 64) % 17 - 1)
  else 0

theorem esOf_nonlit {t : Tm} (h : ∀ w, t ≠ .lit w) : esOf t = 64 := by
  cases t <;> simp_all [esOf]

theorem VRep.init (ρ : Env) (regs : Nat → Tm) (s : Arm64.State)
    (h : ∀ r, 64 ≤ r → (∀ w, regs r ≠ .lit w) ∧ (regs r).W ρ = vxw s r) : VRep ρ regs s := by
  intro j hj i hi
  have hl := esOf_nonlit (h (vL j) (by unfold vL; omega)).1
  rw [hl] at hi ⊢
  rw [(h (vS j i) (by unfold vS; omega)).2]
  unfold vxw vS
  have h1 : (64 + 17 * j + 1 + i - 64) / 17 = j := by omega
  have h2 : (64 + 17 * j + 1 + i - 64) % 17 = 1 + i := by omega
  rw [h1, h2, if_pos (by omega)]
  congr 1; omega

/-- A state whose slots from 64 on and vector registers are those of another. -/
theorem VRep.congr {ρ : Env} {regs regs' : Nat → Tm} {s s' : Arm64.State} (h : VRep ρ regs s)
    (hr : ∀ r, 64 ≤ r → regs' r = regs r) (hv : s'.vregs = s.vregs) : VRep ρ regs' s' := by
  intro j hj i hi
  rw [hr (vL j) (by unfold vL; omega)] at hi ⊢
  rw [hr (vS j i) (by unfold vS; omega), show vreg s' j = vreg s j by simp [vreg, hv]]
  exact h j hj i hi

end NoCompiler.A64.Rel
