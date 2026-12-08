import NoCompiler.Rel.Symbolic.DagNSound
import NoCompiler.ISA.AArch64.Rel.DagSound

namespace RelTests.DagBounds

open NoCompiler
open NoCompiler.Rel.Dag (Lin)

-- Each wrapper still reduces to its previous calculation, for every table and linear form.
example (T : Rel.DagN.Tab) (l : Lin) :
    Rel.DagN.linBound T l =
      (let s := l.c.toNat + (l.t.map fun p => p.2.toNat * Rel.DagN.bndAt T p.1).sum
       if s < 2 ^ 64 then s else Rel.DagN.TOP) := rfl

example (B : Array Nat) (l : Lin) :
    A64.Rel.Dag.linUb B l =
      (let s := l.c.toNat + (l.t.map fun p => p.2.toNat * B.getD p.1 A64.Rel.Dag.top).sum
       if s < 2 ^ 64 then s else A64.Rel.Dag.top) := rfl

private def table : Rel.DagN.Tab := #[(.entry 0, 3), (.entry 1, 5)]
private def bounds : Array Nat := #[3, 5]

private abbrev both (l : Lin) (expected : Nat) : Prop :=
  Rel.DagN.linBound table l = expected ∧ A64.Rel.Dag.linUb bounds l = expected

example : both ⟨7, [(0, 2), (1, 4)]⟩ 33 := by decide +kernel
example : both ⟨7, [(2, 1)]⟩ (2 ^ 64 - 1) := by decide +kernel
example : both ⟨-2, [(0, 1)]⟩ (2 ^ 64 - 1) := by decide +kernel
example : both ⟨-4, [(0, 1)]⟩ (2 ^ 64 - 1) := by decide +kernel
example : both ⟨-5, [(0, 1)]⟩ (2 ^ 64 - 2) := by decide +kernel

end RelTests.DagBounds
