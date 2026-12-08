import NoCompiler.Rel.Composition.LinkedBranch

open NoCompiler NoCompiler.Rel
namespace LinkedBranchTests

private def left : Code := ⟨0x1000, #[0x00000463]⟩
private def right : Code := ⟨0x2800, #[0x00000663]⟩

-- The taken edge moves differently from the instruction and its fallthrough.
private def links (l r : Word) : Prop :=
  (l = 0x1004 ∧ r = 0x2804) ∨ (l = 0x1008 ∧ r = 0x280c)

example : LinkedBranch.Corresponds links left right 0x1000 0x2800 .beq 0 0 8 12 :=
  LinkedBranch.Corresponds.ofWords (lw := 0x00000463) (rw := 0x00000663) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)

-- Matching operands are insufficient if the candidate's target is wrong.
example (h : LinkedBranch.Corresponds links left
    ⟨0x2800, #[0x00000463]⟩ 0x1000 0x2800 .beq 0 0 8 8) : False := by
  have invalid : ¬ links 0x1008 0x2808 := by unfold links; decide +kernel
  exact invalid h.taken

#print axioms LinkedBranch.Corresponds.step
end LinkedBranchTests
