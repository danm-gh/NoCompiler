import NoCompiler.Core.Equiv

namespace NoCompiler.Generic

/-- An in-domain state satisfies its checked point invariant. -/
def PtInv {State : Type} (inD atPoint : State → Prop) (s : State) : Prop :=
  inD s → atPoint s

/-- Lift a checked entry and one-step preservation to arbitrary finite prefixes. -/
theorem reach_inv {State : Type} {step : State → State → Prop}
    {inD atPoint : State → Prop} {s t : State}
    (entry : PtInv inD atPoint s)
    (preserve : ∀ {u v}, inD u → step u v → atPoint u → PtInv inD atPoint v)
    (steps : Core.Steps step inD s t) : PtInv inD atPoint t := by
  induction steps with
  | refl => exact entry
  | step hd hs _ ih => exact ih (preserve hd hs (entry hd))

end NoCompiler.Generic
