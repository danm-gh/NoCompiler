/-! Target-independent entry state construction. A target's deployment
contract determines which independent environment choices are legal. -/
namespace NoCompiler.Deployment

structure Target (Input Choice State : Type) where
  legal : Input → Choice → Prop
  initial : Input → Choice → State

def Target.Covers (target : Target Input Choice State) (pre : Input → State → Prop) : Prop :=
  ∀ input choice, target.legal input choice → pre input (target.initial input choice)

theorem Target.Covers.weaken {target : Target Input Choice State} {p q : Input → State → Prop}
    (h : target.Covers p) (implies : ∀ a s, p a s → q a s) : target.Covers q :=
  fun a c legal => implies a _ (h a c legal)

/-- Establish coverage for a supported logical input with at least one legal
handoff. The witness prevents a rejected image from satisfying this contract
by quantifying over an empty set of placements. Coverage still ranges over
every legal placement. -/
def Target.CoversInput (target : Target Input Choice State) (input : Input)
    (pre : State → Prop) : Prop :=
  (∃ choice, target.legal input choice) ∧
    ∀ choice, target.legal input choice → pre (target.initial input choice)

/-- A platform-specific handoff specification refines the entry model.
The direction matters: every actual handoff must have a legal model choice
that constructs that state. A trace exhibiting one legal choice is insufficient. -/
def Target.RepresentsHandoffs (target : Target Input Choice State)
    (handoff : Input → State → Prop) : Prop :=
  ∀ input state, handoff input state →
    ∃ choice, target.legal input choice ∧ target.initial input choice = state

/-- Transfer a checked entry requirement to a concrete deployment handoff.
An explicit actual handoff witness also rules out vacuity for this input. -/
theorem Target.coveredHandoffs {target : Target Input Choice State}
    {handoff : Input → State → Prop} {input : Input} {pre : State → Prop}
    (represents : target.RepresentsHandoffs handoff)
    (existsHandoff : ∃ state, handoff input state)
    (covers : ∀ choice, target.legal input choice → pre (target.initial input choice)) :
    target.CoversInput input pre ∧ ∀ state, handoff input state → pre state := by
  obtain ⟨s, hs⟩ := existsHandoff
  obtain ⟨choice, legal, _⟩ := represents input s hs
  refine ⟨⟨⟨choice, legal⟩, covers⟩, ?_⟩
  intro state actual
  obtain ⟨w, hw, rfl⟩ := represents input state actual
  exact covers w hw

end NoCompiler.Deployment
