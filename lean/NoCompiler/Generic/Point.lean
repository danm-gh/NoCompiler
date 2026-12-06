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

/-- The stack change at a concrete machine instruction. -/
inductive FrameMove {Frame State : Type} (Resume : Frame → Frame → State → Prop)
    (a : Frame) (s : State) : List Frame → Frame → List Frame → Prop where
  | stay (stack) : FrameMove Resume a s stack a stack
  | push (stack callee) : FrameMove Resume a s stack callee (a :: stack)
  | pop (stack caller) : Resume a caller s →
      FrameMove Resume a s (caller :: stack) caller stack
  | tail (stack callee) : FrameMove Resume a s stack callee stack

/-- Lift checked stack transitions to an invariant on concrete prefixes. -/
theorem reach_frames {State Frame : Type} {step : State → State → Prop}
    {inD : State → Prop} {atPoint : Frame → State → Prop}
    {suspended : Frame → List Frame → Prop} {resume : Frame → Frame → State → Prop}
    {root : Frame} {s t : State} (entry : atPoint root s) (initial : suspended root [])
    (preserve : ∀ {a stack u v}, inD u → step u v → atPoint a u →
      suspended a stack → inD v → ∃ b next, FrameMove resume a v stack b next ∧
        atPoint b v ∧ suspended b next)
    (steps : Core.Steps step inD s t) :
    PtInv inD (fun v => ∃ a stack, atPoint a v ∧ suspended a stack) t :=
  reach_inv (fun _ => ⟨root, [], entry, initial⟩)
    (fun hu hs ⟨_, _, hp, hk⟩ hv =>
      let ⟨b, next, _, hb, hn⟩ := preserve hu hs hp hk hv
      ⟨b, next, hb, hn⟩) steps

/-- Each suspended activation carries the evidence needed to resume it.
    Exit evidence is indexed by the activation whose return it describes. -/
inductive ReturnStack {State Frame : Type} (ready : Frame → Prop)
    (returned atPoint : Frame → State → Prop) (live inD : State → Prop) :
    Frame → List Frame → Prop where
  | root {active} (exit : ∀ s, returned active s → ¬ inD s) :
      ReturnStack ready returned atPoint live inD active []
  | pending {active caller rest} (callerReady : ready caller)
      (resume : ∀ s, returned active s → live s → atPoint caller s)
      (below : ReturnStack ready returned atPoint live inD caller rest) :
      ReturnStack ready returned atPoint live inD active (caller :: rest)

theorem ReturnStack.replace {State Frame : Type} {ready : Frame → Prop}
    {returned atPoint : Frame → State → Prop} {live inD : State → Prop}
    {a b : Frame} {stack : List Frame}
    (pending : ReturnStack ready returned atPoint live inD a stack)
    (exit : ∀ s, returned b s → returned a s) :
    ReturnStack ready returned atPoint live inD b stack := by
  cases pending with
  | root finish => exact .root fun s actual => finish s (exit s actual)
  | pending callerReady resume below =>
    exact .pending callerReady (fun s actual => resume s (exit s actual)) below

/-- Record each checked function with the domain computed from earlier entries. -/
def frameTable {Fn Dom : Type} (domain : Fn → List (Fn × Dom) → Dom)
    (prior : List (Fn × Dom)) : List Fn → List (Fn × Dom)
  | [] => prior
  | f :: fs => frameTable domain ((f, domain f prior) :: prior) fs

end NoCompiler.Generic
