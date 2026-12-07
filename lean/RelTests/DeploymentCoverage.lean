import NoCompiler.Deployment.Certificate
import RelTests.DeploymentFixtures

namespace NoCompiler.Deployment.Fixtures

private def emptySig : Typed.Sig := ⟨[],[],[],[],.tt,[],[],[],.tt,0,false,.returns⟩

example : Rel.sigPreOk emptySig [.br .beq (.var 2) (.lit (lowerStack rvLeft).sp)] = false :=
  by decide +kernel

example : A64.Rel.sigPreOk2 emptySig emptySig [.br .beq (.var 31) (.lit (lowerStack rvLeft).sp)] = false :=
  by decide +kernel

example : Rel.DagSig.sigInputOk emptySig (2,0,2) = false :=
  by decide +kernel

-- Transport permits independent symbolic shifts and preserves the stopping
-- boundary. The unre-based final addresses need not coincide.
private def toEnd (base : Nat) : Nat → Nat → Prop := fun _ next => next = base + 1
private def beforeEnd (base : Nat) : Nat → Prop := fun address => address < base + 1

private theorem atEnd {base start finish : Nat}
    (run : Core.Run (toEnd base) (beforeEnd base) start finish)
    (bound : start ≤ base + 1) : finish = base + 1 := by
  induction run with
  | done out => simp [beforeEnd] at out; omega
  | step _ step _ ih => exact ih (Nat.le_of_eq step)

private theorem translateRun {base start finish : Nat}
    (run : Core.Run (toEnd base) (beforeEnd base) start finish) (entry : start = base) :
    ∃ last, Core.Run (toEnd 0) (beforeEnd 0) 0 last ∧ finish = base + last := by
  apply Core.Run.simulate (stateRel := fun concrete abstract => concrete = base + abstract) _ _ run
  · simpa using entry
  · intro c a eq
    simp [beforeEnd]
    omega
  · intro c d a _ step _
    exact ⟨1, rfl, step⟩

example (leftBase rightBase finishL finishR : Nat)
    (left : Core.Run (toEnd leftBase) (beforeEnd leftBase) leftBase finishL)
    (right : Core.Run (toEnd rightBase) (beforeEnd rightBase) rightBase finishR) :
    finishL - leftBase = finishR - rightBase := by
  apply Core.transportEquiv
    (enterL := fun _ : Nat => 0) (enterR := fun _ => 0)
    (pre := fun _ => True) (obs := fun _ l r => l = r)
    (runL := Core.Run (toEnd 0) (beforeEnd 0))
    (runR := Core.Run (toEnd 0) (beforeEnd 0))
    (concreteL := fun s => Core.Run (toEnd s) (beforeEnd s) s)
    (concreteR := fun s => Core.Run (toEnd s) (beforeEnd s) s)
    (related := fun _ _ => True)
    (result := fun l₀ r₀ l r => l - l₀ = r - r₀) _ _ trivial left right
  · intro _ l r _ hl hr
    exact (atEnd hl (by decide)).trans (atEnd hr (by decide)).symm
  · intro l₀ r₀ _
    refine ⟨0, trivial, (fun l a => l = l₀ + a), (fun r b => r = r₀ + b), ?_, ?_, ?_⟩
    · exact fun _ run => translateRun run rfl
    · exact fun _ run => translateRun run rfl
    · intro l r a b hl hr same
      omega

end NoCompiler.Deployment.Fixtures
