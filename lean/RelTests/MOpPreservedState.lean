import NoCompiler.Generic.Rel.Invariant
import NoCompiler.ISA.Armv7EM.Rel.Main

namespace RelTests.MOpPreservedState

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Generic.Rel

private def running (s : Armv7em.State) : Prop := s.halted = false

private theorem unchangedAtPc (s : Armv7em.State) (pc : Word) :
    running ((Armv7em.Rel.mach .base).setPc s pc) ↔ running s := Iff.rfl

private theorem runningSymbolic :
    Sym (withInvariant (Armv7em.Rel.mach .base) running unchangedAtPc) (Armv7em.Rel.isa .base) := by
  have hs := Armv7em.Rel.sym_sound .base
  apply sym_withInvariant hs unchangedAtPc
  intro code ld ρ σ s t pc hld hrep hpc hret huf hstep hrepresented _
  have h := hs.sound code ld ρ σ s t pc hld hrep hpc hret huf hstep
  cases hres : (Armv7em.Rel.isa .base).sym code ld pc σ with
  | next q =>
    simp only [hres, Covers] at h
    exact h.2.1
  | fork cond left right =>
    simp only [hres, Covers] at h
    exact h.elim (fun hp => hp.2.2.1) (fun hp => hp.2.2.1)
  | dead => simp [hres, represented] at hrepresented
  | stuck => simp [hres, represented] at hrepresented

#print axioms NoCompiler.Generic.Rel.sym_withInvariant
#print axioms NoCompiler.Generic.Rel.finalWithInvariant
#print axioms runningSymbolic

end RelTests.MOpPreservedState
