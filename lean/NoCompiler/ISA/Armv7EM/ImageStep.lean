import NoCompiler.ISA.Armv7EM.Adequacy
import NoCompiler.Core.Composition

/-!
Permission-checked single steps and proof composition for mixed-width ARMv7E-M Thumb-2
instructions extracted from a linked ELF image.
-/
namespace NoCompiler.Armv7em

/-- A single permission-checked ARMv7E-M instruction step, with its memory frame. -/
theorem step_of_raw {prof : Profile} {c : Code} {P : Perm32} {D : Dom32} {pc : Addr32}
    {raw : RawInstr} {i : Instr} {s t : State}
    (hfetch : c.fetchRaw pc = some raw) (hdec : decodeRaw raw = some i)
    (hpc : s.pc = pc) (hD : D.mem pc) (hlive : s.halted = false)
    (hok : InstrOk prof P i s) (hex : exec prof i s = some t) :
    Reach prof c P D (· = t) s ∧ Frame P s.mem t.mem := by
  have hi : c.instr s.pc = some i := by
    simp [Code.instr, hpc, hfetch, hdec]
  have hst : Step prof c P s t := .exec hlive hi hok hex
  refine ⟨Core.Reach.one ⟨hpc ▸ hD, hlive⟩ ⟨t, hst⟩ (fun _ hs => (Step.det hst hs).symm),
    Step.frame hst⟩

/-- Lift a callee's `Exec` proof under smaller permission `PC` and domain `callee` into a caller's
    `Reach` proof under `P` and `caller` via `Core.Reach.call` and `Core.Reach.lift`. -/
theorem reach_of_call {prof : Profile} {c : Code} {P PC : Perm32} {caller callee : Dom32}
    {entry returned post : State → Prop} {s : State}
    (transfer : Reach prof c P caller entry s)
    (inside : callee.sub caller)
    (delegated : PC.le P)
    (body : ∀ u, entry u → Exec prof c PC callee returned u)
    (resume : ∀ u, ¬ InD callee u → returned u → Reach prof c P caller post u) :
    Reach prof c P caller post s := by
  refine Core.Reach.call transfer (fun u ⟨hd, hl⟩ => ⟨inside u.pc hd, hl⟩) ?_ resume
  intro u hu
  exact Core.Reach.lift (body u hu) (fun _ h => h)
    (fun _ _ hs => Step.mono delegated hs)
    (fun _ _ _ ⟨_, hs1⟩ hs2 => Step.restrict hs1 hs2)

end NoCompiler.Armv7em
