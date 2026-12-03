import NoCompiler.Core.Composition
import NoCompiler.Step
import NoCompiler.A64.Sound.Call

/-! Equal decoding at a shared address gives the same permission-checked step in both images. -/

namespace NoCompiler.Rel

theorem step_iff_of_same_decode {L R : Code} {P : Perm} {s t : State}
    (same : L.instr s.pc = R.instr s.pc) : Step L P s t ↔ Step R P s t := by
  have go (a b : Code) (eq : a.instr s.pc = b.instr s.pc) (h : Step a P s t) : Step b P s t := by
    cases h with
    | exec live hi allowed hx => exact .exec live (eq ▸ hi) allowed hx
    | sys live hi allowed hx => exact .sys live (eq ▸ hi) allowed hx
  exact ⟨go L R same, go R L same.symm⟩

/-- Translate RV64's native reachability judgment to the common composition logic. -/
theorem reach_iff_core {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State} :
    Reach c P D Q s ↔ Core.Reach (Step c P) (fun t => D.mem t.pc) Q s := by
  constructor
  · intro h
    induction h with
    | done hq => exact .done hq
    | step hd hex _ ih => exact .step hd hex ih
  · intro h
    induction h with
    | done hq => exact .done hq
    | step hd hex _ ih => exact .step hd hex ih

/-- Run a callee checked under a smaller executable domain and resume the caller.
    The postcondition can carry saved registers, stack permissions and the link address. -/
theorem reach_of_call {c : Code} {P PC : Perm} {caller callee : Dom}
    {entry returned post : State → Prop} {s : State}
    (transfer : Reach c P caller entry s)
    (inside : callee.sub caller) (permissions : PC.le P)
    (body : ∀ u, entry u → Exec c PC callee returned u)
    (resume : ∀ u, Final callee u → returned u → Reach c P caller post u) :
    Reach c P caller post s := by
  refine reach_iff_core.mpr ((reach_iff_core.mp transfer).trans fun u hu => ?_)
  have calleeRun := reach_iff_core.mp (body u hu)
  refine (calleeRun.lift (fun v hv => inside v.pc hv) (fun _ _ h => h.mono permissions)
    (fun _ _ _ ⟨_, h⟩ h' => h.restrict h')).trans ?_
  rintro v ⟨outside, result⟩
  exact reach_iff_core.mp (resume v outside result)

/-- A shared derivation establishes the same exit postcondition for both RV64 images. -/
theorem exec_of_common_reach {L R : Code} {P : Perm} {DL DR : Dom}
    {Q : State → Prop} {s : State}
    (h : Core.CommonReach (Step L P) (Step R P)
      (fun t => DL.mem t.pc) (fun t => DR.mem t.pc) Q s)
    (exit : ∀ t, Q t → Final DL t ∧ Final DR t) : Exec L P DL Q s ∧ Exec R P DR Q s :=
  ⟨(reach_iff_core.mpr h.sound.1).mono (fun t hq => ⟨(exit t hq).1, hq⟩),
   (reach_iff_core.mpr h.sound.2).mono (fun t hq => ⟨(exit t hq).2, hq⟩)⟩

end NoCompiler.Rel

namespace NoCompiler.A64.Rel

/-- Compose the actual transfer, a callee using a delegated permission, and
    the caller continuation without unfolding the callee's proof. -/
theorem reach_of_call {c : Code} {P PC : Perm} {caller callee : Dom}
    {entry returned post : Arm64.State → Prop} {s : Arm64.State}
    (transfer : Reach c P caller entry s)
    (inside : callee.sub caller) (permissions : PC.le P)
    (body : ∀ u, entry u → Exec c PC callee returned u)
    (resume : ∀ u, ¬ InD callee u → returned u → Reach c P caller post u) :
    Reach c P caller post s :=
  transfer.trans fun u hu => (A64.Reach.lift (body u hu) permissions inside).trans
    fun v ⟨outside, result⟩ => resume v outside result

theorem step_iff_of_same_decode {L R : Code} {P : Perm} {s t : Arm64.State}
    (same : instrAt L s.pc = instrAt R s.pc) (ext : extAt L s.pc = extAt R s.pc) :
    Step L P s t ↔ Step R P s t := by
  have go (a b : Code) (eq : instrAt a s.pc = instrAt b s.pc)
      (ee : extAt a s.pc = extAt b s.pc) (h : Step a P s t) : Step b P s t := by
    cases h with
    | exec live hi allowed hx => exact .exec live (eq ▸ hi) allowed hx
    | ext live hi allowed hx => exact .ext live (ee ▸ hi) allowed hx
    | svc live hi allowed hx => exact .svc live (eq ▸ hi) allowed hx
  exact ⟨go L R same ext, go R L same.symm ext.symm⟩

/-- Replay a bounded loop using a proof for one iteration and an invariant over
    the two concrete AArch64 states. The invariant may carry selected vector lanes,
    scalar registers and memory facts without requiring equality of scratch state.
    The zero-iteration case must establish the actual exit on both sides. -/
theorem exec_of_loop {L R : Code} {PL PR : Perm} {DL DR : Dom}
    (inv : Nat → Arm64.State → Arm64.State → Prop)
    (iteration : ∀ n l r, inv (n + 1) l r →
      ∃ l' r', Reach L PL DL (· = l') l ∧ Reach R PR DR (· = r') r ∧ inv n l' r')
    (exit : ∀ l r, inv 0 l r → ¬ InD DL l ∧ ¬ InD DR r)
    {n : Nat} {l r : Arm64.State} (entry : inv n l r) :
    ∃ l' r', Exec L PL DL (· = l') l ∧ Exec R PR DR (· = r') r ∧ inv 0 l' r' := by
  obtain ⟨l', r', hl, hr, h⟩ := Core.pairedLoop inv iteration n l r entry
  obtain ⟨xl, xr⟩ := exit l' r' h
  exact ⟨l', r', hl.mono (fun _ eq => ⟨eq.symm ▸ xl, eq⟩),
                hr.mono (fun _ eq => ⟨eq.symm ▸ xr, eq⟩), h⟩

end NoCompiler.A64.Rel
