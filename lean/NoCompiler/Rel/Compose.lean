import NoCompiler.Core.Composition
import NoCompiler.Step
import NoCompiler.A64.Machine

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
