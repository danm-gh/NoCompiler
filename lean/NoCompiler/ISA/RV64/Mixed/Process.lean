import NoCompiler.ISA.RV64.Mixed

namespace NoCompiler.Rel.RV64Mixed

/-- Linux user-mode execution for a mixed-width image. The integer and
floating-point instruction step remains deterministic. An ordinary ECALL
uses the same nondeterministic Sys relation as the ordinary RV64 model. -/
inductive ProcessStep (image : Image) (P : Perm) : State → State → Prop
  | machine {s t : State} : Step image P s t → ProcessStep image P s t
  | syscall {s : State} {t : NoCompiler.State} :
      image.fetch s.integer.pc = some (.ordinary, 0x00000073) →
      s.integer.exit = none → SysOk P s.integer → Sys s.integer t →
      ProcessStep image P s {s with integer := t}

theorem Step.notSyscall {image : Image} {P : Perm} {s t : State}
    (step : Step image P s t) :
    image.fetch s.integer.pc ≠ some (.ordinary, 0x00000073) := by
  intro syscall
  cases step with
  | exec fetched decoded _ _ run =>
    cases Option.some.inj (fetched.symm.trans syscall)
    have ecall : decodeFetched (.ordinary, 0x00000073) = some (.integer .ecall) := by decide +kernel
    cases Option.some.inj (decoded.symm.trans ecall)
    have no : NoCompiler.Rel.RV64Mixed.exec .ordinary (.integer .ecall) s = none := by
      simp [NoCompiler.Rel.RV64Mixed.exec, execInteger, NoCompiler.exec]
    change NoCompiler.Rel.RV64Mixed.exec .ordinary (.integer .ecall) s = some t at run
    rw [no] at run
    cases run

theorem ProcessStep.restrictMachine {image : Image} {P : Perm} {s t u : State}
    (eligible : Step image P s t) (step : ProcessStep image P s u) : Step image P s u := by
  cases step with
  | machine h => exact h
  | syscall fetch _ _ _ => exact False.elim (eligible.notSyscall fetch)

theorem Step.live {image : Image} {P : Perm} {s t : State}
    (step : Step image P s t) : s.integer.exit = none := by
  cases step with
  | exec _ _ live _ _ => exact live

def ProcessIn (dom : Dom) (s : State) : Prop :=
  dom.mem s.integer.pc ∧ s.integer.exit = none

/-- A checked computational region can be used inside Linux process
execution without a fresh proof. At each stepping state its original
step rules out an ECALL, so every process step is already covered. -/
theorem liftProcess {image : Image} {P : Perm} {dom : Dom} {s : State} {Q : State → Prop}
    (run : Reach image P dom Q s) : Core.Reach (ProcessStep image P) (ProcessIn dom) Q s := by
  induction run with
  | done done => exact .done done
  | step inside successor _ ih =>
    obtain ⟨t, step⟩ := successor
    refine .step ⟨inside, step.live⟩ ⟨t, .machine step⟩ ?_
    intro u next
    exact ih u (next.restrictMachine step)


theorem liftProcessExec {image : Image} {P : Perm} {dom : Dom} {s : State} {Q : State → Prop}
    (run : Core.Exec (Step image P) (fun t => dom.mem t.integer.pc) Q s) :
    Core.Exec (ProcessStep image P) (ProcessIn dom) Q s :=
  (liftProcess run).mono (fun _ ⟨outside, post⟩ => ⟨fun inside => outside inside.1, post⟩)

end NoCompiler.Rel.RV64Mixed
