import NoCompiler.ISA.AArch64.Lower

namespace NoCompiler.A64.Lower

open Shared

def svc : Arm64.Instr := .system false 0#16

def isSvc : Arm64.Instr → Bool
  | .system false imm => imm == 0#16
  | _ => false

theorem eq_svc {i : Arm64.Instr} (h : isSvc i = true) : i = svc := by
  cases i <;> simp only [isSvc, Bool.false_eq_true] at h
  case system halt imm =>
    cases halt <;> simp [isSvc, svc] at h ⊢
    exact h

def svcOps : List Op := running ++ [.sys]

theorem run_svc (s : Arm64.State) :
    MOp.run sem svcOps (view s) =
      if s.status = .Running then (.trap (view s), []) else (.fault, []) := by
  rw [svcOps, running_run]
  split <;> rfl

def lowerWithSvc (i : Arm64.Instr) : Option (List Op) :=
  if isSvc i then some svcOps else lower i

def handoff (i : Arm64.Instr) (s : Arm64.State) : Option Arm64.State :=
  if isSvc i && decide (s.status = .Running) then some s else none

def instrOkWithSvc (P : Perm) (i : Arm64.Instr) (s : Arm64.State) : Prop :=
  if isSvc i then sysEnv.Ok P s else InstrOk P i s

/-- A64's SVC #0 hands off the pre-instruction state to the existing syscall
contract. Other system encodings remain outside this profile. -/
def isaWithSvc : IsaLowering 64 where
  State := Arm64.State
  Instr := Arm64.Instr
  R := Slot
  X := Opaque
  A := Arm64.State
  I := sem
  view := view
  unview := unview
  unview_view := unview_view
  exec := execute
  InstrOk := instrOkWithSvc
  handoff := handoff
  handoffOk := sysEnv.Ok
  lower := lowerWithSvc
  lower_exact i ops s h := by
    by_cases hi : isSvc i = true
    · simp [lowerWithSvc, hi] at h
      subst ops
      rw [eq_svc hi, run_svc]
      by_cases hs : s.status = .Running <;>
        simp [execute, svc, A64.exec, Arm64.execInstWithSvc, Arm64.noSyscalls,
          Arm64.State.setStatus, hs, Out.toOption]
    · have hl : lower i = some ops := by simpa [lowerWithSvc, hi] using h
      obtain ⟨_, hr, _⟩ := run_lower hl s
      rw [hr]
      by_cases hx : s.status = .Running ∧ (A64.exec i s).status = .Running <;>
        simp [execute, hx, Out.toOption]
  lower_access i ops s P h hn := by
    by_cases hi : isSvc i = true
    · simp [lowerWithSvc, hi] at h
      subst ops
      rw [run_svc] at hn ⊢
      by_cases hs : s.status = .Running
      · simp [instrOkWithSvc, handoff, hi, hs]
      · simp [hs] at hn
    · have hl : lower i = some ops := by simpa [lowerWithSvc, hi] using h
      obtain ⟨_, hr, hp⟩ := run_lower hl s
      rw [hr] at hn ⊢
      by_cases hx : (execute i s).isSome = true
      · simpa [instrOkWithSvc, handoff, hi] using hp hx P
      · simp [hx] at hn
  lower_sys i ops s h := by
    by_cases hi : isSvc i = true
    · simp [lowerWithSvc, hi] at h
      subst ops
      rw [run_svc]
      by_cases hs : s.status = .Running <;> simp [handoff, hi, hs, Out.handoff]
    · have hl : lower i = some ops := by simpa [lowerWithSvc, hi] using h
      obtain ⟨_, hr, _⟩ := run_lower hl s
      rw [hr]
      split <;> simp [handoff, hi, Out.handoff]

end NoCompiler.A64.Lower
