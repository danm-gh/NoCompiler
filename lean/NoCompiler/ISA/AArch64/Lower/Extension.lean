import NoCompiler.ISA.AArch64.Lower.Svc

namespace NoCompiler.A64.Lower

open Shared

def dot (d : Ext.Dot.Instr) : List Op :=
  [.opaque (.dot d) [] [], .setPc nextPc]

theorem run_dot (s : Arm64.State) (d : Ext.Dot.Instr) :
    MOp.run sem (dot d) (view s) = (.ok (view (Ext.Dot.exec d s)), []) := by
  simp only [dot, MOp.run_cons _ (.opaque ..), MOp.exec1, MOp.step, List.map_nil, sem,
    MState.setRegs, seqR, List.nil_append]
  rfl

def executeExt (i : Ext.Instr) (s : Arm64.State) : Option Arm64.State :=
  if s.status = .Running then some (Ext.exec i s) else none

def lowerExt : Ext.Instr → Option (List Op)
  | .dot d => some (running ++ dot d)

theorem run_ext {i : Ext.Instr} {code : List Op} (h : lowerExt i = some code) (s : Arm64.State) :
    MOp.run sem code (view s) =
      if s.status = .Running then (.ok (view (Ext.exec i s)), []) else (.fault, []) := by
  cases i with
  | dot d =>
    simp only [lowerExt, Option.some.injEq] at h
    subst code
    rw [running_run, run_dot]
    rfl

/-- Matches the instruction sum returned by A64.decodeAll. -/
def isaAll : IsaLowering 64 where
  State := Arm64.State
  Instr := Arm64.Instr ⊕ Ext.Instr
  R := Slot
  X := Opaque
  A := Arm64.State
  I := sem
  view := view
  unview := unview
  unview_view := unview_view
  exec
    | .inl i => execute i
    | .inr i => executeExt i
  InstrOk P
    | .inl i => instrOkWithSvc P i
    | .inr i => ExtOk P i
  handoff
    | .inl i => handoff i
    | .inr _ => fun _ => none
  handoffOk := sysEnv.Ok
  lower
    | .inl i => lowerWithSvc i
    | .inr i => lowerExt i
  lower_exact i _ s h := by
    cases i with
    | inl i => exact isaWithSvc.lower_exact i _ s h
    | inr i =>
      rw [run_ext h]
      by_cases hs : s.status = .Running <;> simp [executeExt, hs, Out.toOption]
  lower_access i _ s P h hn := by
    cases i with
    | inl i => exact isaWithSvc.lower_access i _ s P h hn
    | inr i =>
      rw [run_ext h]
      cases i
      by_cases hs : s.status = .Running <;> simp [hs, ExtOk, extAccess]
  lower_sys i _ s h := by
    cases i with
    | inl i => exact isaWithSvc.lower_sys i _ s h
    | inr i =>
      rw [run_ext h]
      by_cases hs : s.status = .Running <;> simp [hs, Out.handoff]

end NoCompiler.A64.Lower
