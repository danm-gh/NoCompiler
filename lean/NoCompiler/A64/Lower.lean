import NoCompiler.A64.Lower.Arithmetic
import NoCompiler.A64.Lower.Logic

namespace NoCompiler.A64.Lower

open Shared

def body : Arm64.Instr → Option (List Op)
  | .nop => some [.setPc nextPc]
  | .b off => some [.setPc (target off)]
  | .bl off => some (write Arm64.Reg.lr nextPc ++ [.setPc (target off)])
  | .br r | .ret r => some [.setPc (read r)]
  | .blr r => some (blr r)
  | .bCond c off => some (jumpIf (condition c) off)
  | .cbz w nz r off => some (jumpIf (testZero w nz r) off)
  | .tbz _ nz r bit off => some (jumpIf (testBit nz r bit) off)
  | .logicalImm w op rd rn mask => some (logical w op rd rn (.lit mask))
  | .logicalShift w op rd rn rm kind n => some (logical w op rd rn (shift w (read rm) kind n))
  | .addSubShift w op rd rn rm kind n => some (addSub w op rd rn (shift w (read rm) kind n))
  | .addSubExt w op rd rn rm ext n => some (addSub w op rd rn (extendShift w rm ext n))
  | .addSubImm w op rd rn imm sh => some (addSubImm w op rd rn imm sh)
  | .moveWide w op rd imm hw => some (moveWide w op rd imm hw)
  | _ => none

def lower (i : Arm64.Instr) : Option (List Op) :=
  (body i).map (running ++ ·)

/-- Match the running-state premises of the ordinary A64 step. -/
def execute (i : Arm64.Instr) (s : Arm64.State) : Option Arm64.State :=
  if s.status = .Running ∧ (A64.exec i s).status = .Running then some (A64.exec i s)
  else none

theorem body_run {i : Arm64.Instr} {ops : List Op} (h : body i = some ops) (s : Arm64.State) :
    MOp.run sem ops (view s) = (.ok (view (A64.exec i s)), []) := by
  cases i <;> simp only [body, Option.some.injEq] at h <;> try contradiction
  all_goals subst ops
  all_goals first
    | exact run_blr ..
    | exact run_moveWide ..
    | exact run_addSubImm ..
    | exact run_addSubShift ..
    | exact run_addSubExt ..
    | exact run_logicalImm ..
    | exact run_logicalShift ..
    | simp [MOp.run_append, run_write, run_pc, run_jumpIf, eval_testZero, eval_testBit,
        A64.exec, Arm64.execInstWithSvc, seqR, nextPc, target, VExp.eval, BinOp.eval]
      <;> rfl

private theorem body_status {i : Arm64.Instr} {ops : List Op} (h : body i = some ops)
    (s : Arm64.State) : (A64.exec i s).status = s.status := by
  cases i <;> simp only [body] at h <;> try contradiction
  all_goals simp only [A64.exec, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execAddSubImm,
    Arm64.execAddSubShift, Arm64.execAddSubExt,
    Arm64.execLogicalImm, Arm64.execLogicalShift, Arm64.State.setPState, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC]
  all_goals repeat' first | rfl | split

private theorem body_perm {i : Arm64.Instr} {ops : List Op} (h : body i = some ops)
    (P : Perm) (s : Arm64.State) : InstrOk P i s := by
  cases i <;> simp only [body] at h <;> try contradiction
  all_goals exact True.intro

theorem run_lower {i : Arm64.Instr} {ops : List Op} (h : lower i = some ops) (s : Arm64.State) :
    MOp.run sem ops (view s) =
      (if s.status = .Running then .ok (view (A64.exec i s)) else .fault, []) := by
  cases hb : body i with
  | none => simp [lower, hb] at h
  | some code =>
    simp [lower, hb] at h
    subst ops
    rw [running_run, body_run hb]
    split <;> rfl

def isa : IsaLowering 64 where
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
  InstrOk := InstrOk
  handoff := fun _ _ => none
  lower := lower
  lower_exact i _ s h := by
    have hstatus : (A64.exec i s).status = s.status := by
      cases hb : body i with
      | none => simp [lower, hb] at h
      | some code => exact body_status hb s
    rw [run_lower h]
    by_cases hs : s.status = .Running <;> simp [execute, hs, hstatus, Out.toOption]
  lower_access i _ s P h _ := by
    rw [run_lower h]
    simp only [List.not_mem_nil, false_implies, implies_true, iff_true]
    cases hb : body i with
    | none => simp [lower, hb] at h
    | some code => exact body_perm hb P s
  lower_sys _ _ s h := by
    rw [run_lower h]
    by_cases hs : s.status = .Running <;> simp [hs, Out.handoff]

end NoCompiler.A64.Lower
