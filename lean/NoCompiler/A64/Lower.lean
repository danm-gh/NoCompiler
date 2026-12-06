import NoCompiler.A64.Lower.Arithmetic
import NoCompiler.A64.Lower.Logic
import NoCompiler.A64.Lower.Memory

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

def memoryBody : Arm64.Instr → Option (List Op)
  | .ldr w size signed rt addr => some (load w size signed rt addr)
  | .str size rt addr => some (store size rt addr)
  | _ => none

def lower (i : Arm64.Instr) : Option (List Op) :=
  (memoryBody i <|> body i).map (running ++ ·)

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

private theorem ldr_status (s : Arm64.State) (w size signed rt addr) :
    (A64.exec (.ldr w size signed rt addr) s).status = .Running ↔
      s.status = .Running ∧
        (Arm64.checkAddrSPAligned s addr && s.mem.canRead (A64.ea s addr) size.bytes) = true := by
  simp only [A64.exec, Arm64.execInstWithSvc, Arm64.execLdr, A64.ea, Bool.and_eq_true]
  by_cases hsp : Arm64.checkAddrSPAligned s addr = true <;> simp [hsp, Arm64.State.setStatus]
  by_cases hp : s.mem.canRead (Arm64.evalAddrMode s addr).1 size.bytes = true <;>
    simp [hp, Arm64.State.setStatus, Arm64.State.advancePC, Arm64.State.writeReg,
      Arm64.State.writeReg64]
  split <;> rfl

private theorem str_status (s : Arm64.State) (size rt addr) :
    (A64.exec (.str size rt addr) s).status = .Running ↔
      s.status = .Running ∧
        (Arm64.checkAddrSPAligned s addr && s.mem.canWrite (A64.ea s addr) size.bytes) = true := by
  simp only [A64.exec, Arm64.execInstWithSvc, Arm64.execStr, A64.ea, Bool.and_eq_true]
  by_cases hsp : Arm64.checkAddrSPAligned s addr = true <;> simp [hsp, Arm64.State.setStatus]
  by_cases hp : s.mem.canWrite (Arm64.evalAddrMode s addr).1 size.bytes = true <;>
    simp [hp, Arm64.State.setStatus, Arm64.State.setMem, Arm64.State.advancePC,
      Arm64.State.writeReg64]
  split <;> rfl

/-- The exact result of an available lowering. On success the trace carries all
ordinary accesses. The scalar memory operations fail before any access. -/
theorem run_lower {i : Arm64.Instr} {ops : List Op} (h : lower i = some ops) (s : Arm64.State) :
    ∃ trace : List (Ev 64),
      MOp.run sem ops (view s) =
        (if (execute i s).isSome then .ok (view (A64.exec i s)) else .fault, trace) ∧
      ((execute i s).isSome = true →
        ∀ P : Perm, InstrOk P i s ↔ ∀ e ∈ trace, e.allowedBy P) := by
  cases hm : memoryBody i with
  | none =>
    cases hb : body i with
    | none => simp [lower, hm, hb] at h
    | some code =>
      simp [lower, hm, hb] at h
      subst ops
      refine ⟨[], ?_, ?_⟩
      · rw [running_run, body_run hb]
        by_cases hs : s.status = .Running <;> simp [execute, body_status hb s, hs]
      · intro _ P
        simpa using body_perm hb P s
  | some code =>
    simp [lower, hm] at h
    subst ops
    rw [running_run]
    by_cases hs : s.status = .Running
    · simp only [hs, ↓reduceIte]
      cases i <;> simp only [memoryBody, Option.some.injEq] at hm <;> try contradiction
      case ldr w size signed rt addr =>
        subst code
        rw [run_load]
        simp only [execute, ldr_status, hs, true_and]
        by_cases ha : (Arm64.checkAddrSPAligned s addr &&
            s.mem.canRead (A64.ea s addr) size.bytes) = true
        · refine ⟨[.rd (A64.ea s addr) size.bytes], ?_, ?_⟩
          · simp [ha]
          · intro _ P
            simp only [List.mem_singleton]
            exact ⟨fun hp _ he => he ▸ hp, fun hp => hp _ rfl⟩
        · exact ⟨[], by simp [ha], by simp [ha]⟩
      case str size rt addr =>
        subst code
        rw [run_store]
        simp only [execute, str_status, hs, true_and]
        by_cases ha : (Arm64.checkAddrSPAligned s addr &&
            s.mem.canWrite (A64.ea s addr) size.bytes) = true
        · refine ⟨[.wr (A64.ea s addr) size.bytes], ?_, ?_⟩
          · simp [ha]
          · intro _ P
            simp only [List.mem_singleton]
            exact ⟨fun hp _ he => he ▸ hp, fun hp => hp _ rfl⟩
        · exact ⟨[], by simp [ha], by simp [ha]⟩
    · exact ⟨[], by simp [hs, execute], by simp [hs, execute]⟩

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
    obtain ⟨_, hr, _⟩ := run_lower h s
    rw [hr]
    by_cases hs : s.status = .Running ∧ (A64.exec i s).status = .Running <;>
      simp [execute, hs, Out.toOption]
  lower_access i _ s P h hnf := by
    obtain ⟨_, hr, hp⟩ := run_lower h s
    rw [hr] at hnf ⊢
    by_cases hx : (execute i s).isSome = true
    · exact hp hx P
    · simp [hx] at hnf
  lower_sys _ _ s h := by
    obtain ⟨_, hr, _⟩ := run_lower h s
    rw [hr]
    split <;> rfl

end NoCompiler.A64.Lower
