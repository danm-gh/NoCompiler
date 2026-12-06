import NoCompiler.A64.Machine
import NoCompiler.Shared.MOp

namespace NoCompiler.A64.Lower

open Shared

/-- The raw GPR slot 31 is retained for reconstruction. Architectural reads of
it, and of XZR, use a literal zero instead. -/
inductive Slot where
  | gpr (index : BitVec 5)
  | sp
  | scratch
  deriving DecidableEq

inductive Opaque where
  | running
  | addSubImm32Flags (op : Arm64.AddSubOp) (imm : Word)

/-- Keep the native memory representation and the state fields outside the
integer datapath in the auxiliary state. -/
def nzcv (ps : Arm64.PState) : Flags :=
  ⟨ps.n, ps.z, ps.c, ps.v, false⟩

def view (s : Arm64.State) : MState 64 Slot Arm64.State :=
  { reg := fun
      | .gpr i => s.regs.read i
      | .sp => s.sp
      | .scratch => 0
    mem := A64.mem s
    flags := nzcv s.pstate
    pc := s.pc
    aux := { s with regs := Arm64.RegFile.empty, sp := 0, pstate := {}, pc := 0 } }

def unview (m : MState 64 Slot Arm64.State) : Arm64.State :=
  { m.aux with
    regs := ⟨fun i => m.reg (.gpr i)⟩
    sp := m.reg .sp
    pstate := ⟨m.flags.n, m.flags.z, m.flags.c, m.flags.v⟩, pc := m.pc }

theorem unview_view (s : Arm64.State) : unview (view s) = s := by
  cases s
  rfl

def sem : OpSem 64 Slot Opaque Arm64.State where
  opSem
    | .running, _, f, s => ([if s.status = .Running then 1 else 0], f, s)
    | .addSubImm32Flags op y, xs, f, s =>
      let ps := (Arm64.evalAddSub .W32 op (xs.headD 0) y).2
      ([], ps.elim f nzcv, s)

@[simp] theorem sem_running (xs : List Word) (f : Flags) (s : Arm64.State) :
    sem.opSem .running xs f s = ([if s.status = .Running then 1 else 0], f, s) := rfl

abbrev Op := MOp 64 Slot Opaque
abbrev Exp := VExp 64 Slot
abbrev Cond := CExp 64 Slot

def running : List Op :=
  [.opaque .running [.scratch] [],
   .guard (.eq (.reg .scratch) (.lit 1)),
   .setReg .scratch (.lit 0)]

theorem running_run (ops : List Op) (s : Arm64.State) :
    MOp.run sem (running ++ ops) (view s) =
      if s.status = .Running then MOp.run sem ops (view s) else (.fault, []) := by
  by_cases h : s.status = .Running
  · have hclear :
        ((view s).setReg Slot.scratch 1).setReg Slot.scratch 0 = view s := by
      simp only [MState.setReg, view, MState.mk.injEq, and_true]
      funext r
      cases r <;> rfl
    simp [running, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
      seqR, MState.setRegs, h, show (view s).aux.status = s.status from rfl,
      show ∀ m : MState 64 Slot Arm64.State, ∀ v, (m.setReg .scratch v).reg .scratch = v from
        fun m v => by simp [MState.setReg]]
    change ((MOp.run sem ops _).1, (MOp.run sem ops _).2) = MOp.run sem ops (view s)
    change ((MOp.run sem ops (((view s).setReg .scratch 1).setReg .scratch 0)).1,
      (MOp.run sem ops (((view s).setReg .scratch 1).setReg .scratch 0)).2) = _
    rw [hclear]
  · simp [running, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
      seqR, MState.setRegs, MState.setReg, view, h]

def read : Arm64.Reg → Exp
  | .gpr i => if i = 31#5 then .lit 0 else .reg (.gpr i)
  | .sp => .reg .sp
  | .xzr => .lit 0

@[simp] theorem eval_read (s : Arm64.State) (r : Arm64.Reg) :
    (read r).eval (view s) = s.readReg64 r := by
  cases r <;> simp [read, view, VExp.eval, Arm64.State.readReg64, beq_iff_eq]
  split <;> simp_all [VExp.eval]

def readSlot : Arm64.Reg → Slot
  | .gpr i => if i = 31#5 then .scratch else .gpr i
  | .sp => .sp
  | .xzr => .scratch

@[simp] theorem view_readSlot (s : Arm64.State) (r : Arm64.Reg) :
    (view s).reg (readSlot r) = s.readReg64 r := by
  cases r with
  | gpr i => by_cases h : i = 31#5 <;> simp [readSlot, view, Arm64.State.readReg64, h]
  | sp => rfl
  | xzr => rfl

def write (r : Arm64.Reg) (e : Exp) : List Op :=
  match r with
  | .gpr i => if i = 31#5 then [] else [.setReg (.gpr i) e]
  | .sp => [.setReg .sp e]
  | .xzr => []

theorem run_write (s : Arm64.State) (r : Arm64.Reg) (e : Exp) :
    MOp.run sem (write r e) (view s) = (.ok (view (s.writeReg64 r (e.eval (view s)))), []) := by
  cases r with
  | xzr => rfl
  | sp =>
    simp only [write, MOp.run_cons, MOp.run_nil, MOp.exec1, MOp.step, seqR, List.append_nil]
    congr 2
    simp only [MState.setReg, view, Arm64.State.writeReg64, MState.mk.injEq, and_true]
    constructor
    · funext a
      cases a <;> rfl
    · rfl
  | gpr i =>
    by_cases h : i = 31#5
    · simp [write, h, Arm64.State.writeReg64]
    · simp only [write, ite_eq_right h, MOp.run_cons, MOp.run_nil, MOp.exec1, MOp.step, seqR,
        List.append_nil]
      have hb : (i == 31#5) = false := by simp [h]
      simp only [Arm64.State.writeReg64, hb, Bool.false_eq_true, ↓reduceIte]
      congr 2
      simp only [MState.setReg, view, MState.mk.injEq, and_true]
      constructor
      · funext a
        cases a <;> simp [Arm64.RegFile.read, Arm64.RegFile.write]
      · rfl

def nextPc : Exp := .bin .add .pc (.lit 4)
def target (off : Word) : Exp := .bin .add .pc (.lit off)

def width : Arm64.RegWidth → Exp → Exp
  | .W64, e => e
  | .W32, e => .bin .and e (.lit 0xffffffff)

theorem eval_width (m : MState 64 Slot Arm64.State) (w : Arm64.RegWidth) (e : Exp) :
    (width w e).eval m =
      match w with
      | .W64 => e.eval m
      | .W32 => ((e.eval m).truncate 32).zeroExtend 64 := by
  cases w
  · simp only [width, VExp.eval, BinOp.eval]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (e.eval m).toNat &&& (2 ^ 32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    rfl
  · rfl

end NoCompiler.A64.Lower
