import NoCompiler.A64.Lower.MemoryValue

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
    aux := { s with regs := Arm64.RegFile.empty, sp := 0, pstate := {}, pc := 0,
                     mem := eraseBytes s.mem } }

def unview (m : MState 64 Slot Arm64.State) : Arm64.State :=
  { m.aux with
    regs := ⟨fun i => m.reg (.gpr i)⟩
    sp := m.reg .sp
    pstate := ⟨m.flags.n, m.flags.z, m.flags.c, m.flags.v⟩, pc := m.pc,
    mem := restoreBytes m.aux.mem m.mem }

theorem unview_view (s : Arm64.State) : unview (view s) = s := by
  have h : restoreBytes (eraseBytes s.mem) (A64.mem s) = s.mem := restore_erase s.mem
  cases s
  simp [unview, view, nzcv, Arm64.RegFile.read, h]

def sem : OpSem 64 Slot Opaque Arm64.State where
  accessOk s write a n := if write then s.mem.canWrite a n else s.mem.canRead a n
  storeAux s a n := s.setMem (storeMetadata s.mem a n)
  opSem
    | .running, _, f, s => ([if s.status = .Running then 1 else 0], f, s)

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

theorem run_setFlags (s : Arm64.State) (f : FlagExp 64 Slot) (ps : Arm64.PState)
    (h : f.eval (view s) = nzcv ps) :
    MOp.run sem [.setFlags f] (view s) = (.ok (view (s.setPState ps)), []) := by
  simp only [MOp.run_cons, MOp.exec1, MOp.step, h, seqR, MOp.run_nil, List.append_nil]
  rfl

def read : Arm64.Reg → Exp
  | .gpr i => if i = 31#5 then .lit 0 else .reg (.gpr i)
  | .sp => .reg .sp
  | .xzr => .lit 0

@[simp] theorem eval_read (s : Arm64.State) (r : Arm64.Reg) :
    (read r).eval (view s) = s.readReg64 r := by
  cases r <;> simp [read, view, VExp.eval, Arm64.State.readReg64, beq_iff_eq]
  split <;> simp_all [VExp.eval]

def writeSlot : Arm64.Reg → Option Slot
  | .gpr i => if i = 31#5 then none else some (.gpr i)
  | .sp => some .sp
  | .xzr => none

def write (r : Arm64.Reg) (e : Exp) : List Op :=
  (writeSlot r).elim [] fun d => [.setReg d e]

def put (m : MState 64 Slot Arm64.State) (r : Arm64.Reg) (v : Word) :
    MState 64 Slot Arm64.State :=
  (writeSlot r).elim m fun d => m.setReg d v

theorem run_write_raw (m : MState 64 Slot Arm64.State) (r : Arm64.Reg) (e : Exp) :
    MOp.run sem (write r e) m = (.ok (put m r (e.eval m)), []) := by
  cases h : writeSlot r <;>
    simp [write, put, h, MOp.run_cons, MOp.exec1, MOp.step, seqR]

theorem put_view (s : Arm64.State) (r : Arm64.Reg) (v : Word) :
    put (view s) r v = view (s.writeReg64 r v) := by
  cases r with
  | xzr => rfl
  | sp =>
    simp only [put, writeSlot, Option.elim_some, MState.setReg, view, Arm64.State.writeReg64,
      MState.mk.injEq, and_true]
    constructor
    · funext a
      cases a <;> rfl
    · rfl
  | gpr i =>
    by_cases h : i = 31#5
    · simp [put, writeSlot, h, Arm64.State.writeReg64]
    · have hb : (i == 31#5) = false := by simp [h]
      simp only [put, writeSlot, ite_eq_right h, Option.elim_some, Arm64.State.writeReg64,
        hb, Bool.false_eq_true, ↓reduceIte, MState.setReg, view, MState.mk.injEq, and_true]
      constructor
      · funext a
        cases a <;> simp [Arm64.RegFile.read, Arm64.RegFile.write]
      · rfl

theorem run_write (s : Arm64.State) (r : Arm64.Reg) (e : Exp) :
    MOp.run sem (write r e) (view s) = (.ok (view (s.writeReg64 r (e.eval (view s)))), []) := by
  rw [run_write_raw, put_view]

theorem put_scratch (m : MState 64 Slot Arm64.State) (r : Arm64.Reg) (saved v : Word) :
    put (m.setReg .scratch saved) r v = (put m r v).setReg .scratch saved := by
  have comm (d : Slot) (h : d ≠ .scratch) :
      (m.setReg .scratch saved).setReg d v = (m.setReg d v).setReg .scratch saved := by
    simp only [MState.setReg, MState.mk.injEq, and_true]
    funext slot
    by_cases hs : slot = .scratch
    · subst slot
      simp [Ne.symm h]
    · simp [hs]
  cases r with
  | gpr i => by_cases h : i = 31#5 <;> simp [put, writeSlot, h, comm]
  | sp => exact comm .sp (by decide)
  | xzr => rfl

theorem eval_read_scratch (s : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (read r).eval ((view s).setReg .scratch v) = s.readReg64 r := by
  cases r with
  | gpr i => by_cases h : i = 31#5 <;> simp [read, view, VExp.eval, MState.setReg,
      Arm64.State.readReg64, h]
  | sp => rfl
  | xzr => rfl

@[simp] theorem clear_scratch (s : Arm64.State) (v : Word) :
    ((view s).setReg .scratch v).setReg .scratch 0 = view s := by
  simp only [view, MState.setReg, MState.mk.injEq, and_true]
  funext r
  cases r <;> rfl

theorem view_setMem (s : Arm64.State) (m : Arm64.Memory) :
    view (s.setMem m) =
      { view s with
        mem := A64.Rel.view m
        aux := (view s).aux.setMem (eraseBytes m) } := rfl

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
