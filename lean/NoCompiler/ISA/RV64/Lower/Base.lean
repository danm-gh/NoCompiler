import NoCompiler.ISA.RV64.Step
import NoCompiler.Shared.MOp

/-!
RV64 lowering to the shared micro-operations (`Shared/MOp`, layer 1 of
`docs/implementation/layered-soundness.md`): the micro-operation state of an RV64 state and the RV64
opaque operations.

* Registers: `some r` is the architectural value of `r` (`State.reg`, so `x0` reads 0);
  `none` is a temporary of the lowering (0 outside a lowered run).
* `aux`: the raw content of the `x0` slot of `State.regs` (unobservable, kept so `view` is
  injective), the event trace and the exit status.
* Opaque operations: the RV64 operations the shared expressions do not state directly, run by
  the RV64 evaluation functions themselves (`Machine.lean`).
-/
namespace NoCompiler.RV64.Lower

open NoCompiler.Shared

abbrev Reg := Option NoCompiler.Reg
abbrev Aux := Word × List Event × Option Word

/-- RV64 operations run by `Machine.lean`'s own functions. -/
inductive Opaque where
  | r (op : ROp)
  | rw (op : RWOp)
  | u (op : UOp)
  | i (op : IOp) (imm : Word)
  | sh (op : ShOp) (n : Nat)
  | shw (op : ShWOp) (n : Nat)
  | addiw (imm : Word)

def Opaque.eval : Opaque → List Word → Word
  | .r op, [x, y] => evalR op x y
  | .rw op, [x, y] => evalRW op x y
  | .u op, [x] => evalU op x
  | .i op imm, [x] => evalI op x imm
  | .sh op n, [x] => evalSh op x n
  | .shw op n, [x] => evalShW op x n
  | .addiw imm, [x] => sext32 (x + imm)
  | _, _ => 0

def sem : OpSem 64 Reg Opaque Aux where
  opSem x vs flags aux := ([x.eval vs], flags, aux)

abbrev Op := MOp 64 Reg Opaque

def view (s : State) : MState 64 Reg Aux :=
  { reg := fun r => r.elim 0 s.reg, mem := s.mem, flags := {}, pc := s.pc,
    aux := (s.regs 0, s.trace, s.exit) }

def unview (m : MState 64 Reg Aux) : State :=
  { regs := fun r => if r = 0 then m.aux.1 else m.reg (some r), pc := m.pc, mem := m.mem,
    trace := m.aux.2.1, exit := m.aux.2.2 }

theorem unview_view (s : State) : unview (view s) = s := by
  cases s with
  | mk regs pc mem trace exit =>
    simp only [unview, view, Option.elim, State.reg, State.mk.injEq, and_true]
    funext r
    by_cases h : r = 0 <;> simp [h]

/-! ### Building blocks -/

def readReg (r : NoCompiler.Reg) : VExp 64 Reg := .reg (some r)

def next : Op := .setPc (.bin .add .pc (.lit 4))

/-- Write `e` to `rd` (nothing for `x0`). -/
def write (rd : NoCompiler.Reg) (e : VExp 64 Reg) : List Op :=
  if rd = 0 then [] else [.setReg (some rd) e]

/-- Write the opaque operation's result to `rd` (nothing for `x0`). -/
def writeOp (rd : NoCompiler.Reg) (x : Opaque) (srcs : List NoCompiler.Reg) : List Op :=
  if rd = 0 then [] else [.opaque x [some rd] (srcs.map some)]

/-- `t` is a multiple of 4. -/
def aligned4 (t : VExp 64 Reg) : CExp 64 Reg := .eq (.bin .and t (.lit 3)) (.lit 0)

/-! ### Lemmas about `view` -/

theorem next_run (s : State) :
    MOp.run sem [next] (view s) = (.ok (view (s.setPc (s.pc + 4))), []) := rfl

@[simp] theorem view_reg (s : State) (r : NoCompiler.Reg) : (view s).reg (some r) = s.reg r := rfl
@[simp] theorem view_tmp (s : State) : (view s).reg none = 0 := rfl
@[simp] theorem view_pc (s : State) : (view s).pc = s.pc := rfl
@[simp] theorem view_mem (s : State) : (view s).mem = s.mem := rfl

theorem view_setReg (s : State) (rd : NoCompiler.Reg) (v : Word) (h : rd ≠ 0) :
    (view s).setReg (some rd) v = view (s.setReg rd v) := by
  simp only [MState.setReg, view, State.setReg, h, ite_false]
  congr 1
  · funext r
    cases r with
    | none => simp
    | some r =>
      by_cases hr : r = rd
      · subst hr; simp [State.reg, h, State.upd]
      · by_cases h0 : r = 0
        · subst h0; simp [State.reg, hr]
        · simp [State.reg, State.upd, hr, h0]
  · simp [State.upd, Ne.symm h]

theorem view_setPc (s : State) (p : Word) : { view s with pc := p } = view (s.setPc p) := rfl

theorem view_setMem (s : State) (m : Word → Byte) :
    { view s with mem := m } = view (s.setMem m) := rfl

/-- Clearing the temporary of a view changes nothing. -/
theorem view_tmp_zero (s : State) : (view s).setReg none 0 = view s := by
  simp only [MState.setReg, view]
  congr 1
  funext r
  cases r <;> simp

/-- After a temporary is used and cleared, the state is a view again. -/
theorem view_clear (s : State) (v : Word) :
    ((view s).setReg none v).setReg none 0 = view s := by
  simp only [MState.setReg, view]
  congr 1
  funext r
  cases r <;> simp

theorem and3_eq_zero (t : Word) : (t &&& 3#64 = 0#64) ↔ aligned t 4 := by
  have h3 : (3 : Nat) = 2 ^ 2 - 1 := rfl
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at this
    rw [show (3 % 2 ^ 64 : Nat) = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (3 % 2 ^ 64 : Nat) = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact h

@[simp] theorem State.setReg_pc (s : State) (r : NoCompiler.Reg) (v : Word) : (s.setReg r v).pc = s.pc := by
  unfold State.setReg; split <;> rfl
@[simp] theorem State.setReg_mem (s : State) (r : NoCompiler.Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  unfold State.setReg; split <;> rfl

theorem nat_and63 (n : Nat) : n &&& 63 = n % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem and63_toNat (y : Word) : (y &&& 63#64).toNat = y.toNat % 64 := by
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 % 2 ^ 64 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

end NoCompiler.RV64.Lower
