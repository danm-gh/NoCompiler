import NoCompiler.A64.Lower.Control
import NoCompiler.A64.Lower.Shift

namespace NoCompiler.A64.Lower

open Shared

def logicalValue (op : Arm64.LogicalOp) (x y : Exp) : Exp :=
  match op with
  | .AND | .ANDS => .bin .and x y
  | .BIC | .BICS => .bin .and x (.not y)
  | .ORR => .bin .or x y
  | .ORN => .bin .or x (.not y)
  | .EOR => .bin .xor x y
  | .EON => .bin .xor x (.not y)

def logicalFlags (w : Arm64.RegWidth) (op : Arm64.LogicalOp) (raw : Exp) : List Op :=
  match op with
  | .ANDS | .BICS =>
    let top := match w with | .W64 => raw | .W32 => shl raw 32
    [.setFlags (.set (.slt top (.lit 0#64)) (.eq (width w raw) (.lit 0#64)) (.not .tt) (.not .tt))]
  | _ => []

def logical (w : Arm64.RegWidth) (op : Arm64.LogicalOp) (rd rn : Arm64.Reg) (y : Exp) :
    List Op :=
  let raw := logicalValue op (width w (read rn)) y
  logicalFlags w op raw ++ (write rd (width w raw) ++ [.setPc nextPc])

private def flagWrite (s : Arm64.State) (ps : Option Arm64.PState) : Arm64.State :=
  match ps with
  | some p => s.setPState p
  | none => s

private theorem logic_flags (m : MState 64 Slot Arm64.State) (w : Arm64.RegWidth)
    (raw : Exp) (hq : m.flags.q = false) :
    let top := match w with | .W64 => raw | .W32 => shl raw 32
    let f := FlagExp.set (.slt top (.lit 0#64)) (.eq (width w raw) (.lit 0#64)) (.not .tt) (.not .tt)
    f.eval m = nzcv (match w with
      | .W32 => ⟨((raw.eval m).truncate 32).msb, (raw.eval m).truncate 32 == 0#32, false, false⟩
      | .W64 => ⟨(raw.eval m).msb, raw.eval m == 0#64, false, false⟩) := by
  have shift_msb (x : Word) : (x <<< 32).msb = (x.truncate 32).msb := by
    rw [BitVec.msb_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.msb_setWidth]
    rfl
  have narrow_zero (x : BitVec 32) : (x.zeroExtend 64 == 0#64) = (x == 0#32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    apply Iff.intro
    · intro h
      have hh := congrArg (BitVec.truncate 32) h
      simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend] using hh
    · rintro rfl
      rfl
  cases w <;> simp only [FlagExp.eval, CExp.eval, eval_shl, eval_width, VExp.eval,
    Bool.not_true, show min 32 64 = 32 by decide, BitVec.slt_zero_eq_msb, shift_msb,
    narrow_zero, hq, nzcv]

private theorem run_setFlags (s : Arm64.State) (f : FlagExp 64 Slot) (ps : Arm64.PState)
    (h : f.eval (view s) = nzcv ps) :
    MOp.run sem [.setFlags f] (view s) = (.ok (view (s.setPState ps)), []) := by
  simp only [MOp.run_cons, MOp.exec1, MOp.step, h, seqR, MOp.run_nil, List.append_nil]
  rfl

private theorem logical_flags_run (s : Arm64.State) (w op rn) (y : Exp) :
    let raw := logicalValue op (width w (read rn)) y
    MOp.run sem (logicalFlags w op raw) (view s) =
      (.ok (view (flagWrite s (Arm64.evalLogical w op (s.readReg w rn)
        (y.eval (view s)) s.pstate).2)), []) := by
  cases w <;> cases op <;> simp only [logicalFlags, Arm64.evalLogical, flagWrite]
  case W32.ANDS | W32.BICS | W64.ANDS | W64.BICS =>
    apply run_setFlags
    first | rw [logic_flags (view s) .W32 _ rfl] | rw [logic_flags (view s) .W64 _ rfl]
    simp only [logicalValue, eval_width, VExp.eval, BinOp.eval, eval_read,
      Arm64.State.readReg, Arm64.State.readReg32]
  all_goals exact MOp.run_nil sem (view s)

private theorem logical_result (s : Arm64.State) (w op rn) (y : Exp) :
    (width w (logicalValue op (width w (read rn)) y)).eval (view s) =
      (Arm64.evalLogical w op (s.readReg w rn) (y.eval (view s)) s.pstate).1 := by
  cases w <;> cases op <;>
    simp [logicalValue, eval_width, VExp.eval, BinOp.eval, Arm64.evalLogical,
      Arm64.State.readReg, Arm64.State.readReg32]

theorem run_logical (s : Arm64.State) (w op rd rn) (y : Exp)
    (hy : ∀ ps, y.eval (view (s.setPState ps)) = y.eval (view s)) :
    MOp.run sem (logical w op rd rn y) (view s) =
      (.ok (view (let r := Arm64.evalLogical w op (s.readReg w rn) (y.eval (view s)) s.pstate
                  (flagWrite (s.writeReg w rd r.1) r.2).advancePC)), []) := by
  have he (ps : Arm64.PState) : (s.setPState ps).readReg w rn = s.readReg w rn := by
    cases w <;> cases rn <;> rfl
  simp only [logical, MOp.run_append, logical_flags_run, seqR, List.nil_append, run_write,
    run_pc, logical_result]
  generalize h : (Arm64.evalLogical w op (s.readReg w rn) (y.eval (view s)) s.pstate).2 = p
  have hval : (Arm64.evalLogical w op ((flagWrite s p).readReg w rn)
      (y.eval (view (flagWrite s p))) (flagWrite s p).pstate).1 =
        (Arm64.evalLogical w op (s.readReg w rn) (y.eval (view s)) s.pstate).1 := by
    cases p with
    | none => rfl
    | some ps =>
      simp only [flagWrite, he, hy]
      cases w <;> cases op <;> rfl
  rw [hval]
  cases p <;> cases w <;> cases op <;>
    simp [flagWrite, Arm64.evalLogical, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPState,
      Arm64.State.advancePC, Arm64.State.setPC, nextPc, VExp.eval, BinOp.eval, view] <;> rfl

theorem run_logicalImm (s : Arm64.State) (w op rd rn mask) :
    MOp.run sem (logical w op rd rn (.lit mask)) (view s) =
      (.ok (view (A64.exec (.logicalImm w op rd rn mask) s)), []) := by
  rw [run_logical s w op rd rn (.lit mask) (fun _ => rfl)]
  unfold A64.exec Arm64.execInstWithSvc Arm64.execLogicalImm
  cases Arm64.evalLogical w op (s.readReg w rn) mask s.pstate with
  | mk val ps => cases ps <;> rfl

theorem run_logicalShift (s : Arm64.State) (w op rd rn rm kind amount) :
    MOp.run sem (logical w op rd rn (shift w (read rm) kind amount)) (view s) =
      (.ok (view (A64.exec (.logicalShift w op rd rn rm kind amount) s)), []) := by
  have hy (ps : Arm64.PState) :
      (shift w (read rm) kind amount).eval (view (s.setPState ps)) =
        (shift w (read rm) kind amount).eval (view s) := by
    simp only [eval_shift, eval_read]
    cases rm <;> rfl
  rw [run_logical s w op rd rn _ hy, eval_shift, eval_read]
  cases w <;> simp [flagWrite, A64.exec, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.State.readReg, Arm64.State.readReg32, Arm64.shiftVal, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend]
  all_goals cases op <;> rfl

end NoCompiler.A64.Lower
