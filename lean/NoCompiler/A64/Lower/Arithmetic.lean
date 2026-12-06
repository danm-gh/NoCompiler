import NoCompiler.A64.Lower.Control
import NoCompiler.Shared.Flags

namespace NoCompiler.A64.Lower

open Shared

def subtract : Arm64.AddSubOp → Bool
  | .ADD | .ADDS => false
  | .SUB | .SUBS => true

def setsFlags : Arm64.AddSubOp → Bool
  | .ADD | .SUB => false
  | .ADDS | .SUBS => true

def immediate (imm : BitVec 12) (shift12 : Bool) : Word :=
  if shift12 then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64

def arithmeticResult (w : Arm64.RegWidth) (op : Arm64.AddSubOp) (x y : Exp) : Exp :=
  width w (.bin (if subtract op then .sub else .add) x y)

theorem eval_arithmeticResult (m : MState 64 Slot Arm64.State) (w op) (x y : Exp) :
    (arithmeticResult w op x y).eval m = (Arm64.evalAddSub w op (x.eval m) (y.eval m)).1 := by
  cases w <;> cases op <;>
    simp only [arithmeticResult, eval_width, subtract, VExp.eval, BinOp.eval,
      Arm64.evalAddSub, awc32, awc64, awc_add, awc_sub, ite_true] <;>
    try rfl
  all_goals
    apply congrArg (fun b : BitVec 32 => b.zeroExtend 64)
    first
    | exact BitVec.setWidth_add _ _ (by decide)
    | generalize x.eval m = a; generalize y.eval m = b
      bv_omega

def immediateFlags (w : Arm64.RegWidth) (op : Arm64.AddSubOp) (rn : Arm64.Reg)
    (imm : Word) : List Op :=
  if setsFlags op then
    match w with
    | .W32 => [.opaque (.addSubImm32Flags op imm) [] [readSlot rn]]
    | .W64 =>
      if subtract op then [.setFlags (.awc (read rn) (.not (.lit imm)) .tt)]
      else [.setFlags (.awc (read rn) (.lit imm) (.not .tt))]
  else []

private def updateFlags (s : Arm64.State) (ps : Option Arm64.PState) : Arm64.State :=
  ps.elim s s.setPState

theorem run_immediateFlags (s : Arm64.State) (w op rn imm) :
    MOp.run sem (immediateFlags w op rn imm) (view s) =
      (.ok (view (updateFlags s (Arm64.evalAddSub w op (s.readReg64 rn) imm).2)), []) := by
  cases w <;> cases op <;>
    simp [immediateFlags, setsFlags, subtract, MOp.run_cons, MOp.exec1, MOp.step, seqR,
      MState.setRegs, sem, updateFlags, eval_read, view_readSlot, FlagExp.eval, CExp.eval,
      VExp.eval, Arm64.evalAddSub, awc32, awc64, awcFlags_eq, show 0 < 64 by decide] <;> rfl

def addSubImm (w : Arm64.RegWidth) (op : Arm64.AddSubOp) (rd rn : Arm64.Reg)
    (imm : BitVec 12) (shift12 : Bool) : List Op :=
  let y := immediate imm shift12
  immediateFlags w op rn y ++
    (write rd (arithmeticResult w op (read rn) (.lit y)) ++ [.setPc nextPc])

private theorem readReg64_setPState (s : Arm64.State) (r : Arm64.Reg) (ps : Arm64.PState) :
    (s.setPState ps).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

theorem run_addSubImm (s : Arm64.State) (w op rd rn imm sh) :
    MOp.run sem (addSubImm w op rd rn imm sh) (view s) =
      (.ok (view (A64.exec (.addSubImm w op rd rn imm sh) s)), []) := by
  simp only [addSubImm, MOp.run_append, run_immediateFlags, seqR, run_write, run_pc,
    List.nil_append, eval_arithmeticResult, eval_read, VExp.eval]
  have hread (ps : Option Arm64.PState) :
      (updateFlags s ps).readReg64 rn = s.readReg64 rn := by
    cases ps <;> simp [updateFlags, readReg64_setPState]
  rw [hread]
  cases w <;> cases op <;>
    simp [updateFlags, immediate, A64.exec, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.setPState, Arm64.State.readReg, Arm64.State.readReg32,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.setPC, nextPc,
      VExp.eval, BinOp.eval, view, Arm64.State.advancePC] <;> rfl

end NoCompiler.A64.Lower
