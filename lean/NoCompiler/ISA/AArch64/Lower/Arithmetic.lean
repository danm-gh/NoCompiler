import NoCompiler.ISA.AArch64.Lower.Control
import NoCompiler.ISA.AArch64.Lower.Address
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

def arithmeticFlags (w : Arm64.RegWidth) (op : Arm64.AddSubOp) (x y : Exp)
    (carry : Option Bool := none) : List Op :=
  if setsFlags op then
    let b := if subtract op then .not y else y
    let cin := if carry.getD (subtract op) then CExp.tt else .not .tt
    [match w with
     | .W32 => .setFlags (.awcN 32 x b cin)
     | .W64 => .setFlags (.awc x b cin)]
  else []

def updateFlags (s : Arm64.State) (ps : Option Arm64.PState) : Arm64.State :=
  ps.elim s s.setPState

theorem run_arithmeticFlags (s : Arm64.State) (w op) (x y : Exp) (carry : Option Bool) :
    MOp.run sem (arithmeticFlags w op x y carry) (view s) =
      (.ok (view (updateFlags s (Arm64.evalAddSub w op (x.eval (view s)) (y.eval (view s)) carry).2)), []) := by
  cases carry
  case' some c => cases c
  all_goals cases w <;> cases op
  all_goals
    simp only [arithmeticFlags, setsFlags, subtract, Arm64.evalAddSub, updateFlags,
      ite_true, Bool.false_eq_true, ite_false, Option.elim_some, Option.elim_none,
      Option.getD_none, Option.getD_some]
  all_goals first
    | exact MOp.run_nil sem (view s)
    | apply run_setFlags
      simp [FlagExp.eval, CExp.eval, VExp.eval, awc32, awc64, awcFlags_eq,
        show 0 < 64 by decide, show 0 < 32 by decide, show 32 ≤ 64 by decide, view, nzcv]

def addSub (w : Arm64.RegWidth) (op : Arm64.AddSubOp) (rd rn : Arm64.Reg) (y : Exp) : List Op :=
  arithmeticFlags w op (read rn) y ++
    (write rd (arithmeticResult w op (read rn) y) ++ [.setPc nextPc])

private theorem readReg64_setPState (s : Arm64.State) (r : Arm64.Reg) (ps : Arm64.PState) :
    (s.setPState ps).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

theorem run_addSub (s : Arm64.State) (w op rd rn) (y : Exp)
    (hy : ∀ ps, y.eval (view (s.setPState ps)) = y.eval (view s)) :
    MOp.run sem (addSub w op rd rn y) (view s) =
      (.ok (view (let r := Arm64.evalAddSub w op (s.readReg w rn) (y.eval (view s))
                  (updateFlags (s.writeReg w rd r.1) r.2).advancePC)), []) := by
  simp only [addSub, MOp.run_append, run_arithmeticFlags, seqR, run_write, run_pc,
    List.nil_append, eval_arithmeticResult, eval_read]
  have hread (ps : Option Arm64.PState) :
      (updateFlags s ps).readReg64 rn = s.readReg64 rn := by
    cases ps <;> simp [updateFlags, readReg64_setPState]
  have hy' (ps : Option Arm64.PState) :
      y.eval (view (updateFlags s ps)) = y.eval (view s) := by
    cases ps <;> simp [updateFlags, hy]
  rw [hread, hy']
  cases w <;> cases op <;>
    simp [updateFlags, Arm64.evalAddSub, Arm64.State.setPState, Arm64.State.readReg,
      Arm64.State.readReg32, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPC, nextPc, VExp.eval, BinOp.eval, view, Arm64.State.advancePC] <;> rfl

def addSubImm (w : Arm64.RegWidth) (op : Arm64.AddSubOp) (rd rn : Arm64.Reg)
    (imm : BitVec 12) (shift12 : Bool) : List Op :=
  addSub w op rd rn (.lit (immediate imm shift12))

theorem run_addSubImm (s : Arm64.State) (w op rd rn imm sh) :
    MOp.run sem (addSubImm w op rd rn imm sh) (view s) =
      (.ok (view (A64.exec (.addSubImm w op rd rn imm sh) s)), []) := by
  rw [addSubImm, run_addSub s w op rd rn _ (fun _ => rfl)]
  cases w <;> cases op <;> rfl

theorem run_addSubShift (s : Arm64.State) (w op rd rn rm kind amount) :
    MOp.run sem (addSub w op rd rn (shift w (read rm) kind amount)) (view s) =
      (.ok (view (A64.exec (.addSubShift w op rd rn rm kind amount) s)), []) := by
  have hy (ps : Arm64.PState) :
      (shift w (read rm) kind amount).eval (view (s.setPState ps)) =
        (shift w (read rm) kind amount).eval (view s) := by
    simp only [eval_shift, eval_read, readReg64_setPState]
  rw [run_addSub s w op rd rn _ hy, eval_shift, eval_read]
  cases w <;> cases op <;>
    simp [updateFlags, A64.exec, Arm64.execInstWithSvc, Arm64.execAddSubShift,
      Arm64.State.readReg, Arm64.State.readReg32, Arm64.shiftVal, Arm64.evalAddSub,
      BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

theorem run_addSubExt (s : Arm64.State) (w op rd rn rm ext amount) :
    MOp.run sem (addSub w op rd rn (extendShift w rm ext amount)) (view s) =
      (.ok (view (A64.exec (.addSubExt w op rd rn rm ext amount) s)), []) := by
  have hy (ps : Arm64.PState) :
      (extendShift w rm ext amount).eval (view (s.setPState ps)) =
        (extendShift w rm ext amount).eval (view s) := by
    simp only [eval_extendShift, readReg64_setPState]
  rw [run_addSub s w op rd rn _ hy, eval_extendShift]
  cases w <;> cases op <;> rfl

private theorem awcResult (w : Nat) (x y : BitVec w) (cin : Bool) :
    (awc w x y cin).1 = x + y + BitVec.ofNat w cin.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [awc_toNat, BitVec.toNat_add, Nat.add_mod_mod, Nat.mod_add_mod]

def carryValue (w : Arm64.RegWidth) (op : Arm64.AddSubOp) (cin : Bool) (x y : Exp) : Exp :=
  let b := if subtract op then VExp.not y else y
  width w (.bin .add (.bin .add x b) (.lit (BitVec.ofNat 64 cin.toNat)))

private theorem eval_carryValue (m : MState 64 Slot Arm64.State) (w op cin) (x y : Exp) :
    (carryValue w op cin x y).eval m =
      (Arm64.evalAddSub w op (x.eval m) (y.eval m) (some cin)).1 := by
  cases cin <;> cases w <;> cases op <;>
    simp [carryValue, subtract, eval_width, VExp.eval, BinOp.eval, Arm64.evalAddSub,
      awc32, awc64, awcResult, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_add _ _ (show 32 ≤ 64 by decide), BitVec.setWidth_not (show 32 ≤ 64 by decide)]

private def carryBranch (w : Arm64.RegWidth) (op : Arm64.AddSubOp) (rd rn rm : Arm64.Reg)
    (cin : Bool) : List Op :=
  arithmeticFlags w op (read rn) (read rm) (some cin) ++
    write rd (carryValue w op cin (read rn) (read rm))

def addSubCarry (w : Arm64.RegWidth) (op : Arm64.AddSubOp) (rd rn rm : Arm64.Reg) : List Op :=
  [.ite (.flag .c) (carryBranch w op rd rn rm true) (carryBranch w op rd rn rm false),
    .setPc nextPc]

private theorem run_carryBranch (s : Arm64.State) (w op rd rn rm cin) :
    MOp.run sem (carryBranch w op rd rn rm cin) (view s) =
      (.ok (let r := Arm64.evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some cin)
            view (updateFlags (s.writeReg w rd r.1) r.2)), []) := by
  simp only [carryBranch, MOp.run_append, run_arithmeticFlags, seqR, run_write,
    List.nil_append, eval_carryValue, eval_read]
  have hread (ps : Option Arm64.PState) (r : Arm64.Reg) :
      (updateFlags s ps).readReg64 r = s.readReg64 r := by
    cases ps <;> simp [updateFlags, readReg64_setPState]
  simp only [hread]
  cases w <;> cases op <;>
    simp [updateFlags, Arm64.evalAddSub, Arm64.State.setPState, Arm64.State.readReg,
      Arm64.State.readReg32, Arm64.State.writeReg, Arm64.State.writeReg64, view]

theorem run_addSubCarry (s : Arm64.State) (w op rd rn rm) :
    MOp.run sem (addSubCarry w op rd rn rm) (view s) =
      (.ok (view (A64.exec (.addSubCarry w op rd rn rm) s)), []) := by
  simp only [addSubCarry, MOp.run_cons _ (.ite ..), MOp.exec1, CExp.eval]
  change seqR (if s.pstate.c then MOp.run sem (carryBranch w op rd rn rm true) (view s)
    else MOp.run sem (carryBranch w op rd rn rm false) (view s)) _ = _
  cases hc : s.pstate.c <;>
    simp only [Bool.false_eq_true, ↓reduceIte, run_carryBranch, seqR, run_pc, List.nil_append]
  all_goals cases w <;> cases op <;> simp [A64.exec, Arm64.execInstWithSvc,
    Arm64.execAddSubCarry, hc, updateFlags, Arm64.evalAddSub] <;> rfl

end NoCompiler.A64.Lower
