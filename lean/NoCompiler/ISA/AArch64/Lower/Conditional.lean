import NoCompiler.ISA.AArch64.Lower.Arithmetic

namespace NoCompiler.A64.Lower

open Shared

def adr (page : Bool) (rd : Arm64.Reg) (off : Word) : List Op :=
  let base := if page then VExp.bin .and .pc (.lit 0xfffffffffffff000#64) else .pc
  write rd (.bin .add base (.lit off)) ++ [.setPc nextPc]

theorem run_adr (s : Arm64.State) (page rd off) :
    MOp.run sem (adr page rd off) (view s) =
      (.ok (view (A64.exec (.adr page rd off) s)), []) := by
  simp only [adr, MOp.run_append, run_write, seqR, List.nil_append, run_pc]
  cases page <;> rfl

def conditionalSelect (w : Arm64.RegWidth) (op : Arm64.CondSelectOp) (rd rn rm : Arm64.Reg)
    (c : Arm64.CondCode) : List Op :=
  let x := width w (read rn)
  let m := width w (read rm)
  let y := match op with
    | .CSEL => m
    | .CSINC => .bin .add m (.lit 1)
    | .CSINV => .not m
    | .CSNEG => .bin .sub (.lit 0) m
  [.ite (condition c) (write rd (width w x)) (write rd (width w y)), .setPc nextPc]

theorem run_conditionalSelect (s : Arm64.State) (w op rd rn rm c) :
    MOp.run sem (conditionalSelect w op rd rn rm c) (view s) =
      (.ok (view (A64.exec (.condSelect w op rd rn rm c) s)), []) := by
  have hw (r : Arm64.Reg) : (width w (read r)).eval (view s) = s.readReg w r := by
    rw [eval_width, eval_read]
    cases w <;> rfl
  have hd (x : Exp) :
      s.writeReg64 rd ((width w x).eval (view s)) = s.writeReg w rd (x.eval (view s)) := by
    rw [eval_width]
    cases w <;> rfl
  simp only [conditionalSelect, MOp.run_cons _ (.ite ..), MOp.exec1, eval_condition]
  cases hc : Arm64.ConditionHolds c s.pstate <;>
    simp only [Bool.false_eq_true, ↓reduceIte, run_write, seqR, run_pc, List.nil_append, hd]
  all_goals cases op <;> simp [A64.exec, Arm64.execInstWithSvc, Arm64.execCondSelect, hc, hw,
    VExp.eval, BinOp.eval] <;> rfl

private def explicitFlag (b : Bool) : Cond :=
  if b then .tt else .not .tt

private theorem eval_explicitFlag (s : Arm64.State) (b : Bool) :
    (explicitFlag b).eval (view s) = b := by cases b <;> rfl

def conditionalCompare (w : Arm64.RegWidth) (sub : Bool) (rn : Arm64.Reg) (y : Exp)
    (nz : BitVec 4) (c : Arm64.CondCode) : List Op :=
  let op := if sub then Arm64.AddSubOp.SUBS else .ADDS
  let ps := Arm64.PState.ofBits4 nz
  [.ite (condition c)
    (arithmeticFlags w op (read rn) y)
    [.setFlags (.set (explicitFlag ps.n) (explicitFlag ps.z)
      (explicitFlag ps.c) (explicitFlag ps.v))],
   .setPc nextPc]

private theorem run_explicitFlags (s : Arm64.State) (ps : Arm64.PState) :
    MOp.run sem
      [.setFlags (.set (explicitFlag ps.n) (explicitFlag ps.z)
        (explicitFlag ps.c) (explicitFlag ps.v))] (view s) =
      (.ok (view (s.setPState ps)), []) := by
  apply run_setFlags
  simp only [FlagExp.eval, eval_explicitFlag, show (view s).flags.q = false from rfl, nzcv]

private theorem run_conditionalCompare (s : Arm64.State) (w sub imm rn value rm nz c)
    (y : Exp) (hy : y.eval (view s) = if imm then value else s.readReg w rm) :
    MOp.run sem (conditionalCompare w sub rn y nz c) (view s) =
      (.ok (view (Arm64.execCondCompare w sub imm rn value rm nz c s)), []) := by
  simp only [conditionalCompare, MOp.run_cons _ (.ite ..), MOp.exec1, eval_condition]
  cases hc : Arm64.ConditionHolds c s.pstate
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, run_explicitFlags, seqR, run_pc,
      List.nil_append, Arm64.execCondCompare]
    rfl
  · simp only [hc, ↓reduceIte, run_arithmeticFlags, eval_read, hy, seqR, run_pc,
      List.nil_append, Arm64.execCondCompare]
    cases w <;> cases sub <;> simp [updateFlags, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.readReg32, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]; all_goals rfl

theorem run_conditionalCompareImm (s : Arm64.State) (w sub rn imm nz c) :
    MOp.run sem (conditionalCompare w sub rn (.lit (imm.zeroExtend 64)) nz c) (view s) =
      (.ok (view (A64.exec (.condCompareImm w sub rn imm nz c) s)), []) :=
  run_conditionalCompare s w sub true rn _ .xzr nz c _ rfl

theorem run_conditionalCompareReg (s : Arm64.State) (w sub rn rm nz c) :
    MOp.run sem (conditionalCompare w sub rn (width w (read rm)) nz c) (view s) =
      (.ok (view (A64.exec (.condCompareReg w sub rn rm nz c) s)), []) :=
  run_conditionalCompare s w sub false rn 0 rm nz c _ (by
    rw [eval_width, eval_read]
    cases w <;> rfl)

end NoCompiler.A64.Lower
