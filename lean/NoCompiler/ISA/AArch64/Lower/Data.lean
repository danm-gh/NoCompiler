import NoCompiler.ISA.AArch64.Lower.Conditional

namespace NoCompiler.A64.Lower

open Shared

private def readSlot : Arm64.Reg → Slot
  | .gpr i => if i = 31#5 then .scratch else .gpr i
  | .sp => .sp
  | .xzr => .scratch

@[simp] private theorem readSlot_view (s : Arm64.State) (r : Arm64.Reg) :
    (view s).reg (readSlot r) = s.readReg64 r := by
  cases r with
  | gpr i => by_cases h : i = 31#5 <;> simp [readSlot, view, Arm64.State.readReg64, h]
  | sp => rfl
  | xzr => rfl

def value (op : ValueOp) (rd : Arm64.Reg) (args : List Arm64.Reg) : List Op :=
  [.opaque (.value op) (writeSlot rd).toList (args.map readSlot), .setPc nextPc]

private theorem run_value_write (s : Arm64.State) (op : ValueOp) (rd : Arm64.Reg)
    (args : List Arm64.Reg) :
    MOp.exec1 sem (view s) (.opaque (.value op) (writeSlot rd).toList (args.map readSlot)) =
      (.ok (put (view s) rd (op.eval (args.map s.readReg64))), []) := by
  have harg : ((args.map readSlot).map (view s).reg) = args.map s.readReg64 := by
    simp only [List.map_map]
    congr
    funext r
    exact readSlot_view s r
  simp only [MOp.exec1, MOp.step, harg, sem, put]
  cases writeSlot rd <;> rfl

theorem run_value (s : Arm64.State) (op : ValueOp) (rd : Arm64.Reg) (args : List Arm64.Reg) :
    MOp.run sem (value op rd args) (view s) =
      (.ok (view (s.writeReg64 rd (op.eval (args.map s.readReg64))).advancePC), []) := by
  simp only [value, MOp.run_cons _ (.opaque ..), run_value_write, put_view, seqR,
    run_pc, List.nil_append]
  rfl

theorem run_bitfield (s : Arm64.State) (w op rd rn r t) :
    MOp.run sem (value (.bitfield w op r t) rd [rd, rn]) (view s) =
      (.ok (view (A64.exec (.bitfield w op rd rn r t) s)), []) := by
  rw [run_value]
  cases w <;>
    simp [ValueOp.eval, A64.exec, Arm64.execInstWithSvc, Arm64.execBitfield, scalarInputs,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.readReg32, Arm64.RegFile.read,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      BitVec.truncate_eq_setWidth, BitVec.zeroExtend] <;> rfl

theorem run_dataProc1 (s : Arm64.State) (w op rd rn) :
    MOp.run sem (value (.unary w op) rd [rn]) (view s) =
      (.ok (view (A64.exec (.dataProc1 w op rd rn) s)), []) := by
  rw [run_value]
  cases w <;> cases op <;>
    simp [ValueOp.eval, A64.exec, Arm64.execInstWithSvc, Arm64.execDataProc1,
      scalarInputs, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.readReg32,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.read,
      Arm64.State.advancePC, BitVec.truncate_eq_setWidth, BitVec.zeroExtend] <;> rfl

theorem run_dataProc2 (s : Arm64.State) (w op rd rn rm) :
    MOp.run sem (value (.binary w op) rd [rn, rm]) (view s) =
      (.ok (view (A64.exec (.dataProc2 w op rd rn rm) s)), []) := by
  rw [run_value]
  cases w <;> cases op <;>
    simp [ValueOp.eval, A64.exec, Arm64.execInstWithSvc, Arm64.execDataProc2,
      scalarInputs, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.readReg32,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.read,
      Arm64.State.advancePC, BitVec.truncate_eq_setWidth, BitVec.zeroExtend] <;> rfl

theorem run_crc (s : Arm64.State) (c size rd rn rm) :
    MOp.run sem (value (.crc c size) rd [rn, rm]) (view s) =
      (.ok (view (A64.exec (.crc32 c size rd rn rm) s)), []) := by
  rw [run_value]
  rfl

def multiplyAdd (w : Arm64.RegWidth) (op : Arm64.DataProc3Op) (rd rn rm ra : Arm64.Reg) :
    List Op :=
  let product (x y : Exp) := VExp.bin .mul x y
  let accumulate (k : BinOp) (x y : Exp) : List Op :=
    write rd (width w (.bin k (read ra) (product x y))) ++ [.setPc nextPc]
  match op with
  | .MADD => accumulate .add (read rn) (read rm)
  | .MSUB => accumulate .sub (read rn) (read rm)
  | .SMADDL => accumulate .add (.sext 32 (read rn)) (.sext 32 (read rm))
  | .SMSUBL => accumulate .sub (.sext 32 (read rn)) (.sext 32 (read rm))
  | .UMADDL => accumulate .add (.zext 32 (read rn)) (.zext 32 (read rm))
  | .UMSUBL => accumulate .sub (.zext 32 (read rn)) (.zext 32 (read rm))
  | .SMULH => value (.multiplyHigh w true) rd [rn, rm]
  | .UMULH => value (.multiplyHigh w false) rd [rn, rm]

private theorem narrow_sub (x y : Word) :
    (x - y).setWidth 32 = x.setWidth 32 - y.setWidth 32 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.neg_eq_not_add]
  simp [BitVec.setWidth_add _ _ (show 32 ≤ 64 by decide), BitVec.setWidth_not (show 32 ≤ 64 by decide)]

theorem run_multiplyAdd (s : Arm64.State) (w op rd rn rm ra) :
    MOp.run sem (multiplyAdd w op rd rn rm ra) (view s) =
      (.ok (view (A64.exec (.dataProc3 w op rd rn rm ra) s)), []) := by
  cases op
  case SMULH | UMULH =>
    simp only [multiplyAdd, run_value]
    cases w <;>
      simp [ValueOp.eval, A64.exec, Arm64.execInstWithSvc, Arm64.execDataProc3,
        scalarInputs, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.State.advancePC] <;> rfl
  all_goals
    simp only [multiplyAdd, MOp.run_append, run_write, seqR, List.nil_append, run_pc, eval_width,
      VExp.eval, BinOp.eval, eval_read, A64.exec, Arm64.execInstWithSvc, Arm64.execDataProc3]
    cases w <;> simp [Arm64.State.writeReg, Arm64.State.readReg32, BitVec.truncate_eq_setWidth,
      BitVec.zeroExtend, BitVec.setWidth_add _ _ (show 32 ≤ 64 by decide),
      BitVec.setWidth_mul _ _ (show 32 ≤ 64 by decide), narrow_sub] <;> rfl

private theorem extractConcat {n : Nat} (x y : BitVec n) (k : Nat) (hk : k < n) :
    (((x ++ y) >>> k).truncate n) = (x <<< (n - k)) ||| (y >>> k) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and]
  by_cases h : k + i < n
  · simp [h, show i < n - k by omega]
  · simp [h, show ¬i < n - k by omega,
      show i - (n - k) = k + i - n by omega, BitVec.getLsbD_of_ge y (k + i) (by omega)]

def extract (w : Arm64.RegWidth) (rd rn rm : Arm64.Reg) (lsb : Nat) : List Op :=
  let n := match w with | .W32 => 32 | .W64 => 64
  let k := lsb % n
  let raw := VExp.bin .or (shl (read rn) (n - k)) (lshr (width w (read rm)) k)
  write rd (width w raw) ++ [.setPc nextPc]

theorem run_extract (s : Arm64.State) (w rd rn rm lsb) :
    MOp.run sem (extract w rd rn rm lsb) (view s) =
      (.ok (view (A64.exec (.extr w rd rn rm lsb) s)), []) := by
  have h32 : lsb % 32 < 32 := Nat.mod_lt _ (by decide)
  have h64 : lsb % 64 < 64 := Nat.mod_lt _ (by decide)
  cases w <;> simp only [extract, MOp.run_append, run_write, seqR, List.nil_append, run_pc,
    eval_width, VExp.eval, BinOp.eval, eval_shl, eval_lshr, eval_read, A64.exec,
    Arm64.execInstWithSvc, Arm64.State.readReg32,
    Nat.min_eq_left (show lsb % 32 ≤ 64 by omega),
    Nat.min_eq_left (show lsb % 64 ≤ 64 by omega),
    Nat.min_eq_left (show 32 - lsb % 32 ≤ 64 by omega),
    Nat.min_eq_left (show 64 - lsb % 64 ≤ 64 by omega),
    extractConcat _ _ _ h32, extractConcat _ _ _ h64]
  case W32 =>
    rw [shift32_lshr]
    simp [Arm64.State.writeReg, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
      show 32 ≤ 64 by decide]
    rfl
  case W64 => rfl

end NoCompiler.A64.Lower
