import NoCompiler.Armv7em.Lower.Control

namespace NoCompiler.Armv7em.Lower

open NoCompiler.Shared

def bitSet (x : VExp 32 Reg) (i : Nat) : CExp 32 Reg :=
  .eq (.bin .and (.bin .lshr x (.lit (BitVec.ofNat 32 i))) (.lit 1#32)) (.lit 1#32)

def shiftImmediate (x : VExp 32 Reg) (st : ShiftType) (amt : Nat) :
    VExp 32 Reg × CExp 32 Reg :=
  if amt = 0 then (x, .flag .c)
  else match st with
  | .lsl =>
    if amt < 32 then (.bin .shl x (.lit (BitVec.ofNat 32 amt)), bitSet x (32 - amt))
    else if amt = 32 then (.lit 0, bitSet x 0) else (.lit 0, .not .tt)
  | .lsr =>
    if amt < 32 then (.bin .lshr x (.lit (BitVec.ofNat 32 amt)), bitSet x (amt - 1))
    else if amt = 32 then (.lit 0, bitSet x 31) else (.lit 0, .not .tt)
  | .asr =>
    if amt < 32 then (.bin .ashr x (.lit (BitVec.ofNat 32 amt)), bitSet x (amt - 1))
    else (.bin .ashr x (.lit 31), bitSet x 31)
  | .ror =>
    let m := amt % 32
    let r := if m = 0 then x else
      .bin .or (.bin .lshr x (.lit (BitVec.ofNat 32 m))) (.bin .shl x (.lit (BitVec.ofNat 32 (32 - m))))
    (r, bitSet r 31)

private theorem bitSet_sound (s : MState 32 Reg Aux) (x : VExp 32 Reg) (i : Nat)
    (hi : i < 2 ^ 32) : (bitSet x i).eval s = (x.eval s).getLsbD i := by
  simp only [bitSet, CExp.eval, VExp.eval, BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_ushiftRight]
  cases (x.eval s).getLsbD i <;> rfl

private theorem asr31 (x : Word32) :
    x.sshiftRight 31 = (if x.msb then BitVec.allOnes 32 else 0#32) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hele : ¬32 ≤ i := by omega
  have hbit : (if 31 + i < 32 then x.getLsbD (31 + i) else x.msb) = x.msb := by
    split
    · have hi0 : i = 0 := by omega
      subst i
      exact (BitVec.msb_eq_getLsbD_last x).symm
    · rfl
  rw [hbit]
  cases hx : x.msb <;>
    simp only [hele, decide_false, Bool.not_false, Bool.true_and, hx, Bool.false_eq_true,
      ↓reduceIte, BitVec.getLsbD_zero, BitVec.getLsbD_allOnes, hi, decide_true]

theorem shiftImmediate_sound (s : MState 32 Reg Aux) (x : VExp 32 Reg) (st : ShiftType) (amt : Nat) :
    let (v, c) := shiftImmediate x st amt
    (v.eval s, c.eval s) = shiftC (x.eval s) st amt s.flags.c := by
  by_cases hz : amt = 0
  · simp [shiftImmediate, shiftC, hz, CExp.eval, Flags.get]
  have h0 : (amt == 0) = false := beq_false_of_ne hz
  have hm : amt % 32 < 32 := Nat.mod_lt _ (by decide)
  by_cases hlt : amt < 32 <;>
  by_cases h32 : amt = 32 <;>
  by_cases hr : amt % 32 = 0 <;>
  cases st <;>
  try omega
  all_goals simp (disch := omega) [shiftImmediate, shiftC, hz, h0, hlt, h32, hr, VExp.eval, BinOp.eval,
    CExp.eval, asr31, bitSet_sound, BitVec.msb_eq_getLsbD_last, Nat.mod_eq_of_lt]

private theorem shiftParts (m : MState 32 Reg Aux) (r : Reg4) (st : ShiftType) (amt : Nat)
    (s : State) (hx : (readReg r).eval m = s.reg r) :
    let p := shiftImmediate (readReg r) st amt
    p.1.eval m = (shiftC (s.reg r) st amt m.flags.c).1 ∧
      p.2.eval m = (shiftC (s.reg r) st amt m.flags.c).2 := by
  have h := shiftImmediate_sound m (readReg r) st amt
  rw [hx] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem shiftValueCarryIrrelevant (x : Word32) (st : ShiftType) (amt : Nat) (c d : Bool) :
    (shiftC x st amt c).1 = (shiftC x st amt d).1 := by
  by_cases h : amt = 0 <;> simp [shiftC, h]

private theorem readReg_modified (s : State) (r : Reg4) (word : Word32) (flags : Flags) :
    (readReg r).eval { (view s).setReg none word with flags } = s.reg r := by
  by_cases h : r = Reg4.pc <;> simp [readReg, VExp.eval, BinOp.eval, view, State.reg, MState.setReg, h]

private theorem shiftValue_modified (s : State) (r : Reg4) (st : ShiftType) (amt : Nat)
    (word : Word32) (flags : Flags) :
    (shiftImmediate (readReg r) st amt).1.eval { (view s).setReg none word with flags } =
      (shiftImmediate (readReg r) st amt).1.eval (view s) := by
  rw [(shiftParts _ r st amt s (readReg_modified s r word flags)).1,
    (shiftParts _ r st amt s (evalReadReg s r)).1]
  exact shiftValueCarryIrrelevant _ _ _ _ _

private theorem shiftCarry_modified (s : State) (r : Reg4) (st : ShiftType) (amt : Nat)
    (word : Word32) :
    (shiftImmediate (readReg r) st amt).2.eval ((view s).setReg none word) =
      (shiftImmediate (readReg r) st amt).2.eval (view s) := by
  rw [(shiftParts ((view s).setReg none word) r st amt s (readReg_modified s r word (view s).flags)).2,
    (shiftParts _ r st amt s (evalReadReg s r)).2]
  rfl

def shiftedWrite (st : ShiftType) (rd rm : Reg4) (amt : Nat) (sf sup : Bool) (width : Nat) : List Op :=
  let shifted := shiftImmediate (readReg rm) st amt
  writeWithCarry rd shifted.1 shifted.2 sf sup width

def shiftedNot (rd rm : Reg4) (st : ShiftType) (amt : Nat) (sf sup : Bool) (width : Nat) : List Op :=
  let shifted := shiftImmediate (readReg rm) st amt
  writeWithCarry rd (.not shifted.1) shifted.2 sf sup width

def shiftedLog (op : LogOp) (rd rn rm : Reg4) (st : ShiftType) (amt : Nat) (sf sup : Bool)
    (width : Nat) : List Op :=
  let shifted := shiftImmediate (readReg rm) st amt
  writeWithCarry rd (logExpression op (readReg rn) shifted.1) shifted.2 sf sup width

theorem shiftedWrite_run (prof : Profile) (st : ShiftType) (rd rm : Reg4)
    (amt : Nat) (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedWrite st rd rm amt sf sup width) (view s) =
      ((exec prof (.shiftImm st rd rm amt sf sup width) s).elim .fault (fun s' => .ok (view s')), []) := by
  unfold shiftedWrite
  rw [writeWithCarry_run _ _ _ _ _ _ _ (shiftValue_modified s rm st amt) (shiftCarry_modified s rm st amt)]
  have h := shiftParts (view s) rm st amt s (evalReadReg s rm)
  rw [h.1, h.2]
  simp [moveResult, exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width, view]

theorem shiftedNot_run (prof : Profile) (rd rm : Reg4) (st : ShiftType)
    (amt : Nat) (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedNot rd rm st amt sf sup width) (view s) =
      ((exec prof (.mvnReg rd rm st amt sf sup width) s).elim .fault (fun s' => .ok (view s')), []) := by
  unfold shiftedNot
  rw [writeWithCarry_run _ (.not (shiftImmediate (readReg rm) st amt).1) _ _ _ _ _
    (fun word flags => by simp only [VExp.eval, shiftValue_modified])
    (shiftCarry_modified s rm st amt)]
  have h := shiftParts (view s) rm st amt s (evalReadReg s rm)
  simp only [VExp.eval]
  rw [h.1, h.2]
  simp [moveResult, exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width, view]

theorem shiftedLog_run (prof : Profile) (op : LogOp) (rd rn rm : Reg4) (st : ShiftType)
    (amt : Nat) (sf sup : Bool) (width : Nat) (s : State) :
    MOp.run sem (shiftedLog op rd rn rm st amt sf sup width) (view s) =
      ((exec prof (.logReg op rd rn rm st amt sf sup width) s).elim .fault (fun s' => .ok (view s')), []) := by
  unfold shiftedLog
  have heval (m : MState 32 Reg Aux) (a b : VExp 32 Reg) :
      (logExpression op a b).eval m = evalLog op (a.eval m) (b.eval m) := by
    cases op <;> rfl
  rw [writeWithCarry_run _ _ _ _ _ _ _ (fun word flags => by
    simp only [heval, readReg_modified, evalReadReg, shiftValue_modified]) (shiftCarry_modified s rm st amt)]
  have h := shiftParts (view s) rm st amt s (evalReadReg s rm)
  rw [heval, evalReadReg, h.1, h.2]
  simp [moveResult, exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width, view]

end NoCompiler.Armv7em.Lower
