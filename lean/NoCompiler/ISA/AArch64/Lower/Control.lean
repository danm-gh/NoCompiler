import NoCompiler.ISA.AArch64.Lower.Base

namespace NoCompiler.A64.Lower

open Shared

def condition : Arm64.CondCode → Cond
  | .EQ => .flag .z
  | .NE => .not (.flag .z)
  | .CS => .flag .c
  | .CC => .not (.flag .c)
  | .MI => .flag .n
  | .PL => .not (.flag .n)
  | .VS => .flag .v
  | .VC => .not (.flag .v)
  | .HI => .and (.flag .c) (.not (.flag .z))
  | .LS => .not (.and (.flag .c) (.not (.flag .z)))
  | .GE => .eq (.flag .n) (.flag .v)
  | .LT => .not (.eq (.flag .n) (.flag .v))
  | .GT => .and (.not (.flag .z)) (.eq (.flag .n) (.flag .v))
  | .LE => .not (.and (.not (.flag .z)) (.eq (.flag .n) (.flag .v)))
  | .AL | .NV => .tt

@[simp] theorem eval_condition (s : Arm64.State) (c : Arm64.CondCode) :
    (condition c).eval (view s) = Arm64.ConditionHolds c s.pstate := by
  cases c <;> simp [condition, CExp.eval, VExp.eval, view, nzcv, Flags.get, Arm64.ConditionHolds] <;>
    cases s.pstate.n <;> cases s.pstate.v <;> simp

def jumpIf (c : Cond) (off : Word) : List Op :=
  [.ite c [.setPc (target off)] [.setPc nextPc]]

theorem run_pc (e : Exp) (s : Arm64.State) :
    MOp.run sem [.setPc e] (view s) = (.ok (view (s.setPC (e.eval (view s)))), []) := by
  simp [MOp.run_cons, MOp.exec1, MOp.step, seqR, view, Arm64.State.setPC]
  rfl

theorem run_jumpIf (c : Cond) (off : Word) (s : Arm64.State) :
    MOp.run sem (jumpIf c off) (view s) =
      (.ok (view (if c.eval (view s) then s.setPC (s.pc + off) else s.advancePC)), []) := by
  cases h : c.eval (view s) <;>
    simp [jumpIf, MOp.run_cons, MOp.exec1, h, seqR] <;> rfl

def testZero (w : Arm64.RegWidth) (nz : Bool) (r : Arm64.Reg) : Cond :=
  let c := CExp.eq (width w (read r)) (.lit 0)
  if nz then .not c else c

theorem eval_testZero (s : Arm64.State) (w : Arm64.RegWidth) (nz : Bool) (r : Arm64.Reg) :
    (testZero w nz r).eval (view s) =
      if nz then (s.readReg w r == 0#64) != true else s.readReg w r == 0#64 := by
  cases w <;> cases nz <;>
    simp [testZero, CExp.eval, VExp.eval, eval_width, Arm64.State.readReg, Arm64.State.readReg32]

def testBit (nz : Bool) (r : Arm64.Reg) (bit : Nat) : Cond :=
  if bit < 64 then
    .eq (.bin .and (.bin .lshr (read r) (.lit (BitVec.ofNat 64 bit))) (.lit 1))
      (.lit (if nz then 1 else 0))
  else if nz then .not .tt else .tt

theorem eval_testBit (s : Arm64.State) (nz : Bool) (r : Arm64.Reg) (bit : Nat) :
    (testBit nz r bit).eval (view s) = ((s.readReg64 r).getLsbD bit == nz) := by
  by_cases hb : bit < 64
  · have hv : (BitVec.ofNat 64 bit).toNat = bit := by
      simp [Nat.mod_eq_of_lt (show bit < 2 ^ 64 by omega)]
    simp only [testBit, ite_eq_left hb, CExp.eval, VExp.eval, BinOp.eval, eval_read, hv]
    change (((s.readReg64 r >>> bit) &&& 1#64) == _) = _
    rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    cases (s.readReg64 r).getLsbD bit <;> cases nz <;> rfl
  · have hz := BitVec.getLsbD_of_ge (s.readReg64 r) bit (Nat.le_of_not_gt hb)
    cases nz <;> simp [testBit, hb, hz, CExp.eval]

/-- BLR reads its target before updating X30, including when X30 is the source. -/
def blr (r : Arm64.Reg) : List Op :=
  [.setReg .scratch (read r)] ++ write Arm64.Reg.lr nextPc ++
    [.setPc (.reg .scratch), .setReg .scratch (.lit 0)]

theorem run_blr (s : Arm64.State) (r : Arm64.Reg) :
    MOp.run sem (blr r) (view s) = (.ok (view (A64.exec (.blr r) s)), []) := by
  simp only [blr, write, writeSlot, Option.elim_some, show (30#5 = 31#5) = False by decide,
    ite_false, List.cons_append, List.nil_append, MOp.run_cons, MOp.run_nil, MOp.exec1,
    MOp.step, seqR, List.append_nil, eval_read, nextPc, VExp.eval, BinOp.eval]
  simp only [A64.exec, Arm64.execInstWithSvc, Arm64.State.setPC, Arm64.State.writeReg64,
    show (30#5 == 31#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
  congr 2
  simp [view, MState.setReg, MState.mk.injEq]
  constructor
  · funext a
    cases a <;> simp [Arm64.RegFile.read, Arm64.RegFile.write]
  · rfl

def moveWide (w : Arm64.RegWidth) (op : Arm64.MoveWideOp) (rd : Arm64.Reg)
    (imm : BitVec 16) (hw : Nat) : List Op :=
  let shifted := (imm.zeroExtend 64) <<< hw
  let value := match op with
    | .MOVZ => .lit shifted
    | .MOVN => .lit (~~~shifted)
    | .MOVK => .bin .or
        (.bin .and (width w (read rd)) (.lit (~~~(0xffff#64 <<< hw)))) (.lit shifted)
  write rd (width w value) ++ [.setPc nextPc]

theorem run_moveWide (s : Arm64.State) (w op rd imm hw) :
    MOp.run sem (moveWide w op rd imm hw) (view s) =
      (.ok (view (A64.exec (.moveWide w op rd imm hw) s)), []) := by
  simp only [moveWide, MOp.run_append, run_write, seqR, run_pc, List.nil_append]
  cases op <;> cases w <;>
    simp [eval_width, VExp.eval, BinOp.eval, A64.exec, Arm64.execInstWithSvc,
      Arm64.execMoveWide, Arm64.State.readReg, Arm64.State.readReg32, Arm64.State.writeReg] <;> rfl

end NoCompiler.A64.Lower
