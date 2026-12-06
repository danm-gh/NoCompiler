import NoCompiler.Armv7em.Lower.Base

namespace NoCompiler.Armv7em

open Shared

namespace Lower

theorem nop_run (width : Nat) (s : State) :
    MOp.run sem (fallthrough width) (view s) =
      (.ok (view ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT)), []) := by
  simp [fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, BinOp.eval, seqR,
    MState.setRegs, sem, view, State.setPc, State.advanceIT, State.inITBlock]
  split <;> simp

theorem nop_exec (prof : Profile) (width : Nat) (s : State) :
    exec prof (.nop width) s = some ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT) := by
  simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

theorem nop_ok (prof : Profile) (P : Perm32) (width : Nat) (s : State) :
    InstrOk prof P (.nop width) s := by
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch]

theorem enterIT_run (prof : Profile) (firstCond : Cond) (mask : BitVec 4) (s : State) :
    MOp.run sem (enterIT firstCond mask) (view s) =
      ((exec prof (.it firstCond mask) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hfc : firstCond = 0xF#4 <;>
  by_cases hmask : mask = 0#4 <;>
  simp [enterIT, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval,
    seqR, MState.setReg, MState.setRegs, sem, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, State.inITBlock, spWriteGuard, Instr.width, hzero, hfc, hmask] <;>
  funext r <;> cases r <;> simp

theorem enterIT_ok (prof : Profile) (P : Perm32) (firstCond : Cond) (mask : BitVec 4)
    (s : State) (hex : exec prof (.it firstCond mask) s ≠ none) :
    InstrOk prof P (.it firstCond mask) s := by
  cases hi : s.inITBlock
  · simp [InstrOk, access, Instr.feature, Profile.allowsFeature, hi]
  · simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, hi] at hex

private theorem lowBit_clear (a : Addr32) : ((a &&& 1#32) == 0#32) = !a.getLsbD 0 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases a.getLsbD 0 <;> rfl

theorem branch_run (prof : Profile) (imm : Int) (width : Nat) (s : State) :
    MOp.run sem (branch imm width) (view s) =
      ((exec prof (.b imm width) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hlast : s.itState.toNat &&& 15 = 8 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hodd : ((s.pc + 4#32) + BitVec.ofInt 32 imm)[0] = true <;>
  simp [branch, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
    BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, lowBit_clear,
    exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, State.currentCond,
    State.inITBlock, State.lastInITBlock, State.setPc, State.advanceIT, spWriteGuard, Instr.width,
    hzero, hlast, hcond, hodd] <;>
  funext r <;> cases r <;> simp

theorem branch_ok (prof : Profile) (P : Perm32) (imm : Int) (width : Nat) (s : State)
    (hex : exec prof (.b imm width) s ≠ none) : InstrOk prof P (.b imm width) s := by
  by_cases hi : s.inITBlock = true <;>
  by_cases hl : s.lastInITBlock = true <;>
  by_cases hc : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true <;>
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, hi, hl, hc] <;>
  simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, hi, hl] at hex

theorem conditionalBranch_run (prof : Profile) (cond : Cond) (imm : Int)
    (width : Nat) (s : State) :
    MOp.run sem (conditionalBranch cond imm width) (view s) =
      ((exec prof (.bCond cond imm width) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds cond s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hodd : ((s.pc + 4#32) + BitVec.ofInt 32 imm)[0] = true <;>
  simp [conditionalBranch, conditionalJump, outsideIT, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, lowBit_clear,
    exec, Instr.feature, Profile.allowsFeature, itIllegal, State.inITBlock, State.setPc,
    spWriteGuard, Instr.width, hzero, hcond, hodd] <;>
  funext r <;> cases r <;> simp

theorem compareBranch_run (prof : Profile) (nz : Bool) (rn : Reg4)
    (imm : Nat) (s : State) :
    MOp.run sem (compareBranch nz rn imm) (view s) =
      ((exec prof (.cbz nz rn imm) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hpc : rn = Reg4.pc <;>
  by_cases hreg : s.reg rn = 0#32 <;>
  cases nz <;>
  by_cases hodd : ((s.pc + 4#32) + BitVec.ofNat 32 imm)[0] = true <;>
  simp [State.reg, hpc] at hreg <;>
  (try simp [hreg] at hodd) <;>
  simp [compareBranch, conditionalJump, outsideIT, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg,
    lowBit_clear, exec, Instr.feature, Profile.allowsFeature, itIllegal, State.inITBlock, State.reg,
    State.setPc, spWriteGuard, Instr.width, hzero, hpc, hreg, hodd] <;>
  funext r <;> cases r <;> simp [Option.elim]

theorem conditionalBranch_ok (prof : Profile) (P : Perm32) (cond : Cond) (imm : Int)
    (width : Nat) (s : State) (hex : exec prof (.bCond cond imm width) s ≠ none) :
    InstrOk prof P (.bCond cond imm width) s := by
  cases hi : s.inITBlock
  · simp [InstrOk, access, Instr.feature, Profile.allowsFeature, hi]
  · simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, hi] at hex

theorem compareBranch_ok (prof : Profile) (P : Perm32) (nz : Bool) (rn : Reg4)
    (imm : Nat) (s : State) (hex : exec prof (.cbz nz rn imm) s ≠ none) :
    InstrOk prof P (.cbz nz rn imm) s := by
  cases hi : s.inITBlock
  · simp [InstrOk, access, Instr.feature, Profile.allowsFeature, hi]
  · simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, hi] at hex

private def moveResult (rd : Reg4) (value : Word32) (setFlags suppress : Bool)
    (carry : Option Bool) (width : Nat) (s : State) : Option State :=
  let next := s.pc + BitVec.ofNat 32 width
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
    some ((s.setPc next).advanceIT)
  else if rd = Reg4.pc then none
  else
    let moved := s.setReg rd value
    let flagged := if setFlags && !(suppress && s.inITBlock) then
      moved.setNZC value.msb (value == 0#32) (carry.getD s.flagC)
      else moved
    some ((flagged.setPc next).advanceIT)

theorem moveImmediate_run (rd : Reg4) (value : Word32) (sf sup : Bool)
    (carry : Option Bool) (width : Nat) (s : State) :
    MOp.run sem (moveImmediate rd value sf sup carry width) (view s) =
      ((moveResult rd value sf sup carry width s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hrd : rd = Reg4.pc <;>
  cases sf <;> cases sup <;> cases carry <;>
  simp [moveImmediate, moveResult, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, Shared.FlagExp.eval, Shared.Flags.get, BinOp.eval, seqR, MState.setReg,
    MState.setRegs, sem, view, State.currentCond, State.inITBlock, State.setNZC, State.setReg,
    State.setPc, State.advanceIT, hzero, hcond, hrd] <;>
  try (funext r; cases r <;> simp)
  all_goals split <;> simp_all [CExp.eval] <;> funext r <;> cases r <;> simp

theorem movImm_exec (prof : Profile) (rd : Reg4) (value : Word32) (sf sup : Bool)
    (carry : Option Bool) (width : Nat) (s : State) :
    exec prof (.movImm rd value sf sup carry width) s = moveResult rd value sf sup carry width s := by
  simp [exec, moveResult, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

theorem mvnImm_exec (prof : Profile) (rd : Reg4) (value : Word32) (sf : Bool)
    (carry : Option Bool) (s : State) :
    exec prof (.mvnImm rd value sf carry) s = moveResult rd (~~~value) sf false carry 4 s := by
  simp [exec, moveResult, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

theorem adr_run (prof : Profile) (rd : Reg4) (imm : Int) (width : Nat) (s : State) :
    MOp.run sem (adr rd imm width) (view s) =
      ((exec prof (.adr rd imm width) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hrd : rd = Reg4.pc <;>
  simp [adr, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
    BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg, alignDown4,
    exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, State.currentCond,
    State.inITBlock, State.setReg, State.setPc, State.advanceIT, spWriteGuard, Instr.width,
    hzero, hcond, hrd] <;>
  funext r <;> cases r <;> simp

theorem adr_ok (prof : Profile) (P : Perm32) (rd : Reg4) (imm : Int)
    (width : Nat) (s : State) : InstrOk prof P (.adr rd imm width) s := by
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch]

end Lower
end NoCompiler.Armv7em
