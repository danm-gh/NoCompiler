import NoCompiler.ISA.Armv7EM.Lower.Control

namespace NoCompiler.Armv7em.Lower
open NoCompiler.Shared

def registerMove (rd rm : Reg4) (sf : Bool) (width : Nat) : List Op :=
  let x := readReg rm
  let pre := if sf && width == 2 then outsideIT else []
  let branch := rd == Reg4.pc
  let body :=
    if branch then
      [.guard (if sf then .not .tt else .tt),
       .guard (.and (.ult x (.lit 0xf0000000#32)) (.not (thumbBit x))),
       .setPc x, .opaque .advanceIT [] []]
    else
      [.guard (if rd = Reg4.sp then .eq (.bin .and x (.lit 3#32)) (.lit 0#32) else .tt)] ++
      flagUpdates (.nzc x (.flag .c)) sf false ++
      [.setReg (some rd) x] ++ fallthrough width
  pre ++ withIT branch width body

private theorem itIllegal_move (rd rm : Reg4) (sf : Bool) (width : Nat) (s : State) :
    itIllegal (.movReg rd rm sf width) s =
      if sf && width == 2 then s.inITBlock else s.inITBlock && (rd == Reg4.pc) && !s.lastInITBlock := by
  have hrd : (rd.val == 15) = (rd == Reg4.pc) := by
    apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff, Reg4.pc]
    rfl
  cases sf
  · simp [itIllegal, Instr.isBranch, hrd]
  · match width with
    | 0 | 1 | 2 | n + 3 => simp [itIllegal, Instr.isBranch, hrd]

private theorem movThumbBit (x : Word32) : ((x &&& 1#32) == 1#32) = x.getLsbD 0 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> rfl

set_option maxHeartbeats 1500000 in
theorem registerMove_run (prof : Profile) (rd rm : Reg4) (sf : Bool) (width : Nat) (s : State) :
    MOp.run sem (registerMove rd rm sf width) (view s) =
      ((exec prof (.movReg rd rm sf width) s).elim .fault (fun s' => .ok (view s')), []) := by
  have hpcSp : Reg4.pc ≠ Reg4.sp := by decide
  by_cases hrd : rd = Reg4.pc
  · subst rd
    by_cases hz : s.itState.toNat &&& 15 = 0 <;>
    by_cases hlast : s.itState.toNat &&& 15 = 8 <;>
    by_cases hc : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
      s.flagN s.flagZ s.flagC s.flagV = true <;>
    by_cases hw : width = 2 <;>
    by_cases hrm : rm = Reg4.pc <;>
    by_cases ho : (s.reg rm)[0] = true <;>
    by_cases hh : (s.reg rm).toNat ≥ 0xf0000000 <;>
    simp [State.reg, hrm] at ho hh <;>
    (first | have hother := Nat.not_lt.mpr hh | have hother := Nat.not_le.mpr hh) <;>
    cases sf <;>
    simp [registerMove, outsideIT, thumbBit, movThumbBit, itIllegal_move, hlast, hc, hz, hw, ho, hh, hother,
      readReg, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval,
      BitVec.ult, seqR, MState.setReg, MState.setRegs, sem, view, exec, Instr.feature, Profile.allowsFeature,
      State.currentCond, State.inITBlock, State.lastInITBlock, State.reg, State.setPc, State.advanceIT,
      spWriteGuard, spWriteOk, Instr.width, hrm, hpcSp] <;>
    (try simp [Nat.not_le.mpr hh]) <;>
    funext r <;> cases r <;> simp
  · by_cases hz : s.itState.toNat &&& 15 = 0 <;>
    by_cases hc : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
      s.flagN s.flagZ s.flagC s.flagV = true <;>
    by_cases hw : width = 2 <;>
    by_cases hrm : rm = Reg4.pc <;>
    by_cases hsp : rd = Reg4.sp <;>
    by_cases ha : s.reg rm &&& 3#32 = 0#32 <;>
    simp [State.reg, hrm] at ha <;>
    cases sf <;>
    simp [registerMove, outsideIT, flagUpdates, itIllegal_move, hrd, hc, hz, hw, ha, hsp,
      readReg, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval,
      Flags.get, FlagExp.eval, seqR, MState.setReg, MState.setRegs, sem, view, exec, Instr.feature,
      Profile.allowsFeature, State.currentCond, State.inITBlock, State.reg, State.setReg,
      State.setPc, State.setNZC, State.advanceIT, spWriteGuard, spWriteOk, Instr.width, hrm] <;>
    funext r <;> cases r <;> simp

theorem registerMove_ok (prof : Profile) (P : Perm32) (rd rm : Reg4)
    (sf : Bool) (width : Nat) (s : State) (hex : exec prof (.movReg rd rm sf width) s ≠ none) :
    InstrOk prof P (.movReg rd rm sf width) s := by
  have hill : itIllegal (.movReg rd rm sf width) s = false := by
    cases h : itIllegal (.movReg rd rm sf width) s
    · rfl
    · simp [exec, Instr.feature, Profile.allowsFeature, h] at hex
  have hrd : (rd.val == 15) = (rd == Reg4.pc) := by
    apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff, Reg4.pc]
    rfl
  by_cases hi : s.inITBlock = true <;>
  by_cases hl : s.lastInITBlock = true <;>
  by_cases hb : (rd == Reg4.pc) = true <;>
  by_cases hc : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true <;>
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, hrd, hi, hl, hb, hc]
  simp [itIllegal_move, hi, hl, hb] at hill

end NoCompiler.Armv7em.Lower
