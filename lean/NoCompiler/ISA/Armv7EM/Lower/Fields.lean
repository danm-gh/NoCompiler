import NoCompiler.ISA.Armv7EM.Lower.Shift

namespace NoCompiler.Armv7em.Lower
open NoCompiler.Shared

def constantGuard (b : Bool) : CExp 32 Reg := if b then .tt else .not .tt

private theorem constantGuard_eval (b : Bool) (s : MState 32 Reg Aux) :
    (constantGuard b).eval s = b := by cases b <;> rfl

private theorem seqEmpty (r : Out 32 Reg Aux × List (Ev 32)) :
    seqR r (MOp.run sem []) = r := by
  rcases r with ⟨o, es⟩
  cases o <;> simp [MOp.run, seqR]

private theorem seqNoEvents (s : MState 32 Reg Aux)
    (k : MState 32 Reg Aux → Out 32 Reg Aux × List (Ev 32)) : seqR (.ok s, []) k = k s := by
  simp [seqR]

def writeChecked (rd : Reg4) (valid choice : CExp 32 Reg) (yes no : VExp 32 Reg)
    (width : Nat) : List Op :=
  withIT false width [.guard valid,
    .ite choice (writeValueBody rd yes false false none width) (writeValueBody rd no false false none width)]

private theorem writeValueBody_run (rd : Reg4) (value : VExp 32 Reg) (width : Nat) (s : State)
    (hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = false) :
    seqR (MOp.run sem (writeValueBody rd value false false none width) (view s))
      (fun m => (.ok (m.setReg none 0), [])) =
      ((moveResult rd (value.eval (view s)) false false none width s).elim .fault
        (fun t => .ok (view t)), []) := by
  have h := writeValue_run rd value false false none width s
  rw [writeValue, withIT_linear_run, hskip] at h
  exact h

theorem writeChecked_run (rd : Reg4) (valid choice : CExp 32 Reg) (yes no : VExp 32 Reg)
    (width : Nat) (s : State) :
    MOp.run sem (writeChecked rd valid choice yes no width) (view s) =
      (if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
        .ok (view ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT))
      else if valid.eval (view s) then
        let value := if choice.eval (view s) then yes else no
        (moveResult rd (value.eval (view s)) false false none width s).elim .fault (fun t => .ok (view t))
      else .fault, []) := by
  unfold writeChecked
  rw [withIT_linear_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [hs]
  have hs' : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = false :=
    Bool.eq_false_iff.2 hs
  rw [if_neg hs, if_neg hs]
  cases he : valid.eval (view s)
  · simp [MOp.run_cons, MOp.exec1, MOp.step, he, seqR]
  · cases hb : choice.eval (view s) <;>
    simp only [MOp.run_cons, MOp.exec1, MOp.step, he, hb, Bool.false_eq_true, ↓reduceIte,
      seqNoEvents, seqEmpty, writeValueBody_run rd _ width s hs']

private theorem evalChoice (s : MState 32 Reg Aux) (p : Prop) [Decidable p] (a b : VExp 32 Reg) :
    (if p then a else b).eval s = if p then a.eval s else b.eval s := by split <;> rfl

def clearBits (rd : Reg4) (lsb msb : Nat) : List Op :=
  let mask := (BitVec.ofNat 32 ((1 <<< (msb - lsb + 1)) - 1)) <<< lsb
  writeChecked rd (constantGuard (!(msb < lsb || 32 ≤ msb))) .tt
    (.bin .and (readReg rd) (.lit (~~~mask))) (.lit 0) 4

def insertBits (rd rn : Reg4) (lsb msb : Nat) : List Op :=
  let lowMask := BitVec.ofNat 32 ((1 <<< (msb - lsb + 1)) - 1)
  let mask := lowMask <<< lsb
  let ins := VExp.bin .shl (.bin .and (readReg rn) (.lit lowMask)) (.lit (BitVec.ofNat 32 lsb))
  writeChecked rd (constantGuard (!(msb < lsb || 32 ≤ msb))) .tt
    (.bin .or (.bin .and (readReg rd) (.lit (~~~mask))) ins) (.lit 0) 4

def extractBits (signed : Bool) (rd rn : Reg4) (lsb wm1 : Nat) : List Op :=
  let w := wm1 + 1
  let mask := BitVec.ofNat 32 ((1 <<< w) - 1)
  let raw := VExp.bin .and (.bin .lshr (readReg rn) (.lit (BitVec.ofNat 32 lsb))) (.lit mask)
  writeChecked rd (constantGuard (!(32 < lsb + wm1 + 1))) (.and (constantGuard signed) (bitSet raw wm1))
    (.bin .or raw (.lit (~~~mask))) raw 4

theorem clearBits_run (prof : Profile) (rd : Reg4) (lsb msb : Nat) (s : State) :
    MOp.run sem (clearBits rd lsb msb) (view s) =
      ((exec prof (.bfc rd lsb msb) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold clearBits
  rw [writeChecked_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  by_cases hr : rd = Reg4.pc <;>
  by_cases hbad : msb < lsb ∨ 32 ≤ msb <;>
  simp (disch := omega) [moveResult, constantGuard_eval, CExp.eval, VExp.eval, BinOp.eval, evalReadReg,
    exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard, Instr.width,
    hs, hr, hbad]
  all_goals omega

theorem insertBits_run (prof : Profile) (rd rn : Reg4) (lsb msb : Nat) (s : State) :
    MOp.run sem (insertBits rd rn lsb msb) (view s) =
      ((exec prof (.bfi rd rn lsb msb) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold insertBits
  rw [writeChecked_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  by_cases hr : rd = Reg4.pc <;>
  by_cases hbad : msb < lsb ∨ 32 ≤ msb <;>
  simp (disch := omega) [moveResult, constantGuard_eval, CExp.eval, VExp.eval, BinOp.eval, evalReadReg,
    exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard, Instr.width,
    hs, hr, hbad, Nat.mod_eq_of_lt]
  all_goals omega

theorem extractBits_run (prof : Profile) (signed : Bool) (rd rn : Reg4) (lsb wm1 : Nat) (s : State) :
    MOp.run sem (extractBits signed rd rn lsb wm1) (view s) =
      ((exec prof (.bfx signed rd rn lsb wm1) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold extractBits
  rw [writeChecked_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  by_cases hr : rd = Reg4.pc <;>
  by_cases hw : 32 < lsb + wm1 + 1 <;>
  cases signed <;>
  simp (disch := omega) [moveResult, constantGuard_eval, CExp.eval, VExp.eval, BinOp.eval, evalReadReg,
    exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard, Instr.width,
    hs, hr, hw, Nat.mod_eq_of_lt, bitSet_sound, evalChoice]

def divide (signed : Bool) (rd rn rm : Reg4) : List Op :=
  let dividend := readReg rn
  let divisor := readReg rm
  writeChecked rd (.not (.eq divisor (.lit 0#32))) .tt
    (.bin (if signed then .sdiv else .udiv) dividend divisor) (.lit 0#32) 4

theorem divide_run (prof : Profile) (signed : Bool) (rd rn rm : Reg4) (s : State) :
    MOp.run sem (divide signed rd rn rm) (view s) =
      ((exec prof (.div signed rd rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold divide
  rw [writeChecked_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  by_cases hr : rd = Reg4.pc <;>
  by_cases hz : s.reg rm = 0#32 <;>
  cases signed <;>
  simp [moveResult, CExp.eval, VExp.eval, BinOp.eval, evalReadReg, exec, Instr.feature,
    Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard, Instr.width, hs, hr, hz]

end NoCompiler.Armv7em.Lower
