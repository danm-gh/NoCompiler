import NoCompiler.Armv7em.Sound.Step
import NoCompiler.Core.Driver

/-!
Soundness of the ARMv7E-M typed assembly checker (`Fn.check_sound`, `Prog.check_sound`)
and hardware adequacy corollary (`Fn.check_sound_hw`).
-/

namespace NoCompiler.Armv7em
open NoCompiler.Typed

/-! ## Compact semantic & bound helpers for `stepExecuted_sound` -/

private theorem addWithCarry_add_val (a b : Word32) : (addWithCarry a b false).1 = a + b := by
  unfold addWithCarry
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_add]

private theorem addWithCarry_sub_val (a b : Word32) : (addWithCarry a (~~~b) true).1 = a - b := by
  unfold addWithCarry
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not, ↓reduceIte]
  have ha := a.isLt; have hb := b.isLt; omega

private theorem addWithCarry_rsb_val (a b : Word32) : (addWithCarry (~~~a) b true).1 = b - a := by
  unfold addWithCarry
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not, ↓reduceIte]
  have ha := a.isLt; have hb := b.isLt; omega

private theorem clz32_lt (x : Word32) : (BitVec.ofNat 32 (clz32 x)).toNat < 33 := by
  suffices h : clz32 x ≤ 32 by
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  unfold clz32
  suffices ∀ k, clz32.go x k ≤ 32 from this 32
  intro k
  induction k with
  | zero => simp [clz32.go]
  | succ m ih =>
    unfold clz32.go
    split <;> omega

private theorem unsignedSat_lt (x : Int) (n : Nat) (hn : n ≤ 31) :
    (unsignedSat x n).1.toNat < 2 ^ n := by
  unfold unsignedSat
  have hnot : ¬ (n > 31) := by omega
  simp only [hnot, ↓reduceIte]
  have hpow : 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hn
  have hpowPos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  split
  · rw [BitVec.toNat_ofInt]
    simp only [Int.ofNat_eq_natCast]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · split
    · simp; omega
    · rename_i hle hge
      rw [BitVec.toNat_ofInt]
      simp only [Int.ofNat_eq_natCast] at hle
      have hx0 : (0 : Int) ≤ x := by omega
      have h2n : ((2 ^ n : Nat) : Int) ≤ (2 ^ 32 : Int) := by
        exact_mod_cast Nat.le_trans hpow (by decide : 2 ^ 31 ≤ 2 ^ 32)
      have hxlt : x < ((2 ^ n : Nat) : Int) := by omega
      rw [Int.emod_eq_of_lt hx0 (by omega)]
      omega

private theorem loadMemVal_unsigned_lt (m : Addr32 → Byte) (a : Addr32) (w : MemWidth) :
    (loadMemVal m a w false).toNat < 2 ^ (8 * w.bytes) := by
  cases w with
  | b =>
    unfold loadMemVal read8 MemWidth.bytes
    simp only [readLE, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat]
    have hlt := (m a).isLt
    rw [Nat.mod_eq_of_lt (by omega)]; exact hlt
  | h =>
    unfold loadMemVal read16 MemWidth.bytes
    simp only [readLE, Nat.mul_zero, Nat.add_zero, BitVec.toNat_ofNat]
    have h0 := (m a).isLt; have h1 := (m (a + 1#32)).isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  | w =>
    exact (loadMemVal m a .w false).isLt

private theorem extend_unsigned_lt (v : Word32) (half : Bool) :
    (if half then (v.extractLsb' 0 16).zeroExtend 32 else (v.extractLsb' 0 8).zeroExtend 32).toNat <
      (if half then 2 ^ 16 else 2 ^ 8) := by
  cases half
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    have h1 : (v.extractLsb' 0 8).toNat < 2 ^ 8 := (v.extractLsb' 0 8).isLt
    rw [Nat.mod_eq_of_lt (by omega)]; exact h1
  · simp only [↓reduceIte, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    have h1 : (v.extractLsb' 0 16).toNat < 2 ^ 16 := (v.extractLsb' 0 16).isLt
    rw [Nat.mod_eq_of_lt (by omega)]; exact h1

/-- Helper: `s.advanceIT` equals `{ s with itState := nextIt }` whenever `!s.inITBlock → s.itState = 0#8`. -/
private theorem advanceIT_state (s : State) (hclear : !s.inITBlock → s.itState = 0#8) :
    (s.setPc pc').advanceIT =
      { s with pc := pc', itState := if s.inITBlock then State.itAdvance s.itState else 0#8 } := by
  unfold State.inITBlock at hclear ⊢
  unfold State.advanceIT State.setPc State.inITBlock
  dsimp only
  by_cases hin : (s.itState.toNat &&& 0xF != 0) = true
  · simp [hin]
  · simp only [hin, Bool.false_eq_true, ↓reduceIte]
    have h0 : s.itState = 0#8 := hclear (by simp [hin])
    cases s; simp only at h0 ⊢; rw [h0]

private theorem foldr_max_ge {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : α), a ∈ l → f a ≤ l.foldr (fun x m => max (f x) m) 0
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | hm
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (foldr_max_ge f xs a hm) (Nat.le_max_right ..)

private theorem addWithCarry_comm (x y : Word32) (c : Bool) :
    addWithCarry x y c = addWithCarry y x c := by
  unfold addWithCarry
  have h1 : x.toNat + y.toNat + (if c then 1 else 0) = y.toNat + x.toNat + (if c then 1 else 0) := by omega
  have h2 : x.toInt + y.toInt + Int.ofNat (if c then 1 else 0) = y.toInt + x.toInt + Int.ofNat (if c then 1 else 0) := by omega
  dsimp only
  rw [h1, h2]

private theorem exec_not_skipped {prof : Profile} {i : Instr} {s : State}
    (hprof : prof.allowsFeature i.feature = true)
    (hill : itIllegal i s = false)
    (hcond : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    (hsp : spWriteGuard i s = true) :
    exec prof i s =
      let nextPc := s.pc + BitVec.ofNat 32 i.width
      let inIT := s.inITBlock
      let effFlags (sf sup : Bool) : Bool := sf && !(sup && inIT)
      let finish (s' : State) : State := (s'.setPc nextPc).advanceIT
      match i with
      | .movImm rd imm sf sup c? _ =>
        if rd == Reg4.pc then none
        else
          let s1 := s.setReg rd imm
          let s2 := if effFlags sf sup then s1.setNZC imm.msb (imm == 0#32) (c?.getD s.flagC) else s1
          some (finish s2)
      | .movt rd imm16 =>
        if rd == Reg4.pc || rd == Reg4.sp then none
        else
          let lo := (s.reg rd).extractLsb' 0 16
          let res : Word32 := imm16 ++ lo
          some (finish (s.setReg rd res))
      | .movReg rd rm sf _ =>
        let v := s.reg rm
        if rd == Reg4.pc then
          if sf then none else
          if v.toNat ≥ 0xF0000000 || v.getLsbD 0 then none
          else some ((s.setPc v).advanceIT)
        else
          let s1 := s.setReg rd v
          let s2 := if sf then s1.setNZC v.msb (v == 0#32) s.flagC else s1
          some (finish s2)
      | .mvnImm rd imm sf c? =>
        if rd == Reg4.pc then none
        else
          let res := ~~~imm
          let s1 := s.setReg rd res
          let s2 := if sf then s1.setNZC res.msb (res == 0#32) (c?.getD s.flagC) else s1
          some (finish s2)
      | .mvnReg rd rm sh amt sf sup _ =>
        if rd == Reg4.pc then none
        else
          let (sv, cout) := shiftC (s.reg rm) sh amt s.flagC
          let res := ~~~sv
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZC res.msb (res == 0#32) cout else s1
          some (finish s2)
      | .adr rd imm _ =>
        if rd == Reg4.pc then none
        else
          let res := alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm
          some (finish (s.setReg rd res))
      | .addImm rd rn imm sf sup _ =>
        if rd == Reg4.pc then none
        else
          let (res, cout, ovf) := addWithCarry (s.reg rn) imm false
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
          some (finish s2)
      | .subImm rd rn imm sf sup _ =>
        if rd == Reg4.pc then none
        else
          let (res, cout, ovf) := addWithCarry (s.reg rn) (~~~imm) true
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
          some (finish s2)
      | .rsbImm rd rn imm sf sup _ =>
        if rd == Reg4.pc then none
        else
          let (res, cout, ovf) := addWithCarry (~~~(s.reg rn)) imm true
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
          some (finish s2)
      | .addReg rd rn rm sh amt sf sup _ =>
        if rd == Reg4.pc then none
        else
          let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
          let (res, cout, ovf) := addWithCarry (s.reg rn) sv false
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
          some (finish s2)
      | .subReg rd rn rm sh amt sf sup _ =>
        if rd == Reg4.pc then none
        else
          let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
          let (res, cout, ovf) := addWithCarry (s.reg rn) (~~~sv) true
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
          some (finish s2)
      | .rsbReg rd rn rm sh amt sf =>
        if rd == Reg4.pc then none
        else
          let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
          let (res, cout, ovf) := addWithCarry (~~~(s.reg rn)) sv true
          let s1 := s.setReg rd res
          let s2 := if sf then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
          some (finish s2)
      | .adcReg rd rn rm sh amt sf sup _ =>
        if rd == Reg4.pc then none
        else
          let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
          let (res, cout, ovf) := addWithCarry (s.reg rn) sv s.flagC
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
          some (finish s2)
      | .sbcReg rd rn rm sh amt sf sup _ =>
        if rd == Reg4.pc then none
        else
          let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
          let (res, cout, ovf) := addWithCarry (s.reg rn) (~~~sv) s.flagC
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZCV res.msb (res == 0#32) cout ovf else s1
          some (finish s2)
      | .cmpImm rn imm _ =>
        let (res, cout, ovf) := addWithCarry (s.reg rn) (~~~imm) true
        some (finish (s.setNZCV res.msb (res == 0#32) cout ovf))
      | .cmnImm rn imm =>
        let (res, cout, ovf) := addWithCarry (s.reg rn) imm false
        some (finish (s.setNZCV res.msb (res == 0#32) cout ovf))
      | .cmpReg rn rm sh amt _ =>
        let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
        let (res, cout, ovf) := addWithCarry (s.reg rn) (~~~sv) true
        some (finish (s.setNZCV res.msb (res == 0#32) cout ovf))
      | .cmnReg rn rm sh amt _ =>
        let (sv, _) := shiftC (s.reg rm) sh amt s.flagC
        let (res, cout, ovf) := addWithCarry (s.reg rn) sv false
        some (finish (s.setNZCV res.msb (res == 0#32) cout ovf))
      | .tstImm rn imm c? =>
        let res := s.reg rn &&& imm
        some (finish (s.setNZC res.msb (res == 0#32) (c?.getD s.flagC)))
      | .tstReg rn rm sh amt _ =>
        let (sv, cout) := shiftC (s.reg rm) sh amt s.flagC
        let res := s.reg rn &&& sv
        some (finish (s.setNZC res.msb (res == 0#32) cout))
      | .logImm op rd rn imm sf c? =>
        if rd == Reg4.pc then none
        else
          let res := evalLog op (s.reg rn) imm
          let s1 := s.setReg rd res
          let s2 := if sf then s1.setNZC res.msb (res == 0#32) (c?.getD s.flagC) else s1
          some (finish s2)
      | .logReg op rd rn rm sh amt sf sup _ =>
        if rd == Reg4.pc then none
        else
          let (sv, cout) := shiftC (s.reg rm) sh amt s.flagC
          let res := evalLog op (s.reg rn) sv
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZC res.msb (res == 0#32) cout else s1
          some (finish s2)
      | .shiftImm sh rd rm amt sf sup _ =>
        if rd == Reg4.pc then none
        else
          let (res, cout) := shiftC (s.reg rm) sh amt s.flagC
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZC res.msb (res == 0#32) cout else s1
          some (finish s2)
      | .shiftReg op rd rn rm sf sup _ =>
        if rd == Reg4.pc then none
        else
          let amt := (s.reg rm).toNat &&& 0xFF
          let (res, cout) := shiftC (s.reg rn) op amt s.flagC
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZC res.msb (res == 0#32) cout else s1
          some (finish s2)
      | .extend signed half rd rm rot _ =>
        if rd == Reg4.pc then none
        else
          let (rotated, _) := shiftC (s.reg rm) .ror rot s.flagC
          let res : Word32 :=
            match signed, half with
            | false, false => (rotated.extractLsb' 0 8).setWidth 32
            | true,  false => (rotated.extractLsb' 0 8).signExtend 32
            | false, true  => (rotated.extractLsb' 0 16).setWidth 32
            | true,  true  => (rotated.extractLsb' 0 16).signExtend 32
          some (finish (s.setReg rd res))
      | .bfx signed rd rn lsb wm1 =>
        if rd == Reg4.pc || lsb + wm1 + 1 > 32 then none
        else
          let w := wm1 + 1
          let raw := (s.reg rn >>> lsb) &&& BitVec.ofNat 32 ((1 <<< w) - 1)
          let res :=
            if signed && raw.getLsbD (w - 1) then
              raw ||| (~~~BitVec.ofNat 32 ((1 <<< w) - 1))
            else raw
          some (finish (s.setReg rd res))
      | .bfc rd lsb msb =>
        if rd == Reg4.pc || msb < lsb || msb ≥ 32 then none
        else
          let w := msb - lsb + 1
          let mask := (BitVec.ofNat 32 ((1 <<< w) - 1)) <<< lsb
          some (finish (s.setReg rd (s.reg rd &&& ~~~mask)))
      | .bfi rd rn lsb msb =>
        if rd == Reg4.pc || msb < lsb || msb ≥ 32 then none
        else
          let w := msb - lsb + 1
          let lowMask := BitVec.ofNat 32 ((1 <<< w) - 1)
          let mask := lowMask <<< lsb
          let ins := (s.reg rn &&& lowMask) <<< lsb
          some (finish (s.setReg rd ((s.reg rd &&& ~~~mask) ||| ins)))
      | .sat signed rd rn satBits sh amt =>
        if rd == Reg4.pc then none
        else
          let (sv, _) := shiftC (s.reg rn) sh amt s.flagC
          let (res, q) := if signed then signedSat sv.toInt satBits else unsignedSat sv.toInt satBits
          some (finish ((s.setReg rd res).setQ q))
      | .clz rd rm =>
        if rd == Reg4.pc then none
        else some (finish (s.setReg rd (BitVec.ofNat 32 (clz32 (s.reg rm)))))
      | .rev kind rd rm _ =>
        if rd == Reg4.pc then none
        else some (finish (s.setReg rd (rev32 kind (s.reg rm))))
      | .mul rd rn rm sf sup _ =>
        if rd == Reg4.pc then none
        else
          let res := s.reg rn * s.reg rm
          let s1 := s.setReg rd res
          let s2 := if effFlags sf sup then s1.setNZC res.msb (res == 0#32) s.flagC else s1
          some (finish s2)
      | .mla rd rn rm ra =>
        if rd == Reg4.pc then none
        else some (finish (s.setReg rd (s.reg rn * s.reg rm + s.reg ra)))
      | .mls rd rn rm ra =>
        if rd == Reg4.pc then none
        else some (finish (s.setReg rd (s.reg ra - s.reg rn * s.reg rm)))
      | .umull rdLo rdHi rn rm =>
        if rdLo == Reg4.pc || rdHi == Reg4.pc || rdLo == rdHi then none
        else
          let p : BitVec 64 := (s.reg rn).setWidth 64 * (s.reg rm).setWidth 64
          some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
      | .smull rdLo rdHi rn rm =>
        if rdLo == Reg4.pc || rdHi == Reg4.pc || rdLo == rdHi then none
        else
          let p : BitVec 64 := (s.reg rn).signExtend 64 * (s.reg rm).signExtend 64
          some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
      | .umlal rdLo rdHi rn rm =>
        if rdLo == Reg4.pc || rdHi == Reg4.pc || rdLo == rdHi then none
        else
          let acc : BitVec 64 := (s.reg rdHi) ++ (s.reg rdLo)
          let p : BitVec 64 := (s.reg rn).setWidth 64 * (s.reg rm).setWidth 64 + acc
          some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
      | .smlal rdLo rdHi rn rm =>
        if rdLo == Reg4.pc || rdHi == Reg4.pc || rdLo == rdHi then none
        else
          let acc : BitVec 64 := (s.reg rdHi) ++ (s.reg rdLo)
          let p : BitVec 64 := (s.reg rn).signExtend 64 * (s.reg rm).signExtend 64 + acc
          some (finish ((s.setReg rdLo (p.extractLsb' 0 32)).setReg rdHi (p.extractLsb' 32 32)))
      | .div signed rd rn rm =>
        if rd == Reg4.pc || s.reg rm == 0#32 then none
        else
          let res := if signed then (s.reg rn).sdiv (s.reg rm) else (s.reg rn) / (s.reg rm)
          some (finish (s.setReg rd res))
      | .ldr wid signed rt rn mode _ =>
        let (ea, wb) := evalAddrMode s rn mode
        if !decide (aligned32 ea wid.bytes) then none
        else
          let v := loadMemVal s.mem ea wid signed
          let s1 := match (generalizing := false) wb with
            | some a => if rn == Reg4.pc then s else s.setReg rn a
            | none => s
          if rt == Reg4.pc then
            if wid != .w then none
            else (bxWritePC v).map fun tgt => (s1.setPc tgt).advanceIT
          else some (finish (s1.setReg rt v))
      | .str wid rt rn mode _ =>
        let (ea, wb) := evalAddrMode s rn mode
        if !decide (aligned32 ea wid.bytes) || rt == Reg4.pc then none
        else
          let m' := writeLE s.mem ea (s.reg rt).toNat wid.bytes
          let s1 := s.setMem m'
          let s2 := match (generalizing := false) wb with
            | some a => if rn == Reg4.pc then s1 else s1.setReg rn a
            | none => s1
          some (finish s2)
      | .ldrLit wid signed rt imm _ =>
        let ea := alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm
        if !decide (aligned32 ea wid.bytes) then none
        else
          let v := loadMemVal s.mem ea wid signed
          if rt == Reg4.pc then
            if wid != .w then none
            else (bxWritePC v).map fun tgt => (s.setPc tgt).advanceIT
          else some (finish (s.setReg rt v))
      | .ldrd rt rt2 rn mode =>
        let (ea, wb) := evalDualMode s rn mode
        if !decide (aligned32 ea 4) || rt == Reg4.pc || rt2 == Reg4.pc || rt == rt2 then none
        else
          let v1 := read32 s.mem ea
          let v2 := read32 s.mem (ea + 4#32)
          let s1 := match (generalizing := false) wb with
            | some a => if rn == Reg4.pc then s else s.setReg rn a
            | none => s
          some (finish ((s1.setReg rt v1).setReg rt2 v2))
      | .strd rt rt2 rn mode =>
        let (ea, wb) := evalDualMode s rn mode
        if !decide (aligned32 ea 4) || rt == Reg4.pc || rt2 == Reg4.pc then none
        else
          let m1 := writeLE s.mem ea (s.reg rt).toNat 4
          let m2 := writeLE m1 (ea + 4#32) (s.reg rt2).toNat 4
          let s1 := s.setMem m2
          let s2 := match (generalizing := false) wb with
            | some a => if rn == Reg4.pc then s1 else s1.setReg rn a
            | none => s1
          some (finish s2)
      | .push rl _ =>
        if rl.getLsbD 13 || rl.getLsbD 15 then none
        else
          let n := 4 * popcount16 rl
          let newSp := s.reg Reg4.sp - BitVec.ofNat 32 n
          if !decide (aligned32 newSp 4) then none
          else
            let m' := storeRegs s.mem newSp s (regListIndices rl)
            some (finish ((s.setMem m').setReg Reg4.sp newSp))
      | .pop rl _ =>
        if rl.getLsbD 13 then none
        else
          let sp0 := s.reg Reg4.sp
          if !decide (aligned32 sp0 4) then none
          else
            let n := 4 * popcount16 rl
            let newSp := sp0 + BitVec.ofNat 32 n
            let (s1, pcv?) := loadRegs s s.mem sp0 (regListIndices rl)
            let s2 := s1.setReg Reg4.sp newSp
            match pcv? with
            | none => some (finish s2)
            | some pcv => (bxWritePC pcv).map fun tgt => (s2.setPc tgt).advanceIT
      | .ldm rn rl wb _ =>
        if rn == Reg4.pc then none
        else
          let base := s.reg rn
          if !decide (aligned32 base 4) then none
          else
            let n := 4 * popcount16 rl
            let (s1, pcv?) := loadRegs s s.mem base (regListIndices rl)
            let s2 := if wb && !rl.getLsbD rn.val then s1.setReg rn (base + BitVec.ofNat 32 n) else s1
            match pcv? with
            | none => some (finish s2)
            | some pcv => (bxWritePC pcv).map fun tgt => (s2.setPc tgt).advanceIT
      | .stm rn rl wb _ =>
        if rn == Reg4.pc || rl.getLsbD 15 then none
        else
          let base := s.reg rn
          if !decide (aligned32 base 4) then none
          else
            let n := 4 * popcount16 rl
            let m' := storeRegs s.mem base s (regListIndices rl)
            let s1 := s.setMem m'
            let s2 := if wb then s1.setReg rn (base + BitVec.ofNat 32 n) else s1
            some (finish s2)
      | .b imm _ =>
        let tgt := (s.pc + 4#32) + BitVec.ofInt 32 imm
        if tgt.getLsbD 0 then none else some ((s.setPc tgt).advanceIT)
      | .bCond cond imm _ =>
        if inIT then none
        else if condHolds cond s.flagN s.flagZ s.flagC s.flagV then
          let tgt := (s.pc + 4#32) + BitVec.ofInt 32 imm
          if tgt.getLsbD 0 then none else some (s.setPc tgt)
        else some (s.setPc nextPc)
      | .cbz nz rn imm =>
        let isZero := s.reg rn == 0#32
        let taken := if nz then !isZero else isZero
        if taken then
          let tgt := (s.pc + 4#32) + BitVec.ofNat 32 imm
          if tgt.getLsbD 0 then none else some (s.setPc tgt)
        else some (s.setPc nextPc)
      | .bl imm =>
        let tgt := (s.pc + 4#32) + BitVec.ofInt 32 imm
        let retAddr := (s.pc + 4#32) ||| 1#32
        if tgt.getLsbD 0 then none
        else some (((s.setReg Reg4.lr retAddr).setPc tgt).advanceIT)
      | .bx rm =>
        (bxWritePC (s.reg rm)).map fun tgt => (s.setPc tgt).advanceIT
      | .blx rm =>
        let rawTgt := s.reg rm
        if !rawTgt.getLsbD 0 then none
        else
          let retAddr := (s.pc + 2#32) ||| 1#32
          let tgt := rawTgt &&& 0xFFFFFFFE#32
          some (((s.setReg Reg4.lr retAddr).setPc tgt).advanceIT)
      | .it firstCond mask =>
        if firstCond == 0xF#4 || mask == 0#4 then none
        else
          let newIt : BitVec 8 := firstCond ++ mask
          some { s with pc := nextPc, itState := newIt }
      | .nop _ => some (finish s)
      | .smlaxy rd rn rm ra nTop mTop =>
        if rd == Reg4.pc then none
        else
          let op1 := signExtendHalf (s.reg rn) nTop
          let op2 := signExtendHalf (s.reg rm) mTop
          let exact : Int := op1 * op2 + (s.reg ra).toInt
          let res : Word32 := BitVec.ofInt 32 exact
          let ovf : Bool := decide (res.toInt ≠ exact)
          some (finish ((s.setReg rd res).setQ ovf))
      | .smulxy rd rn rm nTop mTop =>
        if rd == Reg4.pc then none
        else
          let op1 := signExtendHalf (s.reg rn) nTop
          let op2 := signExtendHalf (s.reg rm) mTop
          let res : Word32 := BitVec.ofInt 32 (op1 * op2)
          some (finish (s.setReg rd res))
      | .smuad rd rn rm x =>
        if rd == Reg4.pc then none
        else
          let r2 := if x then (shiftC (s.reg rm) .ror 16 false).1 else s.reg rm
          let p1 := signExtendHalf (s.reg rn) false * signExtendHalf r2 false
          let p2 := signExtendHalf (s.reg rn) true * signExtendHalf r2 true
          let exact : Int := p1 + p2
          let res : Word32 := BitVec.ofInt 32 exact
          let ovf : Bool := decide (res.toInt ≠ exact)
          some (finish ((s.setReg rd res).setQ ovf))
      | .smlad rd rn rm ra x =>
        if rd == Reg4.pc then none
        else
          let r2 := if x then (shiftC (s.reg rm) .ror 16 false).1 else s.reg rm
          let p1 := signExtendHalf (s.reg rn) false * signExtendHalf r2 false
          let p2 := signExtendHalf (s.reg rn) true * signExtendHalf r2 true
          let exact : Int := p1 + p2 + (s.reg ra).toInt
          let res : Word32 := BitVec.ofInt 32 exact
          let ovf : Bool := decide (res.toInt ≠ exact)
          some (finish ((s.setReg rd res).setQ ovf))
      | .qaddsub sub dbl rd rm rn =>
        if rd == Reg4.pc then none
        else
          let (rnVal, q1) :=
            if dbl then signedSat (2 * (s.reg rn).toInt) 32
            else (s.reg rn, false)
          let exact := if sub then (s.reg rm).toInt - rnVal.toInt else (s.reg rm).toInt + rnVal.toInt
          let (res, q2) := signedSat exact 32
          some (finish ((s.setReg rd res).setQ (q1 || q2)))
      | .padd16 signed sub rd rn rm =>
        if rd == Reg4.pc then none
        else
          let lo1 := (s.reg rn).extractLsb' 0 16
          let hi1 := (s.reg rn).extractLsb' 16 16
          let lo2 := (s.reg rm).extractLsb' 0 16
          let hi2 := (s.reg rm).extractLsb' 16 16
          let rLo : BitVec 16 := if sub then lo1 - lo2 else lo1 + lo2
          let rHi : BitVec 16 := if sub then hi1 - hi2 else hi1 + hi2
          let _ := signed
          some (finish (s.setReg rd (rHi ++ rLo)))
      | .fpUnsupported _ | .sysUnsupported _ _ => none := by
  unfold exec
  have h1 : (!prof.allowsFeature i.feature) = false := by simp [hprof]
  simp only [h1, Bool.false_eq_true, ↓reduceIte, hill]
  by_cases hin : s.inITBlock = true
  · simp only [hin, hcond hin, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hsp]
    cases i <;> first | rfl | (rename_i a b _ _ _ _; cases a <;> cases b <;> rfl)
  · simp only [hin, Bool.false_eq_true, Bool.false_and, ↓reduceIte, hsp, Bool.not_true]
    cases i <;> first | rfl | (rename_i a b _ _ _ _; cases a <;> cases b <;> rfl)

/-- Eliminate a checker `if ent … .ff then true else m` whose condition is known false. -/
private theorem ite_true_elim {b m : Bool} (h : (if b = true then true else m) = true)
    (hb : b = false) : m = true := by
  subst hb; simpa using h

/-- Pure-instruction `finish` helper: given `s'` matching `S'` (with no `pc` in `S'.regs`),
    executing `(s'.setPc (f.pcOf (k + 1))).advanceIT` steps to `k + 1`. -/
private theorem finish_step_reach {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {S' : Ty} {s sMid : State} {ι ι' : Val} {k : Nat} {i : Instr}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hk : k < f.size) (hd : InD D s)
    (hi : c.instr s.pc = some i)
    (hok : InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) i s)
    (hpc : s.pc = f.pcOf k)
    (hw : f.offOf (k + 1) = f.offOf k + i.width)
    (hex : exec prof i s = some ((sMid.setPc (s.pc + BitVec.ofNat 32 i.width)).advanceIT))
    (hnoPc : ∀ p ∈ S'.regs, p.1 ≠ Reg4.pc)
    (hitWf : !sMid.inITBlock → sMid.itState = 0#8)
    (hholds : Holds f E S' sMid ι')
    (hitEq : (if sMid.inITBlock then State.itAdvance sMid.itState else 0#8) =
             (if (S'.it.toNat &&& 0xF) != 0 then State.itAdvance S'.it else 0#8))
    (hlow : ∀ x < f.fresh, ι' x = ι x)
    (hedge : f.edgeOk k (k + 1) { S' with it := if (S'.it.toNat &&& 0xF) != 0 then State.itAdvance S'.it else 0#8 } = true) :
    Reach prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) D (PointPost f E D (k, ι)) s := by
  have hpcNext : s.pc + BitVec.ofNat 32 i.width = f.pcOf (k + 1) := by
    rw [hpc]; exact pcOf_step hw
  rw [hpcNext, advanceIT_state sMid hitWf, hitEq] at hex
  have hstep : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s
      { sMid with pc := f.pcOf (k + 1), itState := if (S'.it.toNat &&& 0xF) != 0 then State.itAdvance S'.it else 0#8 } :=
    .exec hd.2 hi hok hex
  have hholds' := hholds.setPc_it hnoPc (f.pcOf (k + 1)) (if (S'.it.toNat &&& 0xF) != 0 then State.itAdvance S'.it else 0#8)
  exact step_to_edge sf he hpre hk hd hstep rfl hholds' hlow hedge

/-! ## Single-instruction soundness (`stepExecuted_sound` and `instrOk_sound`) -/

/-- Helper: prove `Holds` for `setFlagsOpt` when the concrete step uses `setNZC` (flag-destroying). -/
private theorem holds_setFlagsOpt_nzc {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (h : Holds f E S s ι) (sf sup inIT : Bool) (n z cv : Bool) :
    let eff := sf && !(sup && inIT)
    Holds f E (if eff then { S with flags := none } else S)
      (if eff then s.setNZC n z cv else s) ι := by
  intro eff
  cases eff <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact h
  · exact h.setNZC_none n z cv

/-- Helper: prove `Holds` for `setFlagsOpt` when the concrete step uses `setNZCV` with `flags := none`. -/
private theorem holds_setFlagsOpt_nzcv_none {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (h : Holds f E S s ι) (sf sup inIT : Bool) (n z cv v : Bool) :
    let eff := sf && !(sup && inIT)
    Holds f E (if eff then { S with flags := none } else S)
      (if eff then s.setNZCV n z cv v else s) ι := by
  intro eff
  cases eff <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact h
  · exact h.setFlags_none n z cv v

/-- Helper: prove `Holds` for `setFlagsOpt` with `addWithCarry ... false` (`sub := false`). -/
private theorem holds_setFlagsOpt_add {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    {va vb : Word32} {a b : IExpr}
    (h : Holds f E S s ι) (ha : HasInt32 ι va a) (hb : HasInt32 ι vb b)
    (sf sup inIT : Bool) :
    let eff := sf && !(sup && inIT)
    let awc := addWithCarry va vb false
    Holds f E (if eff then { S with flags := some { sub := false, a := a, b := b } } else S)
      (if eff then s.setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2 else s) ι := by
  intro eff awc
  cases eff <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact h
  · exact h.setFlags_add ha hb

/-- Helper: prove `Holds` for `setFlagsOpt` with `addWithCarry ... true` (`sub := true`). -/
private theorem holds_setFlagsOpt_sub {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    {va vb : Word32} {a b : IExpr}
    (h : Holds f E S s ι) (ha : HasInt32 ι va a) (hb : HasInt32 ι vb b)
    (sf sup inIT : Bool) :
    let eff := sf && !(sup && inIT)
    let awc := addWithCarry va (~~~vb) true
    Holds f E (if eff then { S with flags := some { sub := true, a := a, b := b } } else S)
      (if eff then s.setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2 else s) ι := by
  intro eff awc
  cases eff <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact h
  · exact h.setFlags_sub ha hb

private theorem evalAddrMode_sound {ι : Val} {s : State} {S : Ty} {f : Fn} {E : Env32}
    (h : Holds f E S s ι) {rn : Reg4} {mode : AddrMode} {eaE : IExpr} {wbE : Option IExpr}
    (hmode : (match S.reg rn, mode with
      | some b, .off imm => some (b.add (.lit imm), none)
      | some b, .pre imm => some (b.add (.lit imm), some (b.add (.lit imm)))
      | some b, .post imm => some (b, some (b.add (.lit imm)))
      | some b, .reg rm sh => (S.reg rm).map fun m => (b.add (m.smul (Int.ofNat (2 ^ sh))), none)
      | none, _ => none) = some (eaE, wbE)) :
    HasInt32 ι (evalAddrMode s rn mode).1 eaE ∧
    (((evalAddrMode s rn mode).2 = none ∧ wbE = none) ∨
     (∃ a e, (evalAddrMode s rn mode).2 = some a ∧ wbE = some e ∧ HasInt32 ι a e)) := by
  cases hsr : S.reg rn with
  | none => rw [hsr] at hmode; cases hmode
  | some b =>
    rw [hsr] at hmode
    have hb : HasInt32 ι (s.reg rn) b := h.regs (rn, b) (lookup_mem hsr)
    cases mode with
    | off imm =>
      cases hmode
      exact ⟨hasInt32_add_int imm hb, .inl ⟨rfl, rfl⟩⟩
    | pre imm =>
      cases hmode
      exact ⟨hasInt32_add_int imm hb, .inr ⟨_, _, rfl, rfl, hasInt32_add_int imm hb⟩⟩
    | post imm =>
      cases hmode
      exact ⟨hb, .inr ⟨_, _, rfl, rfl, hasInt32_add_int imm hb⟩⟩
    | reg rm sh =>
      dsimp only at hmode
      cases hsm : S.reg rm with
      | none => rw [hsm] at hmode; cases hmode
      | some m =>
        rw [hsm] at hmode; cases hmode
        have hm : HasInt32 ι (s.reg rm) m := h.regs (rm, m) (lookup_mem hsm)
        have hsh : HasInt32 ι (s.reg rm <<< sh) (m.smul (Int.ofNat (2 ^ sh))) := by
          rw [hasInt32_iff] at hm ⊢
          simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, IExpr.eval_smul, Int.ofNat_eq_natCast]
          rw [Int.natCast_emod, Int.natCast_mul, Int.mul_emod, hm, ← Int.mul_emod, Int.mul_comm]
          have e32 : (((2 : Nat) ^ 32 : Nat) : Int) = 2 ^ 32 := rfl
          rw [e32, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        exact ⟨hasInt32_add hb hsh, .inl ⟨rfl, rfl⟩⟩

private theorem evalDualMode_sound {ι : Val} {s : State} {S : Ty} {f : Fn} {E : Env32}
    (h : Holds f E S s ι) {rn : Reg4} {mode : DualMode} {eaE : IExpr} {wbE : Option IExpr}
    (hmode : (match S.reg rn, mode with
      | some b, .off imm => some (b.add (.lit imm), none)
      | some b, .pre imm => some (b.add (.lit imm), some (b.add (.lit imm)))
      | some b, .post imm => some (b, some (b.add (.lit imm)))
      | none, _ => none) = some (eaE, wbE)) :
    HasInt32 ι (evalDualMode s rn mode).1 eaE ∧
    (((evalDualMode s rn mode).2 = none ∧ wbE = none) ∨
     (∃ a e, (evalDualMode s rn mode).2 = some a ∧ wbE = some e ∧ HasInt32 ι a e)) := by
  cases hsr : S.reg rn with
  | none => rw [hsr] at hmode; cases hmode
  | some b =>
    rw [hsr] at hmode
    have hb : HasInt32 ι (s.reg rn) b := h.regs (rn, b) (lookup_mem hsr)
    cases mode with
    | off imm => cases hmode; exact ⟨hasInt32_add_int imm hb, .inl ⟨rfl, rfl⟩⟩
    | pre imm => cases hmode; exact ⟨hasInt32_add_int imm hb, .inr ⟨_, _, rfl, rfl, hasInt32_add_int imm hb⟩⟩
    | post imm => cases hmode; exact ⟨hb, .inr ⟨_, _, rfl, rfl, hasInt32_add_int imm hb⟩⟩

/-- A word congruent to a multiple of 4 has bits [1:0] clear: it may be written to SP. -/
private theorem spWriteOk_of_dvd {ι : Val} {v : Word32} {e : IExpr} (hv : HasInt32 ι v e)
    (hd : (Constr.dvd 4 e).holds ι) (r : Reg4) : spWriteOk r v = true := by
  have hdv : e.eval ι % 4 = 0 := by simpa [Constr.holds, Constr.eval] using hd
  rw [hasInt32_iff] at hv
  have e32 : (2 : Int) ^ 32 = 4294967296 := rfl
  rw [e32] at hv
  have h4 : v.toNat % 4 = 0 := by omega
  have hand : v &&& 3#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using h4
  simp [spWriteOk, hand]

/-- The checker's SP alignment check (`Fn.spGuard`) makes the model's (`spWriteGuard`) pass. -/
private theorem spGuard_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {i : Instr}
    (h : Holds f E S s ι) (hH : ∀ p ∈ f.hypsOf S, p.holds ι) (hg : f.spGuard S i = true) :
    spWriteGuard i s = true := by
  have al : ∀ {v : Word32} {e : IExpr} (r : Reg4), HasInt32 ι v e →
      ent (f.hypsOf S) (.dvd 4 e) = true → spWriteOk r v = true :=
    fun r hv he => spWriteOk_of_dvd hv (ent_sound he ι hH) r
  have notSp : ∀ {r : Reg4} (v : Word32), r ≠ Reg4.sp → spWriteOk r v = true := by
    intro r v hr; simp [spWriteOk, hr]
  -- the writeback of `LDR`/`STR`
  have wb : ∀ (rn : Reg4) (mode : AddrMode),
      (rn != Reg4.sp ||
        match S.reg rn, mode with
        | _, .off _ | _, .reg .. => true
        | some b, .pre imm | some b, .post imm => ent (f.hypsOf S) (.dvd 4 (b.add (.lit imm)))
        | none, _ => false) = true →
      (evalAddrMode s rn mode).2.all (spWriteOk rn) = true := by
    intro rn mode hw
    by_cases hrn : rn = Reg4.sp
    · subst hrn
      simp only [bne_self_eq_false, Bool.false_or] at hw
      cases mode with
      | off _ => rfl
      | reg _ _ => rfl
      | pre imm =>
        cases hsr : S.reg Reg4.sp with
        | none => rw [hsr] at hw; cases hw
        | some b =>
          rw [hsr] at hw
          simpa [evalAddrMode] using
            al Reg4.sp (hasInt32_add_int imm (h.regs (Reg4.sp, b) (lookup_mem hsr))) hw
      | post imm =>
        cases hsr : S.reg Reg4.sp with
        | none => rw [hsr] at hw; cases hw
        | some b =>
          rw [hsr] at hw
          simpa [evalAddrMode] using
            al Reg4.sp (hasInt32_add_int imm (h.regs (Reg4.sp, b) (lookup_mem hsr))) hw
    · cases (evalAddrMode s rn mode).2 with
      | none => rfl
      | some a => simpa using notSp a hrn
  unfold Fn.spGuard at hg
  unfold spWriteGuard
  cases i with
  | addImm rd rn imm sf sup w =>
    dsimp only at hg ⊢
    by_cases hrd : rd = Reg4.sp
    · subst hrd
      simp only [bne_self_eq_false, Bool.false_or, Option.any_eq_true] at hg
      obtain ⟨a, hsr, ha⟩ := hg
      rw [addWithCarry_add_val]
      exact al _ (hasInt32_add (h.regs (rn, a) (lookup_mem hsr)) (by
        unfold HasInt32; simp [IExpr.eval_lit])) ha
    · exact notSp _ hrd
  | subImm rd rn imm sf sup w =>
    dsimp only at hg ⊢
    by_cases hrd : rd = Reg4.sp
    · subst hrd
      simp only [bne_self_eq_false, Bool.false_or, Option.any_eq_true] at hg
      obtain ⟨a, hsr, ha⟩ := hg
      rw [addWithCarry_sub_val]
      exact al _ (hasInt32_sub (h.regs (rn, a) (lookup_mem hsr)) (by
        unfold HasInt32; simp [IExpr.eval_lit])) ha
    · exact notSp _ hrd
  | addReg rd rn rm sh amt sf sup w =>
    dsimp only at hg ⊢
    by_cases hrd : rd = Reg4.sp
    · subst hrd
      simp only [bne_self_eq_false, Bool.false_or] at hg
      cases hsr : S.reg rn with
      | none => rw [hsr] at hg; cases hg
      | some a =>
        cases hsb : (S.reg rm).bind (fun e => Fn.evalShiftExpr e sh amt) with
        | none => rw [hsr, hsb] at hg; cases hg
        | some b =>
          rw [hsr, hsb] at hg
          rw [addWithCarry_add_val]
          cases hsm : S.reg rm with
          | none => rw [hsm] at hsb; cases hsb
          | some em =>
            rw [hsm] at hsb
            exact al _ (hasInt32_add (h.regs (rn, a) (lookup_mem hsr))
              (evalShiftExpr_sound (h.regs (rm, em) (lookup_mem hsm)) hsb)) hg
    · exact notSp _ hrd
  | movReg rd rm sf w =>
    dsimp only at hg ⊢
    by_cases hrd : rd = Reg4.sp
    · subst hrd
      simp only [bne_self_eq_false, Bool.false_or, Option.any_eq_true] at hg
      obtain ⟨e, hsr, he⟩ := hg
      exact al _ (h.regs (rm, e) (lookup_mem hsr)) he
    · exact notSp _ hrd
  | ldr w signed rt rn mode width =>
    dsimp only at hg ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hg
    obtain ⟨hrt, hw⟩ := hg
    simp only [Bool.and_eq_true]
    exact ⟨notSp _ hrt, wb rn mode hw⟩
  | str w rt rn mode width =>
    dsimp only at hg ⊢
    exact wb rn mode hg
  | ldrLit w signed rt imm width =>
    dsimp only at hg ⊢
    simp only [bne_iff_ne, ne_eq] at hg
    exact notSp _ hg
  | _ => rfl

set_option maxHeartbeats 4000000 in
/-- Soundness of executing instruction `i` (not skipped by IT) checked by `Fn.stepExecuted`. -/
theorem stepExecuted_sound {prof : Profile} {c : Code} {f : Fn} {E : Env32} {D : Dom32}
    {S : Ty} {s : State} {ι : Val} {k : Nat} {i : Instr}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hprot : Protected c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0))
    (hcall : f.CalleesOk prof c D E.T)
    (hk : k < f.size) (hpc : s.pc = f.pcOf k) (hd : InD D s)
    (hi : c.instr s.pc = some i)
    (hprof : prof.allowsFeature i.feature = true)
    (hw : f.offOf (k + 1) = f.offOf k + i.width)
    (hill : itIllegal i s = false)
    (hcond : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    (hnoPc : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc)
    (hitWf : !s.inITBlock → s.itState = 0#8)
    (h : Holds f E S s ι)
    (hstep : f.stepExecuted k S i = true) :
    Reach prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) D (PointPost f E D (k, ι)) s := by
  have hH := baseFacts_hold sf he rfl hpre h
  obtain ⟨hsg, hstep⟩ : f.spGuard S i = true ∧ f.stepBody k S i = true := by
    unfold Fn.stepExecuted at hstep; simpa only [Bool.and_eq_true] using hstep
  have hinIT : s.inITBlock = ((S.it.toNat &&& 0xF) != 0) := by
    unfold State.inITBlock; rw [h.it]
  have hitEq : (if s.inITBlock then State.itAdvance s.itState else 0#8) =
      (if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8) := by
    rw [hinIT, h.it]
  have hPureOk : access prof i s = .pure →
      InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) i s := fun ha => by
    unfold InstrOk; rw [ha]; trivial
  have hAccessExec : access prof i s =
      match (generalizing := false) i with
      | .ldr wid _ _ rn mode _ => .rd (evalAddrMode s rn mode).1 wid.bytes
      | .str wid _ rn mode _ => .wr (evalAddrMode s rn mode).1 wid.bytes
      | .ldrLit wid _ _ imm _ => .rd (alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm) wid.bytes
      | .ldrd _ _ rn mode => .rd (evalDualMode s rn mode).1 8
      | .strd _ _ rn mode => .wr (evalDualMode s rn mode).1 8
      | .push rl _ =>
        let n := 4 * popcount16 rl
        .wr (s.reg Reg4.sp - BitVec.ofNat 32 n) n
      | .pop rl _ => .rd (s.reg Reg4.sp) (4 * popcount16 rl)
      | .ldm rn rl _ _ => .rd (s.reg rn) (4 * popcount16 rl)
      | .stm rn rl _ _ => .wr (s.reg rn) (4 * popcount16 rl)
      | .fpUnsupported _ | .sysUnsupported _ _ => .none
      | _ => .pure := by
    unfold access
    have hp1 : (!prof.allowsFeature i.feature) = false := by simp [hprof]
    simp only [hp1, Bool.false_eq_true, ↓reduceIte]
    by_cases hin : s.inITBlock = true
    · simp only [hin, hcond hin, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; cases i <;> rfl
    · simp only [hin, Bool.false_eq_true, Bool.false_and, ↓reduceIte]; cases i <;> rfl
  have hExec := exec_not_skipped hprof hill hcond (spGuard_sound h hH hsg)
  -- Helper for simple writeFresh-and-finish instructions (with optional flag-clobber)
  have hFreshFinish : ∀ {rd : Reg4} {v : Word32} {b : Nat} {sMid : State} {S' : Ty},
      rd ≠ Reg4.pc → v.toNat < b →
      access prof i s = .pure →
      exec prof i s = some ((sMid.setPc (s.pc + BitVec.ofNat 32 i.width)).advanceIT) →
      (∀ (ι' : Val), Holds f E (Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) b) (s.setReg rd v) ι' →
        Holds f E S' sMid ι') →
      (∀ p ∈ S'.regs, p.1 ≠ Reg4.pc) →
      sMid.itState = s.itState →
      S'.it = S.it →
      f.edgeOk k (k + 1) { S' with it := if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8 } = true →
      Reach prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) D (PointPost f E D (k, ι)) s := by
    intro rd v b sMid S' hrd hv hacc hex htrans hnoPc' hitM hitS' hedge
    obtain ⟨h1, hlow1⟩ := h.writeFresh_sound sf hrd (Nat.le_refl _) hv
    have hlowF : ∀ x < f.fresh, (fun y => if y == max f.fresh (S.maxVar + 1) then Int.ofNat v.toNat else ι y) x = ι x :=
      fun x hx => hlow1 x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..))
    have hitWf' : !sMid.inITBlock → sMid.itState = 0#8 := by
      unfold State.inITBlock; rw [hitM]; exact hitWf
    have hitEq' : (if sMid.inITBlock then State.itAdvance sMid.itState else 0#8) =
        (if (S'.it.toNat &&& 0xF) != 0 then State.itAdvance S'.it else 0#8) := by
      unfold State.inITBlock; rw [hitM, hitS']; simpa [State.inITBlock] using hitEq
    exact finish_step_reach sf he hpre hk hd hi (hPureOk hacc) hpc hw hex hnoPc' hitWf'
      (htrans _ h1) hitEq' hlowF (by rw [hitS']; exact hedge)
  -- Case split on instruction `i`
  cases i with
  | nop wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    obtain ⟨q, hok, hex, hpost⟩ := Lower.Flow.checkNop_sound prof _ hpc h.it hitWf hstep
    obtain ⟨hnext, hedge⟩ := Bool.and_eq_true_iff.mp hpost
    have hpc' : q.pc = f.pcOf (k + 1) := beq_iff_eq.mp hnext
    rw [hpc'] at hex
    exact step_to_edge sf he hpre hk hd (.exec hd.2 hi hok hex) rfl
      (h.setPc_it hnoPc (f.pcOf (k + 1)) q.it) (fun _ _ => rfl) hedge
  | it firstCond mask =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    split at hstep
    · cases hstep
    rename_i hcondNot
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or] at hcondNot
    obtain ⟨⟨_, hfc⟩, hmk⟩ := hcondNot
    have hfcB : (firstCond == 0xF#4) = false := beq_false_of_ne hfc
    have hmkB : (mask == 0#4) = false := beq_false_of_ne hmk
    have hpcNext : s.pc + BitVec.ofNat 32 (Instr.it firstCond mask).width = f.pcOf (k + 1) := by
      rw [hpc]; exact pcOf_step hw
    have hex' : exec prof (.it firstCond mask) s = some { s with pc := f.pcOf (k + 1), itState := firstCond ++ mask } := by
      rw [hExec] <;> simp [hfcB, hmkB, hpcNext]
    have hst : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s
        { s with pc := f.pcOf (k + 1), itState := firstCond ++ mask } :=
      .exec hd.2 hi (hPureOk (by simpa using hAccessExec)) hex'
    exact step_to_edge sf he hpre hk hd hst rfl (h.setPc_it hnoPc _ _) (fun _ _ => rfl) hstep
  | movImm rd imm sfF sup c? w =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    have hex' : exec prof (.movImm rd imm sfF sup c? w) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd imm).setNZC imm.msb (imm == 0#32) (c?.getD s.flagC)
          else s.setReg rd imm).setPc (s.pc + BitVec.ofNat 32 (Instr.movImm rd imm sfF sup c? w).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB]
    have h1 := h.setReg_expr hrd (hasInt32_lit ι imm)
    have h2 := holds_setFlagsOpt_nzc h1 sfF sup s.inITBlock imm.msb (imm == 0#32) (c?.getD s.flagC)
    dsimp only at h2
    rw [hinIT] at h2
    have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { S.setReg rd (.lit (Int.ofNat imm.toNat)) with flags := none }
        else S.setReg rd (.lit (Int.ofNat imm.toNat))).regs, p.1 ≠ Reg4.pc := by
      split <;> exact Ty.setReg_noPc hnoPc hrd
    have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { S.setReg rd (.lit (Int.ofNat imm.toNat)) with flags := none }
        else S.setReg rd (.lit (Int.ofNat imm.toNat))).it = S.it := by
      split <;> rfl
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd imm).setNZC imm.msb (imm == 0#32) (c?.getD s.flagC)
        else s.setReg rd imm).itState = s.itState := by
      split <;> simp [State.setNZC, State.setReg, hrd]
    exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' hnoPc'
      (by have : ∀ t : State, t.itState = s.itState → (!t.inITBlock → t.itState = 0#8) := fun t ht => by
            unfold State.inITBlock at hitWf ⊢; rw [ht]; exact hitWf
          exact this _ hitM)
      (by simpa [hinIT] using h2)
      (by have : ∀ t : State, t.itState = s.itState → (if t.inITBlock then State.itAdvance t.itState else 0#8) =
            (if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8) := fun t ht => by
            unfold State.inITBlock; rw [ht]; simpa [State.inITBlock] using hitEq
          rw [hitS']; exact this _ hitM)
      (fun _ _ => rfl) (by rw [hitS']; exact hstep)
  | movt rd imm16 =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hbad : rd = Reg4.pc ∨ rd = Reg4.sp
    · rcases hbad with rfl | rfl <;> simp at hstep
    have hbad := not_or.1 hbad
    have hbadB : (rd == Reg4.pc || rd == Reg4.sp) = false := by
      simp [beq_false_of_ne hbad.1, beq_false_of_ne hbad.2]
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hstep
    have hex' : exec prof (.movt rd imm16) s =
        some (((s.setReg rd (imm16 ++ (s.reg rd).extractLsb' 0 16)).setPc
          (s.pc + BitVec.ofNat 32 (Instr.movt rd imm16).width)).advanceIT) := by
      rw [hExec] <;> simp [hbadB]
    have hfresh := hFreshFinish hbad.1 (imm16 ++ (s.reg rd).extractLsb' 0 16).isLt
      (by simpa using hAccessExec) hex' (fun _ h1 => h1)
      (Ty.writeFresh_noPc hnoPc hbad.1) (by simp [State.setReg, hbad.1]) rfl
    cases hreg : S.reg rd with
    | none => simp only [hreg] at hstep; exact hfresh hstep
    | some e =>
      cases e with
      | mk c ts =>
        cases ts with
        | nil =>
          simp only [hreg] at hstep
          by_cases hrange : 0 ≤ c ∧ c < 2 ^ 32
          · simp only [hrange, ↓reduceIte] at hstep
            have heval := h.regs (rd, ⟨c, []⟩) (lookup_mem hreg)
            simp only [HasInt32, IExpr.eval, List.map_nil, List.sum_nil, Int.add_zero] at heval
            have hlt := (s.reg rd).isLt
            have hrdEq : s.reg rd = BitVec.ofNat 32 c.toNat := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.toNat < 2 ^ 32 by omega)]
              omega
            let res : Word32 := imm16 ++ (BitVec.ofNat 32 c.toNat).extractLsb' 0 16
            have hresEq : imm16 ++ (s.reg rd).extractLsb' 0 16 = res := by rw [hrdEq]
            rw [hresEq] at hex'
            have h1 := h.setReg_expr hbad.1 (hasInt32_lit ι res)
            have hitM : (s.setReg rd res).itState = s.itState := by simp [State.setReg, hbad.1]
            exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex'
              (Ty.setReg_noPc hnoPc hbad.1)
              (by unfold State.inITBlock at hitWf ⊢; rw [hitM]; exact hitWf)
              h1
              (by unfold State.inITBlock; rw [hitM]; simpa [State.inITBlock, Ty.setReg] using hitEq)
              (fun _ _ => rfl) hstep
          · simp only [hrange, ↓reduceIte] at hstep; exact hfresh hstep
        | cons _ _ => simp only [hreg] at hstep; exact hfresh hstep
  | movReg rd rm sfF w =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    have hex' : exec prof (.movReg rd rm sfF w) s =
        some ((((if sfF then (s.setReg rd (s.reg rm)).setNZC (s.reg rm).msb (s.reg rm == 0#32) s.flagC
          else s.setReg rd (s.reg rm)).setPc (s.pc + BitVec.ofNat 32 (Instr.movReg rd rm sfF w).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB]
    have hitM : (if sfF then (s.setReg rd (s.reg rm)).setNZC (s.reg rm).msb (s.reg rm == 0#32) s.flagC
        else s.setReg rd (s.reg rm)).itState = s.itState := by
      split <;> simp [State.setNZC, State.setReg, hrd]
    cases hsm : S.reg rm with
    | some e =>
      rw [hsm] at hstep
      have h1 := h.setReg_expr hrd (h.regs (rm, e) (lookup_mem hsm))
      have h2 := holds_setFlagsOpt_nzc h1 sfF false s.inITBlock (s.reg rm).msb (s.reg rm == 0#32) s.flagC
      simp only [Bool.false_and, Bool.not_false, Bool.and_true] at h2
      have hnoPc' : ∀ p ∈ (if sfF = true then
          { S.setReg rd e with flags := none } else S.setReg rd e).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.setReg_noPc hnoPc hrd
      have hitS' : (if sfF = true then
          { S.setReg rd e with flags := none } else S.setReg rd e).it = S.it := by
        split <;> rfl
      exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' hnoPc'
        (by simp only [State.inITBlock] at hitM ⊢; rw [hitM]; simpa [State.inITBlock] using hitWf)
        (by simpa using h2)
        (by simp only [State.inITBlock] at hitM ⊢; simp only [hitM, hitS']; simpa [State.inITBlock] using hitEq)
        (fun _ _ => rfl) (by rw [hitS']; exact hstep)
    | none =>
      rw [hsm] at hstep
      have hnoPc' : ∀ p ∈ (if sfF = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
      have hitS' : (if sfF = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
        split <;> rfl
      exact hFreshFinish hrd (s.reg rm).isLt (by simpa using hAccessExec) hex'
        (fun _ h1 => by
          have h2 := holds_setFlagsOpt_nzc h1 sfF false s.inITBlock (s.reg rm).msb (s.reg rm == 0#32) s.flagC
          simpa [Bool.false_and, Bool.not_false, Bool.and_true] using h2)
        hnoPc' hitM hitS' hstep
  | mvnImm rd imm sfF c? =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    have hex' : exec prof (.mvnImm rd imm sfF c?) s =
        some ((((if sfF then (s.setReg rd (~~~imm)).setNZC (~~~imm).msb (~~~imm == 0#32) (c?.getD s.flagC)
          else s.setReg rd (~~~imm)).setPc (s.pc + BitVec.ofNat 32 (Instr.mvnImm rd imm sfF c?).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB]
    have h1 := h.setReg_expr hrd (hasInt32_lit ι (~~~imm))
    have h2 : Holds f E (if sfF then { S.setReg rd (.lit (Int.ofNat (~~~imm).toNat)) with flags := none }
        else S.setReg rd (.lit (Int.ofNat (~~~imm).toNat)))
        (if sfF then (s.setReg rd (~~~imm)).setNZC (~~~imm).msb (~~~imm == 0#32) (c?.getD s.flagC)
        else s.setReg rd (~~~imm)) ι := by
      cases sfF <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact h1
      · exact h1.setNZC_none ..
    have hitM : (if sfF then (s.setReg rd (~~~imm)).setNZC (~~~imm).msb (~~~imm == 0#32) (c?.getD s.flagC)
        else s.setReg rd (~~~imm)).itState = s.itState := by
      split <;> simp [State.setNZC, State.setReg, hrd]
    have hnoPc' : ∀ p ∈ (if sfF then { S.setReg rd (.lit (Int.ofNat (~~~imm).toNat)) with flags := none }
        else S.setReg rd (.lit (Int.ofNat (~~~imm).toNat))).regs, p.1 ≠ Reg4.pc := by
      split <;> exact Ty.setReg_noPc hnoPc hrd
    have hitS' : (if sfF then { S.setReg rd (.lit (Int.ofNat (~~~imm).toNat)) with flags := none }
        else S.setReg rd (.lit (Int.ofNat (~~~imm).toNat))).it = S.it := by
      split <;> rfl
    exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' hnoPc'
      (by unfold State.inITBlock; rw [hitM]; exact hitWf) h2
      (by unfold State.inITBlock; rw [hitM, hitS']; simpa [State.inITBlock] using hitEq)
      (fun _ _ => rfl) (by rw [hitS']; exact hstep)
  | mvnReg rd rm sh amt sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let sv := (shiftC (s.reg rm) sh amt s.flagC).1
    let cout := (shiftC (s.reg rm) sh amt s.flagC).2
    have hex' : exec prof (.mvnReg rd rm sh amt sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd (~~~sv)).setNZC (~~~sv).msb (~~~sv == 0#32) cout
          else s.setReg rd (~~~sv)).setPc (s.pc + BitVec.ofNat 32 (Instr.mvnReg rd rm sh amt sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, sv, cout]
    have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
      split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
    have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
      split <;> rfl
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd (~~~sv)).setNZC (~~~sv).msb (~~~sv == 0#32) cout
        else s.setReg rd (~~~sv)).itState = s.itState := by
      split <;> simp [State.setNZC, State.setReg, hrd]
    exact hFreshFinish hrd (~~~sv).isLt (by simpa using hAccessExec) hex'
      (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzc h1 sfF sup s.inITBlock (~~~sv).msb (~~~sv == 0#32) cout)
      hnoPc' hitM hitS' hstep
  | adr rd imm wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    have hex' : exec prof (.adr rd imm wd) s =
        some (((s.setReg rd (alignDown4 (f.pcOf k + 4#32) + BitVec.ofInt 32 imm)).setPc
          (s.pc + BitVec.ofNat 32 (Instr.adr rd imm wd).width)).advanceIT) := by
      rw [hExec] <;> simp [hrdB, hpc]
    have h1 := h.setReg_expr hrd (hasInt32_lit ι (alignDown4 (f.pcOf k + 4#32) + BitVec.ofInt 32 imm))
    exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex'
      (Ty.setReg_noPc hnoPc hrd)
      (by unfold State.inITBlock; simp [State.setReg, hrd]; simpa [State.inITBlock] using hitWf) h1
      (by unfold State.inITBlock; simp [State.setReg, Ty.setReg, hrd]; simpa [State.inITBlock] using hitEq)
      (fun _ _ => rfl) hstep
  | addImm rd rn imm sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let awc := addWithCarry (s.reg rn) imm false
    have hex' : exec prof (.addImm rd rn imm sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
          else s.setReg rd awc.1).setPc (s.pc + BitVec.ofNat 32 (Instr.addImm rd rn imm sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, awc]
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
        else s.setReg rd awc.1).itState = s.itState := by
      split <;> simp [State.setNZCV, State.setReg, hrd]
    cases hsn : S.reg rn with
    | some a =>
      rw [hsn] at hstep
      have ha := h.regs (rn, a) (lookup_mem hsn)
      have hb := hasInt32_lit ι imm
      have hres : HasInt32 ι awc.1 (a.add (.lit (Int.ofNat imm.toNat))) := by
        dsimp only [awc]; rw [addWithCarry_add_val]; exact hasInt32_add ha hb
      have h1 := h.setReg_expr hrd hres
      have h2 := holds_setFlagsOpt_add h1 ha hb sfF sup s.inITBlock
      have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { S.setReg rd (a.add (.lit (Int.ofNat imm.toNat))) with flags := some { sub := false, a := a, b := .lit (Int.ofNat imm.toNat) } }
          else S.setReg rd (a.add (.lit (Int.ofNat imm.toNat)))).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.setReg_noPc hnoPc hrd
      have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { S.setReg rd (a.add (.lit (Int.ofNat imm.toNat))) with flags := some { sub := false, a := a, b := .lit (Int.ofNat imm.toNat) } }
          else S.setReg rd (a.add (.lit (Int.ofNat imm.toNat)))).it = S.it := by
        split <;> rfl
      exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' hnoPc'
        (by simp only [State.inITBlock] at hitM ⊢; rw [hitM]; simpa [State.inITBlock] using hitWf)
        (by rw [hinIT] at h2 ⊢; exact h2)
        (by simp only [State.inITBlock] at hitM ⊢; simp only [hitM, hitS']; simpa [State.inITBlock] using hitEq)
        (fun _ _ => rfl) (by rw [hitS']; exact hstep)
    | none =>
      rw [hsn] at hstep
      have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
      have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
        split <;> rfl
      exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
        (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzcv_none h1 sfF sup s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
        hnoPc' hitM hitS' hstep
  | subImm rd rn imm sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let awc := addWithCarry (s.reg rn) (~~~imm) true
    have hex' : exec prof (.subImm rd rn imm sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
          else s.setReg rd awc.1).setPc (s.pc + BitVec.ofNat 32 (Instr.subImm rd rn imm sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, awc]
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
        else s.setReg rd awc.1).itState = s.itState := by
      split <;> simp [State.setNZCV, State.setReg, hrd]
    cases hsn : S.reg rn with
    | some a =>
      rw [hsn] at hstep
      have ha := h.regs (rn, a) (lookup_mem hsn)
      have hb := hasInt32_lit ι imm
      have hres : HasInt32 ι awc.1 (a.sub (.lit (Int.ofNat imm.toNat))) := by
        dsimp only [awc]; rw [addWithCarry_sub_val]; exact hasInt32_sub ha hb
      have h1 := h.setReg_expr hrd hres
      have h2 := holds_setFlagsOpt_sub h1 ha hb sfF sup s.inITBlock
      have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { S.setReg rd (a.sub (.lit (Int.ofNat imm.toNat))) with flags := some { sub := true, a := a, b := .lit (Int.ofNat imm.toNat) } }
          else S.setReg rd (a.sub (.lit (Int.ofNat imm.toNat)))).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.setReg_noPc hnoPc hrd
      have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { S.setReg rd (a.sub (.lit (Int.ofNat imm.toNat))) with flags := some { sub := true, a := a, b := .lit (Int.ofNat imm.toNat) } }
          else S.setReg rd (a.sub (.lit (Int.ofNat imm.toNat)))).it = S.it := by
        split <;> rfl
      exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' hnoPc'
        (by simp only [State.inITBlock] at hitM ⊢; rw [hitM]; simpa [State.inITBlock] using hitWf)
        (by rw [hinIT] at h2 ⊢; exact h2)
        (by simp only [State.inITBlock] at hitM ⊢; simp only [hitM, hitS']; simpa [State.inITBlock] using hitEq)
        (fun _ _ => rfl) (by rw [hitS']; exact hstep)
    | none =>
      rw [hsn] at hstep
      have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
      have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
        split <;> rfl
      exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
        (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzcv_none h1 sfF sup s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
        hnoPc' hitM hitS' hstep
  | rsbImm rd rn imm sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let awc := addWithCarry (~~~(s.reg rn)) imm true
    have hex' : exec prof (.rsbImm rd rn imm sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
          else s.setReg rd awc.1).setPc (s.pc + BitVec.ofNat 32 (Instr.rsbImm rd rn imm sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, awc]
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
        else s.setReg rd awc.1).itState = s.itState := by
      split <;> simp [State.setNZCV, State.setReg, hrd]
    cases hsn : S.reg rn with
    | some a =>
      rw [hsn] at hstep
      have ha := h.regs (rn, a) (lookup_mem hsn)
      have hb := hasInt32_lit ι imm
      have hres : HasInt32 ι awc.1 ((IExpr.lit (Int.ofNat imm.toNat)).sub a) := by
        dsimp only [awc]; rw [addWithCarry_rsb_val]; exact hasInt32_sub hb ha
      have h1 := h.setReg_expr hrd hres
      have hcomm : addWithCarry (~~~(s.reg rn)) imm true = addWithCarry imm (~~~(s.reg rn)) true := by
        unfold addWithCarry
        simp only [Nat.add_comm (BitVec.toNat (~~~s.reg rn)) (BitVec.toNat imm),
          Int.add_comm (BitVec.toInt (~~~s.reg rn)) (BitVec.toInt imm)]
      have h2 := holds_setFlagsOpt_sub h1 hb ha sfF sup s.inITBlock
      rw [← hcomm] at h2
      have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { S.setReg rd ((IExpr.lit (Int.ofNat imm.toNat)).sub a) with flags := some { sub := true, a := .lit (Int.ofNat imm.toNat), b := a } }
          else S.setReg rd ((IExpr.lit (Int.ofNat imm.toNat)).sub a)).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.setReg_noPc hnoPc hrd
      have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { S.setReg rd ((IExpr.lit (Int.ofNat imm.toNat)).sub a) with flags := some { sub := true, a := .lit (Int.ofNat imm.toNat), b := a } }
          else S.setReg rd ((IExpr.lit (Int.ofNat imm.toNat)).sub a)).it = S.it := by
        split <;> rfl
      exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' hnoPc'
        (by simp only [State.inITBlock] at hitM ⊢; rw [hitM]; simpa [State.inITBlock] using hitWf)
        (by rw [hinIT] at h2 ⊢; exact h2)
        (by simp only [State.inITBlock] at hitM ⊢; simp only [hitM, hitS']; simpa [State.inITBlock] using hitEq)
        (fun _ _ => rfl) (by rw [hitS']; exact hstep)
    | none =>
      rw [hsn] at hstep
      have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
      have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
        split <;> rfl
      exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
        (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzcv_none h1 sfF sup s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
        hnoPc' hitM hitS' hstep
  | addReg rd rn rm sh amt sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let sv := (shiftC (s.reg rm) sh amt s.flagC).1
    let awc := addWithCarry (s.reg rn) sv false
    have hex' : exec prof (.addReg rd rn rm sh amt sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
          else s.setReg rd awc.1).setPc (s.pc + BitVec.ofNat 32 (Instr.addReg rd rn rm sh amt sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, sv, awc]
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
        else s.setReg rd awc.1).itState = s.itState := by
      split <;> simp [State.setNZCV, State.setReg, hrd]
    cases hsn : S.reg rn with
    | some a =>
      cases hsb : (S.reg rm).bind (fun e => Fn.evalShiftExpr e sh amt) with
      | some b =>
        rw [hsn, hsb] at hstep
        have ha := h.regs (rn, a) (lookup_mem hsn)
        have hb : HasInt32 ι sv b := by
          cases hsm : S.reg rm with
          | none => rw [hsm] at hsb; cases hsb
          | some em =>
            rw [hsm] at hsb; exact evalShiftExpr_sound (h.regs (rm, em) (lookup_mem hsm)) hsb
        have hres : HasInt32 ι awc.1 (a.add b) := by
          dsimp only [awc]; rw [addWithCarry_add_val]; exact hasInt32_add ha hb
        have h1 := h.setReg_expr hrd hres
        have h2 := holds_setFlagsOpt_add h1 ha hb sfF sup s.inITBlock
        have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
            { S.setReg rd (a.add b) with flags := some { sub := false, a := a, b := b } }
            else S.setReg rd (a.add b)).regs, p.1 ≠ Reg4.pc := by
          split <;> exact Ty.setReg_noPc hnoPc hrd
        have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
            { S.setReg rd (a.add b) with flags := some { sub := false, a := a, b := b } }
            else S.setReg rd (a.add b)).it = S.it := by
          split <;> rfl
        exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' hnoPc'
          (by simp only [State.inITBlock] at hitM ⊢; rw [hitM]; simpa [State.inITBlock] using hitWf)
          (by rw [hinIT] at h2 ⊢; exact h2)
          (by simp only [State.inITBlock] at hitM ⊢; simp only [hitM, hitS']; simpa [State.inITBlock] using hitEq)
          (fun _ _ => rfl) (by rw [hitS']; exact hstep)
      | none =>
        rw [hsn, hsb] at hstep
        have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
            { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
            else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
          split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
        have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
            { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
            else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
          split <;> rfl
        exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
          (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzcv_none h1 sfF sup s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
          hnoPc' hitM hitS' hstep
    | none =>
      rw [hsn] at hstep
      have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
      have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
        split <;> rfl
      exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
        (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzcv_none h1 sfF sup s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
        hnoPc' hitM hitS' hstep
  | subReg rd rn rm sh amt sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let sv := (shiftC (s.reg rm) sh amt s.flagC).1
    let awc := addWithCarry (s.reg rn) (~~~sv) true
    have hex' : exec prof (.subReg rd rn rm sh amt sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
          else s.setReg rd awc.1).setPc (s.pc + BitVec.ofNat 32 (Instr.subReg rd rn rm sh amt sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, sv, awc]
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
        else s.setReg rd awc.1).itState = s.itState := by
      split <;> simp [State.setNZCV, State.setReg, hrd]
    cases hsn : S.reg rn with
    | some a =>
      cases hsb : (S.reg rm).bind (fun e => Fn.evalShiftExpr e sh amt) with
      | some b =>
        rw [hsn, hsb] at hstep
        have ha := h.regs (rn, a) (lookup_mem hsn)
        have hb : HasInt32 ι sv b := by
          cases hsm : S.reg rm with
          | none => rw [hsm] at hsb; cases hsb
          | some em =>
            rw [hsm] at hsb; exact evalShiftExpr_sound (h.regs (rm, em) (lookup_mem hsm)) hsb
        have hres : HasInt32 ι awc.1 (a.sub b) := by
          dsimp only [awc]; rw [addWithCarry_sub_val]; exact hasInt32_sub ha hb
        have h1 := h.setReg_expr hrd hres
        have h2 := holds_setFlagsOpt_sub h1 ha hb sfF sup s.inITBlock
        have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
            { S.setReg rd (a.sub b) with flags := some { sub := true, a := a, b := b } }
            else S.setReg rd (a.sub b)).regs, p.1 ≠ Reg4.pc := by
          split <;> exact Ty.setReg_noPc hnoPc hrd
        have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
            { S.setReg rd (a.sub b) with flags := some { sub := true, a := a, b := b } }
            else S.setReg rd (a.sub b)).it = S.it := by
          split <;> rfl
        exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' hnoPc'
          (by simp only [State.inITBlock] at hitM ⊢; rw [hitM]; simpa [State.inITBlock] using hitWf)
          (by rw [hinIT] at h2 ⊢; exact h2)
          (by simp only [State.inITBlock] at hitM ⊢; simp only [hitM, hitS']; simpa [State.inITBlock] using hitEq)
          (fun _ _ => rfl) (by rw [hitS']; exact hstep)
      | none =>
        rw [hsn, hsb] at hstep
        have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
            { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
            else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
          split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
        have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
            { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
            else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
          split <;> rfl
        exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
          (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzcv_none h1 sfF sup s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
          hnoPc' hitM hitS' hstep
    | none =>
      rw [hsn] at hstep
      have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
      have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
        split <;> rfl
      exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
        (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzcv_none h1 sfF sup s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
        hnoPc' hitM hitS' hstep
  | rsbReg rd rn rm sh amt sfF =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let sv := (shiftC (s.reg rm) sh amt s.flagC).1
    let awc := addWithCarry (~~~(s.reg rn)) sv true
    have hex' : exec prof (.rsbReg rd rn rm sh amt sfF) s =
        some ((((if sfF then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
          else s.setReg rd awc.1).setPc (s.pc + BitVec.ofNat 32 (Instr.rsbReg rd rn rm sh amt sfF).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, sv, awc]
    have hitM : (if sfF then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
        else s.setReg rd awc.1).itState = s.itState := by
      split <;> simp [State.setNZCV, State.setReg, hrd]
    cases hsn : S.reg rn with
    | some a =>
      cases hsb : (S.reg rm).bind (fun e => Fn.evalShiftExpr e sh amt) with
      | some b =>
        rw [hsn, hsb] at hstep
        have ha := h.regs (rn, a) (lookup_mem hsn)
        have hb : HasInt32 ι sv b := by
          cases hsm : S.reg rm with
          | none => rw [hsm] at hsb; cases hsb
          | some em =>
            rw [hsm] at hsb; exact evalShiftExpr_sound (h.regs (rm, em) (lookup_mem hsm)) hsb
        have hres : HasInt32 ι awc.1 (b.sub a) := by
          dsimp only [awc]; rw [addWithCarry_rsb_val]; exact hasInt32_sub hb ha
        have h1 := h.setReg_expr hrd hres
        have hcomm : addWithCarry (~~~(s.reg rn)) sv true = addWithCarry sv (~~~(s.reg rn)) true :=
          addWithCarry_comm _ _ _
        have h2 := holds_setFlagsOpt_sub h1 hb ha sfF false s.inITBlock
        simp only [Bool.false_and, Bool.not_false, Bool.and_true, ← hcomm] at h2
        have hnoPc' : ∀ p ∈ (if sfF then
            { S.setReg rd (b.sub a) with flags := some { sub := true, a := b, b := a } }
            else S.setReg rd (b.sub a)).regs, p.1 ≠ Reg4.pc := by
          split <;> exact Ty.setReg_noPc hnoPc hrd
        have hitS' : (if sfF then
            { S.setReg rd (b.sub a) with flags := some { sub := true, a := b, b := a } }
            else S.setReg rd (b.sub a)).it = S.it := by
          split <;> rfl
        exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' hnoPc'
          (by unfold State.inITBlock; rw [hitM]; exact hitWf) h2
          (by unfold State.inITBlock; rw [hitM, hitS']; simpa [State.inITBlock] using hitEq)
          (fun _ _ => rfl) (by rw [hitS']; exact hstep)
      | none =>
        rw [hsn, hsb] at hstep
        have hnoPc' : ∀ p ∈ (if sfF then
            { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
            else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
          split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
        have hitS' : (if sfF then
            { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
            else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
          split <;> rfl
        exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
          (fun _ h1 => by simpa using holds_setFlagsOpt_nzcv_none h1 sfF false s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
          hnoPc' hitM hitS' hstep
    | none =>
      rw [hsn] at hstep
      have hnoPc' : ∀ p ∈ (if sfF then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
      have hitS' : (if sfF then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
        split <;> rfl
      exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
        (fun _ h1 => by simpa using holds_setFlagsOpt_nzcv_none h1 sfF false s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
        hnoPc' hitM hitS' hstep
  | adcReg rd rn rm sh amt sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let awc := addWithCarry (s.reg rn) (shiftC (s.reg rm) sh amt s.flagC).1 s.flagC
    have hex' : exec prof (.adcReg rd rn rm sh amt sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
          else s.setReg rd awc.1).setPc (s.pc + BitVec.ofNat 32 (Instr.adcReg rd rn rm sh amt sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, awc]
    have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
      split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
    have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
      split <;> rfl
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
        else s.setReg rd awc.1).itState = s.itState := by
      split <;> simp [State.setNZCV, State.setReg, hrd]
    exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
      (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzcv_none h1 sfF sup s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
      hnoPc' hitM hitS' hstep
  | sbcReg rd rn rm sh amt sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let awc := addWithCarry (s.reg rn) (~~~(shiftC (s.reg rm) sh amt s.flagC).1) s.flagC
    have hex' : exec prof (.sbcReg rd rn rm sh amt sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
          else s.setReg rd awc.1).setPc (s.pc + BitVec.ofNat 32 (Instr.sbcReg rd rn rm sh amt sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, awc]
    have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
      split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
    have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
      split <;> rfl
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd awc.1).setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2
        else s.setReg rd awc.1).itState = s.itState := by
      split <;> simp [State.setNZCV, State.setReg, hrd]
    exact hFreshFinish hrd awc.1.isLt (by simpa using hAccessExec) hex'
      (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzcv_none h1 sfF sup s.inITBlock awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2)
      hnoPc' hitM hitS' hstep
  | cmpImm rn imm wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    let awc := addWithCarry (s.reg rn) (~~~imm) true
    have hex' : exec prof (.cmpImm rn imm wd) s =
        some (((s.setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2).setPc
          (s.pc + BitVec.ofNat 32 (Instr.cmpImm rn imm wd).width)).advanceIT) := by
      rw [hExec] <;> simp [awc]
    cases hsn : S.reg rn with
    | some a =>
      rw [hsn] at hstep
      have h1 := h.setFlags_sub (h.regs (rn, a) (lookup_mem hsn)) (hasInt32_lit ι imm)
      exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
        hitWf h1 hitEq (fun _ _ => rfl) hstep
    | none =>
      rw [hsn] at hstep
      exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
        hitWf (h.setFlags_none ..) hitEq (fun _ _ => rfl) hstep
  | cmnImm rn imm =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    let awc := addWithCarry (s.reg rn) imm false
    have hex' : exec prof (.cmnImm rn imm) s =
        some (((s.setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2).setPc
          (s.pc + BitVec.ofNat 32 (Instr.cmnImm rn imm).width)).advanceIT) := by
      rw [hExec]
    cases hsn : S.reg rn with
    | some a =>
      rw [hsn] at hstep; dsimp only [Option.map] at hstep
      have h1 := h.setFlags_add (h.regs (rn, a) (lookup_mem hsn)) (hasInt32_lit ι imm)
      exact finish_step_reach (S' := { S with flags := some { sub := false, a := a, b := .lit (Int.ofNat imm.toNat) } })
        sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
        hitWf h1 hitEq (fun _ _ => rfl) hstep
    | none =>
      rw [hsn] at hstep; dsimp only [Option.map] at hstep
      exact finish_step_reach (S' := { S with flags := none })
        sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
        hitWf (h.setFlags_none ..) hitEq (fun _ _ => rfl) hstep
  | cmpReg rn rm sh amt wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    let sv := (shiftC (s.reg rm) sh amt s.flagC).1
    let awc := addWithCarry (s.reg rn) (~~~sv) true
    have hex' : exec prof (.cmpReg rn rm sh amt wd) s =
        some (((s.setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2).setPc
          (s.pc + BitVec.ofNat 32 (Instr.cmpReg rn rm sh amt wd).width)).advanceIT) := by
      rw [hExec] <;> simp [sv, awc]
    cases hsn : S.reg rn with
    | some a =>
      cases hsb : (S.reg rm).bind (fun e => Fn.evalShiftExpr e sh amt) with
      | some b =>
        rw [hsn, hsb] at hstep
        have hb : HasInt32 ι sv b := by
          cases hsm : S.reg rm with
          | none => rw [hsm] at hsb; cases hsb
          | some em => rw [hsm] at hsb; exact evalShiftExpr_sound (h.regs (rm, em) (lookup_mem hsm)) hsb
        have h1 := h.setFlags_sub (h.regs (rn, a) (lookup_mem hsn)) hb
        exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
          hitWf h1 hitEq (fun _ _ => rfl) hstep
      | none =>
        rw [hsn, hsb] at hstep
        exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
          hitWf (h.setFlags_none ..) hitEq (fun _ _ => rfl) hstep
    | none =>
      rw [hsn] at hstep
      exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
        hitWf (h.setFlags_none ..) hitEq (fun _ _ => rfl) hstep
  | cmnReg rn rm sh amt wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    let sv := (shiftC (s.reg rm) sh amt s.flagC).1
    let awc := addWithCarry (s.reg rn) sv false
    have hex' : exec prof (.cmnReg rn rm sh amt wd) s =
        some (((s.setNZCV awc.1.msb (awc.1 == 0#32) awc.2.1 awc.2.2).setPc
          (s.pc + BitVec.ofNat 32 (Instr.cmnReg rn rm sh amt wd).width)).advanceIT) := by
      rw [hExec] <;> simp [sv, awc]
    cases hsn : S.reg rn with
    | some a =>
      cases hsb : (S.reg rm).bind (fun e => Fn.evalShiftExpr e sh amt) with
      | some b =>
        rw [hsn, hsb] at hstep
        have hb : HasInt32 ι sv b := by
          cases hsm : S.reg rm with
          | none => rw [hsm] at hsb; cases hsb
          | some em => rw [hsm] at hsb; exact evalShiftExpr_sound (h.regs (rm, em) (lookup_mem hsm)) hsb
        have h1 := h.setFlags_add (h.regs (rn, a) (lookup_mem hsn)) hb
        exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
          hitWf h1 hitEq (fun _ _ => rfl) hstep
      | none =>
        rw [hsn, hsb] at hstep
        exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
          hitWf (h.setFlags_none ..) hitEq (fun _ _ => rfl) hstep
    | none =>
      rw [hsn] at hstep
      exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
        hitWf (h.setFlags_none ..) hitEq (fun _ _ => rfl) hstep
  | tstImm rn imm c? =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    let res := s.reg rn &&& imm
    have hex' : exec prof (.tstImm rn imm c?) s =
        some (((s.setNZC res.msb (res == 0#32) (c?.getD s.flagC)).setPc
          (s.pc + BitVec.ofNat 32 (Instr.tstImm rn imm c?).width)).advanceIT) := by
      rw [hExec]
    exact finish_step_reach (S' := { S with flags := none })
      sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
      hitWf (h.setNZC_none ..) hitEq (fun _ _ => rfl) hstep
  | tstReg rn rm sh amt wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    let sc := shiftC (s.reg rm) sh amt s.flagC
    let res := s.reg rn &&& sc.1
    have hex' : exec prof (.tstReg rn rm sh amt wd) s =
        some (((s.setNZC res.msb (res == 0#32) sc.2).setPc
          (s.pc + BitVec.ofNat 32 (Instr.tstReg rn rm sh amt wd).width)).advanceIT) := by
      rw [hExec] <;> simp [sc, res]
    exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' (by exact hnoPc)
      hitWf (h.setNZC_none ..) hitEq (fun _ _ => rfl) hstep
  | logImm op rd rn imm sfF c? =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let res := evalLog op (s.reg rn) imm
    have hex' : exec prof (.logImm op rd rn imm sfF c?) s =
        some ((((if sfF then (s.setReg rd res).setNZC res.msb (res == 0#32) (c?.getD s.flagC)
          else s.setReg rd res).setPc (s.pc + BitVec.ofNat 32 (Instr.logImm op rd rn imm sfF c?).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, res]
    have hnoPc' : ∀ p ∈ (if sfF then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
      split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
    have hitS' : (if sfF then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
      split <;> rfl
    have hitM : (if sfF then (s.setReg rd res).setNZC res.msb (res == 0#32) (c?.getD s.flagC)
        else s.setReg rd res).itState = s.itState := by
      split <;> simp [State.setNZC, State.setReg, hrd]
    exact hFreshFinish hrd res.isLt (by simpa using hAccessExec) hex'
      (fun _ h1 => by simpa using holds_setFlagsOpt_nzc h1 sfF false s.inITBlock res.msb (res == 0#32) (c?.getD s.flagC))
      hnoPc' hitM hitS' hstep
  | logReg op rd rn rm sh amt sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let sc := shiftC (s.reg rm) sh amt s.flagC
    let res := evalLog op (s.reg rn) sc.1
    have hex' : exec prof (.logReg op rd rn rm sh amt sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd res).setNZC res.msb (res == 0#32) sc.2
          else s.setReg rd res).setPc (s.pc + BitVec.ofNat 32 (Instr.logReg op rd rn rm sh amt sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, sc, res]
    have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
      split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
    have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
      split <;> rfl
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd res).setNZC res.msb (res == 0#32) sc.2
        else s.setReg rd res).itState = s.itState := by
      split <;> simp [State.setNZC, State.setReg, hrd]
    exact hFreshFinish hrd res.isLt (by simpa using hAccessExec) hex'
      (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzc h1 sfF sup s.inITBlock res.msb (res == 0#32) sc.2)
      hnoPc' hitM hitS' hstep
  | shiftImm sh rd rm amt sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let sc := shiftC (s.reg rm) sh amt s.flagC
    have hex' : exec prof (.shiftImm sh rd rm amt sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd sc.1).setNZC sc.1.msb (sc.1 == 0#32) sc.2
          else s.setReg rd sc.1).setPc (s.pc + BitVec.ofNat 32 (Instr.shiftImm sh rd rm amt sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, sc]
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd sc.1).setNZC sc.1.msb (sc.1 == 0#32) sc.2
        else s.setReg rd sc.1).itState = s.itState := by
      split <;> simp [State.setNZC, State.setReg, hrd]
    cases hse : (S.reg rm).bind (fun e => Fn.evalShiftExpr e sh amt) with
    | some e =>
      rw [hse] at hstep
      have hres : HasInt32 ι sc.1 e := by
        cases hsm : S.reg rm with
        | none => rw [hsm] at hse; cases hse
        | some em => rw [hsm] at hse; exact evalShiftExpr_sound (h.regs (rm, em) (lookup_mem hsm)) hse
      have h1 := h.setReg_expr hrd hres
      have h2 := holds_setFlagsOpt_nzc h1 sfF sup s.inITBlock sc.1.msb (sc.1 == 0#32) sc.2
      have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { S.setReg rd e with flags := none } else S.setReg rd e).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.setReg_noPc hnoPc hrd
      have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { S.setReg rd e with flags := none } else S.setReg rd e).it = S.it := by
        split <;> rfl
      exact finish_step_reach sf he hpre hk hd hi (hPureOk (by simpa using hAccessExec)) hpc hw hex' hnoPc'
        (by simp only [State.inITBlock] at hitM ⊢; rw [hitM]; simpa [State.inITBlock] using hitWf)
        (by rw [hinIT] at h2 ⊢; exact h2)
        (by simp only [State.inITBlock] at hitM ⊢; simp only [hitM, hitS']; simpa [State.inITBlock] using hitEq)
        (fun _ _ => rfl) (by rw [hitS']; exact hstep)
    | none =>
      rw [hse] at hstep
      have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
        split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
      have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
          { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
          else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
        split <;> rfl
      exact hFreshFinish hrd sc.1.isLt (by simpa using hAccessExec) hex'
        (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzc h1 sfF sup s.inITBlock sc.1.msb (sc.1 == 0#32) sc.2)
        hnoPc' hitM hitS' hstep
  | shiftReg sh rd rn rm sfF sup w =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let sc := shiftC (s.reg rn) sh ((s.reg rm).toNat &&& 0xFF) s.flagC
    have hex' : exec prof (.shiftReg sh rd rn rm sfF sup w) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd sc.1).setNZC sc.1.msb (sc.1 == 0#32) sc.2
          else s.setReg rd sc.1).setPc (s.pc + BitVec.ofNat 32 (Instr.shiftReg sh rd rn rm sfF sup w).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, sc]
    have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
      split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
    have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
      split <;> rfl
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd sc.1).setNZC sc.1.msb (sc.1 == 0#32) sc.2
        else s.setReg rd sc.1).itState = s.itState := by
      split <;> simp [State.setNZC, State.setReg, hrd]
    exact hFreshFinish hrd sc.1.isLt (by simpa using hAccessExec) hex'
      (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzc h1 sfF sup s.inITBlock sc.1.msb (sc.1 == 0#32) sc.2)
      hnoPc' hitM hitS' hstep
  | extend signed half rd rm rot w =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let v := (shiftC (s.reg rm) .ror rot s.flagC).1
    let res : Word32 :=
      match signed, half with
      | false, false => (v.extractLsb' 0 8).setWidth 32
      | true,  false => (v.extractLsb' 0 8).signExtend 32
      | false, true  => (v.extractLsb' 0 16).setWidth 32
      | true,  true  => (v.extractLsb' 0 16).signExtend 32
    have hlt : res.toNat < (if signed then 2 ^ 32 else if half then 2 ^ 16 else 2 ^ 8) := by
      cases signed
      · cases half
        · simpa [res, BitVec.zeroExtend_eq_setWidth] using extend_unsigned_lt v false
        · simpa [res, BitVec.zeroExtend_eq_setWidth] using extend_unsigned_lt v true
      · exact res.isLt
    exact hFreshFinish hrd hlt (by simpa using hAccessExec)
      (by cases signed <;> cases half <;> (rw [hExec] <;> simp [hrdB, v, res]))
      (fun _ h1 => h1) (Ty.writeFresh_noPc hnoPc hrd) (by simp [State.setReg, hrd]) rfl hstep
  | bfx signed rd rn lsb wm1 =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hbad : rd = Reg4.pc ∨ lsb + wm1 + 1 > 32
    · rcases hbad with rfl | hgt
      · simp at hstep
      · simp [hgt] at hstep
    have hbad := not_or.1 hbad
    have hbadB : (rd == Reg4.pc || decide (lsb + wm1 + 1 > 32)) = false := by
      simp [beq_false_of_ne hbad.1, show ¬ (lsb + wm1 + 1 > 32) by omega]
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hstep
    let w := wm1 + 1
    let raw := (s.reg rn >>> lsb) &&& BitVec.ofNat 32 ((1 <<< w) - 1)
    let res := if signed && raw.getLsbD (w - 1) then raw ||| (~~~BitVec.ofNat 32 ((1 <<< w) - 1)) else raw
    exact hFreshFinish hbad.1 res.isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hbadB, w, raw, res]) (fun _ h1 => h1)
      (Ty.writeFresh_noPc hnoPc hbad.1) (by simp [State.setReg, hbad.1]) rfl hstep
  | bfc rd lsb msb =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hbad : rd = Reg4.pc ∨ msb < lsb ∨ msb ≥ 32
    · rcases hbad with rfl | h1 | h2
      · simp at hstep
      · simp [h1] at hstep
      · simp [h2] at hstep
    have ⟨hbad1, hbad23⟩ := not_or.1 hbad
    have ⟨hbad2, hbad3⟩ := not_or.1 hbad23
    have hbadB : (rd == Reg4.pc || decide (msb < lsb) || decide (msb ≥ 32)) = false := by
      simp [beq_false_of_ne hbad1, show ¬ (msb < lsb) by omega, show ¬ (msb ≥ 32) by omega]
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hstep
    let w := msb - lsb + 1
    let mask := (BitVec.ofNat 32 ((1 <<< w) - 1)) <<< lsb
    let res := s.reg rd &&& ~~~mask
    exact hFreshFinish hbad1 res.isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hbadB, w, mask, res]) (fun _ h1 => h1)
      (Ty.writeFresh_noPc hnoPc hbad1) (by simp [State.setReg, hbad1]) rfl hstep
  | bfi rd rn lsb msb =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hbad : rd = Reg4.pc ∨ msb < lsb ∨ msb ≥ 32
    · rcases hbad with rfl | h1 | h2
      · simp at hstep
      · simp [h1] at hstep
      · simp [h2] at hstep
    have ⟨hbad1, hbad23⟩ := not_or.1 hbad
    have ⟨hbad2, hbad3⟩ := not_or.1 hbad23
    have hbadB : (rd == Reg4.pc || decide (msb < lsb) || decide (msb ≥ 32)) = false := by
      simp [beq_false_of_ne hbad1, show ¬ (msb < lsb) by omega, show ¬ (msb ≥ 32) by omega]
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hstep
    let w := msb - lsb + 1
    let lowMask := BitVec.ofNat 32 ((1 <<< w) - 1)
    let mask := lowMask <<< lsb
    let ins := (s.reg rn &&& lowMask) <<< lsb
    let res := (s.reg rd &&& ~~~mask) ||| ins
    exact hFreshFinish hbad1 res.isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hbadB, w, lowMask, mask, ins, res]) (fun _ h1 => h1)
      (Ty.writeFresh_noPc hnoPc hbad1) (by simp [State.setReg, hbad1]) rfl hstep
  | sat signed rd rn satBits sh amt =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let sv := (shiftC (s.reg rn) sh amt s.flagC).1
    let sp := if signed then signedSat sv.toInt satBits else unsignedSat sv.toInt satBits
    have hlt : sp.1.toNat < (if !signed && decide (satBits ≤ 31) then 2 ^ satBits else 2 ^ 32) := by
      cases signed
      · by_cases hle : satBits ≤ 31
        · simp only [Bool.not_false, Bool.true_and, hle, decide_true, ↓reduceIte]
          exact unsignedSat_lt sv.toInt satBits hle
        · simp only [Bool.not_false, Bool.true_and, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact sp.1.isLt
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact sp.1.isLt
    have hex' : exec prof (.sat signed rd rn satBits sh amt) s =
        some ((((s.setReg rd sp.1).setQ sp.2).setPc
          (s.pc + BitVec.ofNat 32 (Instr.sat signed rd rn satBits sh amt).width)).advanceIT) := by
      rw [hExec] <;> simp [hrdB, sv, sp]
    have hitM : ((s.setReg rd sp.1).setQ sp.2).itState = s.itState := by
      unfold State.setQ; split <;> simp [State.setReg, hrd]
    exact hFreshFinish hrd hlt (by simpa using hAccessExec) hex'
      (fun _ h1 => h1.setQ_same sp.2) (Ty.writeFresh_noPc hnoPc hrd) hitM rfl hstep
  | clz rd rm =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    exact hFreshFinish hrd (clz32_lt (s.reg rm)) (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hrdB]) (fun _ h1 => h1)
      (Ty.writeFresh_noPc hnoPc hrd) (by simp [State.setReg, hrd]) rfl hstep
  | rev kind rd rm wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    exact hFreshFinish hrd (rev32 kind (s.reg rm)).isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hrdB]) (fun _ h1 => h1)
      (Ty.writeFresh_noPc hnoPc hrd) (by simp [State.setReg, hrd]) rfl hstep
  | mul rd rn rm sfF sup wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let res := s.reg rn * s.reg rm
    have hex' : exec prof (.mul rd rn rm sfF sup wd) s =
        some ((((if sfF && !(sup && s.inITBlock) then (s.setReg rd res).setNZC res.msb (res == 0#32) s.flagC
          else s.setReg rd res).setPc (s.pc + BitVec.ofNat 32 (Instr.mul rd rn rm sfF sup wd).width))).advanceIT) := by
      rw [hExec] <;> simp [hrdB, res]
    have hnoPc' : ∀ p ∈ (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).regs, p.1 ≠ Reg4.pc := by
      split <;> exact Ty.writeFresh_noPc (b := 2 ^ 32) hnoPc hrd
    have hitS' : (if (sfF && !(sup && ((S.it.toNat &&& 0xF) != 0))) = true then
        { Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32) with flags := none }
        else Fn.writeFresh S rd (max f.fresh (S.maxVar + 1)) (2 ^ 32)).it = S.it := by
      split <;> rfl
    have hitM : (if sfF && !(sup && s.inITBlock) then (s.setReg rd res).setNZC res.msb (res == 0#32) s.flagC
        else s.setReg rd res).itState = s.itState := by
      split <;> simp [State.setNZC, State.setReg, hrd]
    exact hFreshFinish hrd res.isLt (by simpa using hAccessExec) hex'
      (fun _ h1 => by simpa [hinIT] using holds_setFlagsOpt_nzc h1 sfF sup s.inITBlock res.msb (res == 0#32) s.flagC)
      hnoPc' hitM hitS' hstep
  | mla rd rn rm ra =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    exact hFreshFinish hrd (s.reg rn * s.reg rm + s.reg ra).isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hrdB]) (fun _ h1 => h1)
      (Ty.writeFresh_noPc hnoPc hrd) (by simp [State.setReg, hrd]) rfl hstep
  | mls rd rn rm ra =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    exact hFreshFinish hrd (s.reg ra - s.reg rn * s.reg rm).isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hrdB]) (fun _ h1 => h1)
      (Ty.writeFresh_noPc hnoPc hrd) (by simp [State.setReg, hrd]) rfl hstep
  | umull rdLo rdHi rn rm | smull rdLo rdHi rn rm | umlal rdLo rdHi rn rm | smlal rdLo rdHi rn rm =>
    all_goals
      unfold Fn.stepBody at hstep; dsimp only at hstep
      by_cases hbad : rdLo = Reg4.pc ∨ rdHi = Reg4.pc ∨ rdLo = rdHi
      · rcases hbad with rfl | rfl | hEq
        · simp at hstep
        · simp at hstep
        · simp [hEq] at hstep
      have hbad : rdLo ≠ Reg4.pc ∧ rdHi ≠ Reg4.pc ∧ rdLo ≠ rdHi :=
        ⟨(not_or.1 hbad).1, not_or.1 (not_or.1 hbad).2⟩
      have hbadB : (rdLo == Reg4.pc || rdHi == Reg4.pc || rdLo == rdHi) = false := by
        simp [beq_false_of_ne hbad.1, beq_false_of_ne hbad.2.1, beq_false_of_ne hbad.2.2]
      simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hstep
      have hpair : ∀ {I : Instr} (vLo vHi : Word32), c.instr s.pc = some I →
          f.offOf (k + 1) = f.offOf k + I.width → access prof I s = .pure →
          exec prof I s = some ((((s.setReg rdLo vLo).setReg rdHi vHi).setPc
            (s.pc + BitVec.ofNat 32 I.width)).advanceIT) →
          Reach prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) D (PointPost f E D (k, ι)) s := by
        intro I vLo vHi hI hwI hacc hex'
        let x0 := max f.fresh (S.maxVar + 1)
        obtain ⟨h1, hlow1⟩ := h.writeFresh_sound sf hbad.1 (Nat.le_refl _) vLo.isLt
        have hx1 : max f.fresh ((Fn.writeFresh S rdLo x0 (2 ^ 32)).maxVar + 1) ≤ x0 + 1 := by
          have hmv := Ty.writeFresh_maxVar (S := S) (rd := rdLo) (x := x0) (b := 2 ^ 32)
          have hxf : f.fresh ≤ x0 := Nat.le_max_left ..
          have hxs : S.maxVar + 1 ≤ x0 := Nat.le_max_right ..
          exact Nat.max_le.2 ⟨by omega, by omega⟩
        obtain ⟨h2, hlow2⟩ := h1.writeFresh_sound sf hbad.2.1 hx1 vHi.isLt
        have hlowF : ∀ x < f.fresh, _ = ι x := fun x hx =>
          (hlow2 x (Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.le_max_left ..) (Nat.le_succ _)))).trans
            (hlow1 x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..)))
        exact finish_step_reach sf he hpre hk hd hI (by unfold InstrOk; rw [hacc]; trivial) hpc hwI hex'
          (Ty.writeFresh_noPc (Ty.writeFresh_noPc hnoPc hbad.1) hbad.2.1)
          (by unfold State.inITBlock at hitWf ⊢; simp [State.setReg, hbad.1, hbad.2.1]; simpa using hitWf)
          h2
          (by unfold State.inITBlock; simp [State.setReg, Fn.writeFresh, Ty.addFacts, Ty.setReg, hbad.1, hbad.2.1]; simpa [State.inITBlock] using hitEq)
          hlowF hstep
      exact hpair _ _ hi hw (by simpa using hAccessExec) (by rw [hExec] <;> simp [hbadB] <;> rfl)
  | div signed rd rn rm =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hsm : S.reg rm with
    | none => rw [hsm] at hstep; cases hstep
    | some d =>
      rw [hsm] at hstep; dsimp only at hstep
      cases hnz : ent (f.hypsOf S) (.not (eqMod32 d (.lit 0))) with
      | false => rw [hnz] at hstep; cases hstep
      | true =>
        rw [hnz] at hstep; simp only [↓reduceIte] at hstep
        have hm0 : s.reg rm ≠ 0#32 := by
          intro hz
          have hhas := h.regs (rm, d) (lookup_mem hsm)
          rw [hz, hasInt32_iff] at hhas
          have hent := ent_sound hnz ι hH
          simp only [Constr.holds, Constr.eval, eqMod32, IExpr.eval_sub, IExpr.eval_lit,
            Bool.not_eq_true', decide_eq_false_iff_not, Int.sub_zero] at hent
          exact hent (by simpa using hhas.symm)
        have hnzB : (rd == Reg4.pc || s.reg rm == 0#32) = false := by
          simp [hrdB, beq_false_of_ne hm0]
        let res := if signed then (s.reg rn).sdiv (s.reg rm) else (s.reg rn) / (s.reg rm)
        exact hFreshFinish hrd res.isLt (by simpa using hAccessExec)
          (by rw [hExec] <;> simp [hnzB, res]) (fun _ h1 => h1)
          (Ty.writeFresh_noPc hnoPc hrd) (by simp [State.setReg, hrd]) rfl hstep
  | smlaxy rd rn rm ra nTop mTop =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let exactV : Int := signExtendHalf (s.reg rn) nTop * signExtendHalf (s.reg rm) mTop + (s.reg ra).toInt
    let res : Word32 := BitVec.ofInt 32 exactV
    let ovf : Bool := decide (res.toInt ≠ exactV)
    have hitM : ((s.setReg rd res).setQ ovf).itState = s.itState := by
      unfold State.setQ; split <;> simp [State.setReg, hrd]
    exact hFreshFinish hrd res.isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hrdB, exactV, res, ovf])
      (fun _ h1 => h1.setQ_same ovf) (Ty.writeFresh_noPc hnoPc hrd) hitM rfl hstep
  | smulxy rd rn rm nTop mTop =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let res : Word32 := BitVec.ofInt 32 (signExtendHalf (s.reg rn) nTop * signExtendHalf (s.reg rm) mTop)
    exact hFreshFinish hrd res.isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hrdB, res]) (fun _ h1 => h1)
      (Ty.writeFresh_noPc hnoPc hrd) (by simp [State.setReg, hrd]) rfl hstep
  | smuad rd rn rm x =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let r2 := if x then (shiftC (s.reg rm) .ror 16 false).1 else s.reg rm
    let exactV : Int := signExtendHalf (s.reg rn) false * signExtendHalf r2 false +
      signExtendHalf (s.reg rn) true * signExtendHalf r2 true
    let res : Word32 := BitVec.ofInt 32 exactV
    let ovf : Bool := decide (res.toInt ≠ exactV)
    have hitM : ((s.setReg rd res).setQ ovf).itState = s.itState := by
      unfold State.setQ; split <;> simp [State.setReg, hrd]
    exact hFreshFinish hrd res.isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hrdB, r2, exactV, res, ovf])
      (fun _ h1 => h1.setQ_same ovf) (Ty.writeFresh_noPc hnoPc hrd) hitM rfl hstep
  | smlad rd rn rm ra x =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let r2 := if x then (shiftC (s.reg rm) .ror 16 false).1 else s.reg rm
    let exactV : Int := signExtendHalf (s.reg rn) false * signExtendHalf r2 false +
      signExtendHalf (s.reg rn) true * signExtendHalf r2 true + (s.reg ra).toInt
    let res : Word32 := BitVec.ofInt 32 exactV
    let ovf : Bool := decide (res.toInt ≠ exactV)
    have hitM : ((s.setReg rd res).setQ ovf).itState = s.itState := by
      unfold State.setQ; split <;> simp [State.setReg, hrd]
    exact hFreshFinish hrd res.isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hrdB, r2, exactV, res, ovf])
      (fun _ h1 => h1.setQ_same ovf) (Ty.writeFresh_noPc hnoPc hrd) hitM rfl hstep
  | qaddsub sub dbl rd rm rn =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let rnp := if dbl then signedSat (2 * (s.reg rn).toInt) 32 else (s.reg rn, false)
    let exactV : Int := if sub then (s.reg rm).toInt - rnp.1.toInt else (s.reg rm).toInt + rnp.1.toInt
    let sp := signedSat exactV 32
    have hitM : ((s.setReg rd sp.1).setQ (rnp.2 || sp.2)).itState = s.itState := by
      unfold State.setQ; split <;> simp [State.setReg, hrd]
    exact hFreshFinish hrd sp.1.isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hrdB, rnp, exactV, sp])
      (fun _ h1 => h1.setQ_same (rnp.2 || sp.2)) (Ty.writeFresh_noPc hnoPc hrd) hitM rfl hstep
  | padd16 signed sub rd rn rm =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrd : rd = Reg4.pc
    · simp [hrd] at hstep
    have hrdB : (rd == Reg4.pc) = false := beq_false_of_ne hrd
    simp only [hrdB, Bool.false_eq_true, ↓reduceIte] at hstep
    let lo1 := (s.reg rn).extractLsb' 0 16; let hi1 := (s.reg rn).extractLsb' 16 16
    let lo2 := (s.reg rm).extractLsb' 0 16; let hi2 := (s.reg rm).extractLsb' 16 16
    let res : Word32 := (if sub then hi1 - hi2 else hi1 + hi2) ++ (if sub then lo1 - lo2 else lo1 + lo2)
    exact hFreshFinish hrd res.isLt (by simpa using hAccessExec)
      (by rw [hExec] <;> simp [hrdB, lo1, hi1, lo2, hi2, res]) (fun _ h1 => h1)
      (Ty.writeFresh_noPc hnoPc hrd) (by simp [State.setReg, hrd]) rfl hstep
  | ldr wid signed rt rn mode wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrt : rt = Reg4.pc
    · simp [hrt] at hstep
    have hrtB : (rt == Reg4.pc) = false := beq_false_of_ne hrt
    simp only [hrtB, Bool.false_eq_true, ↓reduceIte] at hstep
    split at hstep
    · cases hstep
    rename_i eaE wbE hmode
    cases hmemOk : f.memAccessOk S eaE wid.bytes wid.bytes false with
    | false => simp [hmemOk] at hstep
    | true =>
      simp only [hmemOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      have ⟨hea, hwb⟩ := evalAddrMode_sound h hmode
      have hwPos : 1 ≤ wid.bytes := by cases wid <;> decide
      have ⟨halign, hcanRd⟩ := memAccessOk_sound sf he hpre h hea hwPos hwPos hmemOk
      have hok : InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) (.ldr wid signed rt rn mode wd) s := by
        unfold InstrOk; rw [hAccessExec]; exact hcanRd
      let ea := (evalAddrMode s rn mode).1
      let wb := (evalAddrMode s rn mode).2
      let v := loadMemVal s.mem ea wid signed
      let s1 := match (generalizing := false) wb with | some a => if rn == Reg4.pc then s else s.setReg rn a | none => s
      let S1 := match (generalizing := false) wbE with | some a => if rn == Reg4.pc then S else S.setReg rn a | none => S
      have hS1 : Holds f E S1 s1 ι ∧ (∀ p ∈ S1.regs, p.1 ≠ Reg4.pc) ∧ s1.itState = s.itState ∧ S1.it = S.it ∧
          S1.maxVar ≤ max S.maxVar (match (generalizing := false) wbE with | some e => e.maxVar | none => 0) := by
        rcases hwb with ⟨hwbC, hwbE⟩ | ⟨a, aE, hwbC, hwbE, hwb⟩
        · dsimp only [S1, s1, wb]; rw [hwbC, hwbE]; exact ⟨h, hnoPc, rfl, rfl, Nat.le_max_left ..⟩
        · dsimp only [S1, s1, wb]; rw [hwbC, hwbE]
          by_cases hrn : rn = Reg4.pc
          · simp only [hrn, beq_self_eq_true, ↓reduceIte]; exact ⟨h, hnoPc, trivial, trivial, Nat.le_max_left ..⟩
          · have hrnB : (rn == Reg4.pc) = false := beq_false_of_ne hrn
            simp only [hrnB, Bool.false_eq_true, ↓reduceIte]
            exact ⟨h.setReg_expr hrn hwb, Ty.setReg_noPc hnoPc hrn,
              by simp [State.setReg, hrn], rfl, Ty.setReg_maxVar⟩
      -- Note: `wbE` only uses variables from `S.regs`, so `S1.maxVar ≤ S.maxVar`!
      have hwbMax : (match (generalizing := false) wbE with | some e => e.maxVar | none => 0) ≤ S.maxVar := by
        cases hsn : S.reg rn with
        | none => rw [hsn] at hmode; cases hmode
        | some b =>
          have hbMax : b.maxVar ≤ S.maxVar := by
            unfold Ty.maxVar
            exact Nat.le_trans (foldr_max_ge (fun p : Reg4 × IExpr => p.2.maxVar) S.regs (rn, b) (lookup_mem hsn))
              (Nat.le_max_left ..)
          rw [hsn] at hmode
          cases mode with
          | off _ => cases hmode; exact Nat.zero_le _
          | pre imm | post imm =>
            cases hmode
            simp only [IExpr.maxVar, IExpr.add, IExpr.lit, List.append_nil]
            exact hbMax
          | reg rm sh =>
            cases hsm : S.reg rm with
            | none => dsimp only at hmode; rw [hsm] at hmode; cases hmode
            | some m => dsimp only at hmode; rw [hsm] at hmode; cases hmode; exact Nat.zero_le _
      have hS1Max : S1.maxVar ≤ S.maxVar := Nat.le_trans hS1.2.2.2.2 (Nat.max_le.2 ⟨Nat.le_refl _, hwbMax⟩)
      have hex' : exec prof (.ldr wid signed rt rn mode wd) s =
          some (((s1.setReg rt v).setPc (s.pc + BitVec.ofNat 32 (Instr.ldr wid signed rt rn mode wd).width)).advanceIT) := by
        rw [hExec] <;> simp [ea, wb, v, s1, halign, hrtB]
      -- Case split on word load hitting tracked stack slot vs fresh load
      by_cases hwidW : wid = .w
      · subst hwidW
        simp only [beq_self_eq_true, ↓reduceIte] at hstep
        cases hstOff : f.stackOffset? S eaE 4 4 with
        | some c =>
          rw [hstOff] at hstep; dsimp only at hstep
          cases hsl : S.getSlot4 c with
          | some ev =>
            rw [hsl] at hstep; dsimp only at hstep
            obtain ⟨heaEq, _, _, _⟩ := stackOffset_sound sf h hea hstOff
            have hvHas : HasInt32 ι v ev := by
              have hslot := h.slots4 (c, ev) (lookup_mem hsl)
              simpa [v, ea, loadMemVal, heaEq] using hslot.2.2.2
            have h2 := hS1.1.setReg_expr hrt hvHas
            exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex'
              (Ty.setReg_noPc hS1.2.1 hrt)
              (by have hm : (s1.setReg rt v).itState = s.itState := by simp [State.setReg, hrt, hS1.2.2.1]
                  unfold State.inITBlock; rw [hm]; exact hitWf)
              h2
              (by unfold State.inITBlock; simp [State.setReg, Ty.setReg, hrt, hS1.2.2.1, hS1.2.2.2.1]; simpa [State.inITBlock] using hitEq)
              (fun _ _ => rfl) (by rw [show (S1.setReg rt ev).it = S.it from hS1.2.2.2.1]; exact hstep)
          | none =>
            rw [hsl] at hstep; dsimp only at hstep
            obtain ⟨h2, hlow2⟩ := hS1.1.writeFresh_sound sf hrt
              (Nat.max_le.2 ⟨Nat.le_max_left .., Nat.le_trans (Nat.succ_le_succ hS1Max) (Nat.le_max_right ..)⟩) v.isLt
            exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex'
              (Ty.writeFresh_noPc hS1.2.1 hrt)
              (by have hm : (s1.setReg rt v).itState = s.itState := by simp [State.setReg, hrt, hS1.2.2.1]
                  unfold State.inITBlock; rw [hm]; exact hitWf)
              h2
              (by unfold State.inITBlock; simp [State.setReg, Fn.writeFresh, Ty.addFacts, Ty.setReg, hrt, hS1.2.2.1, hS1.2.2.2.1]; simpa [State.inITBlock] using hitEq)
              (fun x hx => hlow2 x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..)))
              (by simp only [Fn.writeFresh, Ty.addFacts, Ty.setReg, hS1.2.2.2.1] at hstep ⊢; exact hstep)
        | none =>
          rw [hstOff] at hstep
          obtain ⟨h2, hlow2⟩ := hS1.1.writeFresh_sound sf hrt
            (Nat.max_le.2 ⟨Nat.le_max_left .., Nat.le_trans (Nat.succ_le_succ hS1Max) (Nat.le_max_right ..)⟩) v.isLt
          exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex'
            (Ty.writeFresh_noPc hS1.2.1 hrt)
            (by have hm : (s1.setReg rt v).itState = s.itState := by simp [State.setReg, hrt, hS1.2.2.1]
                unfold State.inITBlock; rw [hm]; exact hitWf)
            h2
            (by unfold State.inITBlock; simp [State.setReg, Fn.writeFresh, Ty.addFacts, Ty.setReg, hrt, hS1.2.2.1, hS1.2.2.2.1]; simpa [State.inITBlock] using hitEq)
            (fun x hx => hlow2 x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..)))
            (by simp only [Fn.writeFresh, Ty.addFacts, Ty.setReg, hS1.2.2.2.1] at hstep ⊢; exact hstep)
      · have hwidB : (wid == .w) = false := beq_false_of_ne hwidW
        simp only [hwidB, Bool.false_eq_true, ↓reduceIte] at hstep
        have hvLt : v.toNat < (if signed then 2 ^ 32 else 2 ^ (8 * wid.bytes)) := by
          cases signed
          · exact loadMemVal_unsigned_lt s.mem ea wid
          · exact v.isLt
        obtain ⟨h2, hlow2⟩ := hS1.1.writeFresh_sound sf hrt
          (Nat.max_le.2 ⟨Nat.le_max_left .., Nat.le_trans (Nat.succ_le_succ hS1Max) (Nat.le_max_right ..)⟩) hvLt
        exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex'
          (Ty.writeFresh_noPc hS1.2.1 hrt)
          (by have hm : (s1.setReg rt v).itState = s.itState := by simp [State.setReg, hrt, hS1.2.2.1]
              unfold State.inITBlock; rw [hm]; exact hitWf)
          h2
          (by unfold State.inITBlock; simp [State.setReg, Fn.writeFresh, Ty.addFacts, Ty.setReg, hrt, hS1.2.2.1, hS1.2.2.2.1]; simpa [State.inITBlock] using hitEq)
          (fun x hx => hlow2 x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..)))
          (by simp only [Fn.writeFresh, Ty.addFacts, Ty.setReg, hS1.2.2.2.1] at hstep ⊢; exact hstep)
  | str wid rt rn mode wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrt : rt = Reg4.pc
    · simp [hrt] at hstep
    have hrtB : (rt == Reg4.pc) = false := beq_false_of_ne hrt
    simp only [hrtB, Bool.false_eq_true, ↓reduceIte] at hstep
    split at hstep
    · cases hstep
    rename_i eaE wbE hmode
    cases hmemOk : f.memAccessOk S eaE wid.bytes wid.bytes true with
    | false => simp [hmemOk] at hstep
    | true =>
      simp only [hmemOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      have ⟨hea, hwb⟩ := evalAddrMode_sound h hmode
      have hwPos : 1 ≤ wid.bytes := by cases wid <;> decide
      have ⟨halign, hcanWr⟩ := memAccessOk_sound sf he hpre h hea hwPos hwPos hmemOk
      have hok : InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) (.str wid rt rn mode wd) s := by
        unfold InstrOk; rw [hAccessExec]; exact hcanWr
      let ea := (evalAddrMode s rn mode).1
      let wb := (evalAddrMode s rn mode).2
      let s1 := s.setMem (writeLE s.mem ea (s.reg rt).toNat wid.bytes)
      let s2 := match (generalizing := false) wb with | some a => if rn == Reg4.pc then s1 else s1.setReg rn a | none => s1
      have hex' : exec prof (.str wid rt rn mode wd) s =
          some ((s2.setPc (s.pc + BitVec.ofNat 32 (Instr.str wid rt rn mode wd).width)).advanceIT) := by
        rw [hExec] <;> simp [ea, wb, s1, s2, halign, hrtB]
      let S1 :=
        if f.capCovers S eaE wid.bytes wid.bytes true then S
        else match f.stackOffset? S eaE wid.bytes wid.bytes with
          | some c =>
            if wid == .w && c % 4 == 0 then
              match S.reg rt with | some v => S.setSlot4 c v | none => S.killSlots c (c + 4)
            else S.killSlots c (c + Int.ofNat wid.bytes)
          | none => S.clearSlots
      have hS1 : Holds f E S1 s1 ι ∧ S1.regs = S.regs ∧ S1.it = S.it := by
        by_cases hcap : f.capCovers S eaE wid.bytes wid.bytes true = true
        · simp only [S1, hcap, ↓reduceIte]
          obtain ⟨_, ⟨b, hbm, hfp, _⟩, _⟩ := capCovers_sound sf he hpre h hea hwPos hwPos hcap
          exact ⟨h.writeMem_cap hpre hcanWr ⟨b, hbm, hfp⟩, by simp, by simp⟩
        · simp only [S1, hcap, Bool.false_eq_true, ↓reduceIte]
          cases hstOff : f.stackOffset? S eaE wid.bytes wid.bytes with
          | none =>
            exact ⟨h.writeMem_clearSlots hcanWr, rfl, rfl⟩
          | some c =>
            obtain ⟨heaEq, hc1, hc2, hcAl⟩ := stackOffset_sound sf h hea hstOff
            by_cases hwc : wid = .w ∧ c % 4 = 0
            · obtain ⟨rfl, hc4⟩ := hwc
              simp only [beq_self_eq_true, hc4, Bool.and_self, ↓reduceIte]
              cases hsrt : S.reg rt with
              | some ev =>
                have hv := h.regs (rt, ev) (lookup_mem hsrt)
                have hwr := h.writeMem_setSlot4 hpre hc1 (by simpa [MemWidth.bytes] using hc2) hc4 hv
                  (by rw [← heaEq]; exact hcanWr)
                exact ⟨by simpa [s1, ea, heaEq, MemWidth.bytes] using hwr, rfl, rfl⟩
              | none =>
                have hwr := h.writeMem_killSlots (val := (s.reg rt).toNat) hpre hc1 hc2 (by rw [← heaEq]; exact hcanWr)
                exact ⟨by simpa [s1, ea, heaEq, MemWidth.bytes] using hwr, rfl, rfl⟩
            · have hwcB : (wid == .w && c % 4 == 0) = false := by
                cases h1 : (wid == .w)
                · rfl
                · have r1 : wid = .w := eq_of_beq h1
                  have h2 : c % 4 ≠ 0 := fun hc => hwc ⟨r1, hc⟩
                  simp [beq_false_of_ne h2]
              simp only [hwcB, Bool.false_eq_true, ↓reduceIte]
              have hwr := h.writeMem_killSlots (val := (s.reg rt).toNat) hpre hc1 hc2 (by rw [← heaEq]; exact hcanWr)
              exact ⟨by simpa [s1, ea, heaEq] using hwr, rfl, rfl⟩
      let S2 := match (generalizing := false) wbE with | some a => if rn == Reg4.pc then S1 else S1.setReg rn a | none => S1
      have hS2 : Holds f E S2 s2 ι ∧ (∀ p ∈ S2.regs, p.1 ≠ Reg4.pc) ∧ s2.itState = s.itState ∧ S2.it = S.it := by
        rcases hwb with ⟨hwbC, hwbE⟩ | ⟨a, aE, hwbC, hwbE, hwb⟩
        · dsimp only [S2, s2, wb]; rw [hwbC, hwbE]; exact ⟨hS1.1, by rw [hS1.2.1]; exact hnoPc, rfl, hS1.2.2⟩
        · dsimp only [S2, s2, wb]; rw [hwbC, hwbE]
          by_cases hrn : rn = Reg4.pc
          · simp only [hrn, beq_self_eq_true, ↓reduceIte]; exact ⟨hS1.1, by rw [hS1.2.1]; exact hnoPc, rfl, hS1.2.2⟩
          · have hrnB : (rn == Reg4.pc) = false := beq_false_of_ne hrn
            simp only [hrnB, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hS1.1.setReg_expr hrn hwb, Ty.setReg_noPc (by rw [hS1.2.1]; exact hnoPc) hrn,
              by simp [State.setReg, State.setMem, hrn, s1], hS1.2.2⟩
      exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex' hS2.2.1
        (by unfold State.inITBlock at hitWf ⊢; rw [hS2.2.2.1]; exact hitWf) hS2.1
        (by unfold State.inITBlock; rw [hS2.2.2.1, hS2.2.2.2]; simpa [State.inITBlock] using hitEq)
        (fun _ _ => rfl) (by rw [hS2.2.2.2]; exact hstep)
  | ldrLit wid signed rt imm wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hrt : rt = Reg4.pc
    · simp [hrt] at hstep
    have hrtB : (rt == Reg4.pc) = false := beq_false_of_ne hrt
    simp only [hrtB, Bool.false_eq_true, ↓reduceIte] at hstep
    let ea := alignDown4 (f.pcOf k + 4#32) + BitVec.ofInt 32 imm
    cases hcap : f.capCovers S (.lit (Int.ofNat ea.toNat)) wid.bytes wid.bytes false with
    | false => dsimp only [ea] at hcap; rw [hcap] at hstep; cases hstep
    | true =>
      have hcap' := hcap; dsimp only [ea] at hcap'
      simp only [hcap', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      have hwPos : 1 ≤ wid.bytes := by cases wid <;> decide
      obtain ⟨halign, _, hcanRd⟩ := capCovers_sound sf he hpre h (hasInt32_lit ι ea) hwPos hwPos hcap
      have hok : InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) (.ldrLit wid signed rt imm wd) s := by
        unfold InstrOk; rw [hAccessExec, hpc]; exact hcanRd
      let v := loadMemVal s.mem ea wid signed
      have hvLt : v.toNat < (if signed then 2 ^ 32 else 2 ^ (8 * wid.bytes)) := by
        cases signed
        · exact loadMemVal_unsigned_lt s.mem ea wid
        · exact v.isLt
      have hex' : exec prof (.ldrLit wid signed rt imm wd) s =
          some (((s.setReg rt v).setPc (s.pc + BitVec.ofNat 32 (Instr.ldrLit wid signed rt imm wd).width)).advanceIT) := by
        rw [hExec] <;> simp [hpc, ea, v, halign, hrtB]
      obtain ⟨h1, hlow1⟩ := h.writeFresh_sound sf hrt (Nat.le_refl _) hvLt
      exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex'
        (Ty.writeFresh_noPc hnoPc hrt)
        (by have hm : (s.setReg rt v).itState = s.itState := by simp [State.setReg, hrt]
            unfold State.inITBlock; rw [hm]; exact hitWf) h1
        (by unfold State.inITBlock; simp [State.setReg, Fn.writeFresh, Ty.addFacts, Ty.setReg, hrt]; simpa [State.inITBlock] using hitEq)
        (fun x hx => hlow1 x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..))) hstep
  | ldrd rt rt2 rn mode =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hbad : rt = Reg4.pc ∨ rt2 = Reg4.pc ∨ rt = rt2
    · rcases hbad with rfl | rfl | hEq
      · simp at hstep
      · simp at hstep
      · simp [hEq] at hstep
    have hbad : rt ≠ Reg4.pc ∧ rt2 ≠ Reg4.pc ∧ rt ≠ rt2 :=
      ⟨(not_or.1 hbad).1, not_or.1 (not_or.1 hbad).2⟩
    have hbadB : (rt == Reg4.pc || rt2 == Reg4.pc || rt == rt2) = false := by
      simp [beq_false_of_ne hbad.1, beq_false_of_ne hbad.2.1, beq_false_of_ne hbad.2.2]
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hstep
    split at hstep
    · cases hstep
    rename_i eaE wbE hmode
    cases hmemOk : f.memAccessOk S eaE 8 4 false with
    | false => simp [hmemOk] at hstep
    | true =>
      simp only [hmemOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      have ⟨hea, hwb⟩ := evalDualMode_sound h hmode
      have ⟨halign, hcanRd⟩ := memAccessOk_sound sf he hpre h hea (by omega) (by omega) hmemOk
      have hok : InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) (.ldrd rt rt2 rn mode) s := by
        unfold InstrOk; rw [hAccessExec]; exact hcanRd
      let ea := (evalDualMode s rn mode).1
      let wb := (evalDualMode s rn mode).2
      let v1 := read32 s.mem ea
      let v2 := read32 s.mem (ea + 4#32)
      let s1 := match (generalizing := false) wb with | some a => if rn == Reg4.pc then s else s.setReg rn a | none => s
      let S1 := match (generalizing := false) wbE with | some a => if rn == Reg4.pc then S else S.setReg rn a | none => S
      have hwbMax : ∀ e, wbE = some e → e.maxVar ≤ S.maxVar := by
        intro e heq
        cases hsn : S.reg rn with
        | none => rw [hsn] at hmode; cases hmode
        | some b =>
          have hbMax : b.maxVar ≤ S.maxVar := by
            unfold Ty.maxVar
            exact Nat.le_trans (foldr_max_ge (fun p : Reg4 × IExpr => p.2.maxVar) S.regs (rn, b) (lookup_mem hsn))
              (Nat.le_max_left ..)
          rw [hsn] at hmode
          cases mode with
          | off _ => cases hmode; cases heq
          | pre imm | post imm =>
            cases hmode; cases heq
            simp only [IExpr.maxVar, IExpr.add, IExpr.lit, List.append_nil]; exact hbMax
      have hS1 : Holds f E S1 s1 ι ∧ (∀ p ∈ S1.regs, p.1 ≠ Reg4.pc) ∧ s1.itState = s.itState ∧
          S1.it = S.it ∧ S1.maxVar ≤ S.maxVar := by
        rcases hwb with ⟨hwbC, hwbE⟩ | ⟨a, aE, hwbC, hwbE, hwb⟩
        · dsimp only [S1, s1, wb]; rw [hwbC, hwbE]; exact ⟨h, hnoPc, rfl, rfl, Nat.le_refl _⟩
        · dsimp only [S1, s1, wb]; rw [hwbC, hwbE]
          by_cases hrn : rn = Reg4.pc
          · have hrnT : (rn == Reg4.pc) = true := by simp [hrn]
            rw [hrnT]; dsimp only
            exact ⟨h, hnoPc, rfl, rfl, Nat.le_refl _⟩
          · have hrnB : (rn == Reg4.pc) = false := beq_false_of_ne hrn
            rw [hrnB]; dsimp only
            exact ⟨h.setReg_expr hrn hwb, Ty.setReg_noPc hnoPc hrn,
              by simp [State.setReg, hrn], rfl,
              Nat.le_trans Ty.setReg_maxVar (Nat.max_le.2 ⟨Nat.le_refl _, hwbMax aE hwbE⟩)⟩
      have hex' : exec prof (.ldrd rt rt2 rn mode) s =
          some ((((s1.setReg rt v1).setReg rt2 v2).setPc
            (s.pc + BitVec.ofNat 32 (Instr.ldrd rt rt2 rn mode).width)).advanceIT) := by
        rw [hExec] <;> simp [ea, wb, v1, v2, s1, halign, beq_false_of_ne hbad.1,
          beq_false_of_ne hbad.2.1, beq_false_of_ne hbad.2.2]
      let x0 := max f.fresh (S.maxVar + 1)
      have hx0S1 : max f.fresh (S1.maxVar + 1) ≤ x0 :=
        Nat.max_le.2 ⟨Nat.le_max_left .., Nat.le_trans (Nat.succ_le_succ hS1.2.2.2.2) (Nat.le_max_right ..)⟩
      have hitM2 : ((s1.setReg rt v1).setReg rt2 v2).itState = s.itState := by
        simp [State.setReg, hbad.1, hbad.2.1, hS1.2.2.1]
      cases hstOff : f.stackOffset? S eaE 8 4 with
      | none =>
        rw [hstOff] at hstep
        obtain ⟨hA, hlowA⟩ := hS1.1.writeFresh_sound sf hbad.1 hx0S1 v1.isLt
        have hx1 : max f.fresh ((Fn.writeFresh S1 rt x0 (2 ^ 32)).maxVar + 1) ≤ x0 + 1 := by
          have hmv := Ty.writeFresh_maxVar (S := S1) (rd := rt) (x := x0) (b := 2 ^ 32)
          have hxf : f.fresh ≤ x0 := Nat.le_max_left ..
          have hxs : S1.maxVar + 1 ≤ x0 := (Nat.max_le.1 hx0S1).2
          exact Nat.max_le.2 ⟨by omega, by omega⟩
        obtain ⟨hB, hlowB⟩ := hA.writeFresh_sound sf hbad.2.1 hx1 v2.isLt
        exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex'
          (Ty.writeFresh_noPc (Ty.writeFresh_noPc hS1.2.1 hbad.1) hbad.2.1)
          (by unfold State.inITBlock; rw [hitM2]; exact hitWf) hB
          (by unfold State.inITBlock; rw [hitM2]; simp only [Fn.writeFresh, Ty.addFacts, Ty.setReg, hS1.2.2.2.1]; simpa [State.inITBlock] using hitEq)
          (fun x hx => (hlowB x (Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.le_max_left ..) (Nat.le_succ _)))).trans
            (hlowA x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..))))
          (by simp only [Fn.writeFresh, Ty.addFacts, Ty.setReg, hS1.2.2.2.1] at hstep ⊢; exact hstep)
      | some c =>
        rw [hstOff] at hstep; dsimp only at hstep
        obtain ⟨heaEq, _, _, _⟩ := stackOffset_sound sf h hea hstOff
        have heaEq' : ea = E.s0.reg Reg4.sp + BitVec.ofInt 32 c := heaEq
        have hea4 : ea + 4#32 = E.s0.reg Reg4.sp + BitVec.ofInt 32 (c + 4) := by
          rw [heaEq']; exact bv_add_ofInt_ofNat (E.s0.reg Reg4.sp) c 4
        -- Step 1: rt (either from slot c or fresh x0)
        have hStep1 : ∃ ιA,
            Holds f E (match S.getSlot4 c with | some e1 => S1.setReg rt e1 | none => Fn.writeFresh S1 rt x0 (2 ^ 32))
              (s1.setReg rt v1) ιA ∧
            (∀ y < x0, ιA y = ι y) ∧
            (∀ p ∈ (match S.getSlot4 c with | some e1 => S1.setReg rt e1 | none => Fn.writeFresh S1 rt x0 (2 ^ 32)).regs, p.1 ≠ Reg4.pc) ∧
            (match S.getSlot4 c with | some e1 => S1.setReg rt e1 | none => Fn.writeFresh S1 rt x0 (2 ^ 32)).maxVar ≤ x0 := by
          cases hsl1 : S.getSlot4 c with
          | some e1 =>
            have hv1 : HasInt32 ι v1 e1 := by
              have hsl := h.slots4 (c, e1) (lookup_mem hsl1)
              simpa [v1, heaEq'] using hsl.2.2.2
            have he1M : e1.maxVar ≤ S.maxVar := by
              unfold Ty.maxVar
              exact Nat.le_trans (foldr_max_ge (fun p : Int × IExpr => p.2.maxVar) S.slots4 (c, e1) (lookup_mem hsl1))
                (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
            have hmv : (S1.setReg rt e1).maxVar ≤ x0 := by
              have := Ty.setReg_maxVar (S := S1) (rd := rt) (e := e1)
              have hxs : S.maxVar + 1 ≤ x0 := Nat.le_max_right ..
              have hs1 : S1.maxVar ≤ S.maxVar := hS1.2.2.2.2
              omega
            exact ⟨ι, hS1.1.setReg_expr hbad.1 hv1, fun _ _ => rfl, Ty.setReg_noPc hS1.2.1 hbad.1, hmv⟩
          | none =>
            obtain ⟨hA, hlowA⟩ := hS1.1.writeFresh_sound sf hbad.1 hx0S1 v1.isLt
            have hmv : (Fn.writeFresh S1 rt x0 (2 ^ 32)).maxVar ≤ x0 := by
              have := Ty.writeFresh_maxVar (S := S1) (rd := rt) (x := x0) (b := 2 ^ 32)
              have hxs : S1.maxVar + 1 ≤ x0 := (Nat.max_le.1 hx0S1).2
              omega
            exact ⟨_, hA, hlowA, Ty.writeFresh_noPc hS1.2.1 hbad.1, hmv⟩
        obtain ⟨ιA, hA, hlowA, hnoPcA, hmaxA⟩ := hStep1
        let sA := match S.getSlot4 c with | some e1 => S1.setReg rt e1 | none => Fn.writeFresh S1 rt x0 (2 ^ 32)
        have hsetIt : ∀ (T : Ty) r e, (T.setReg r e).it = T.it := fun _ _ _ => rfl
        have hwfIt : ∀ (T : Ty) r x b, (Fn.writeFresh T r x b).it = T.it := fun _ _ _ _ => rfl
        have hsAit : (match S.getSlot4 c with | some e1 => S1.setReg rt e1 | none => Fn.writeFresh S1 rt x0 (2 ^ 32)).it = S.it := by
          cases S.getSlot4 c <;> exact hS1.2.2.2.1
        cases hsl2 : S.getSlot4 (c + 4) with
        | some e2 =>
          rw [hsl2] at hstep; dsimp only at hstep
          have hv2 : HasInt32 ιA v2 e2 := by
            have hsl := h.slots4 (c + 4, e2) (lookup_mem hsl2)
            have h0 : HasInt32 ι v2 e2 := by simpa [v2, hea4] using hsl.2.2.2
            have heq := IExpr.eval_congr_vars e2 (fun v hv =>
              hlowA v (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (S.maxVar_bound.2.2.2 _ (lookup_mem hsl2) v hv))
                (Nat.le_max_right ..)))
            unfold HasInt32 at h0 ⊢; rwa [heq]
          have hB := hA.setReg_expr hbad.2.1 hv2
          exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex'
            (Ty.setReg_noPc hnoPcA hbad.2.1)
            (by unfold State.inITBlock; rw [hitM2]; exact hitWf) hB
            (by unfold State.inITBlock; rw [hitM2, hsetIt, hsAit]; simpa [State.inITBlock] using hitEq)
            (fun x hx => hlowA x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..)))
            (by rw [hsetIt, hsAit]; exact hstep)
        | none =>
          rw [hsl2] at hstep; dsimp only at hstep
          have hx1 : max f.fresh (sA.maxVar + 1) ≤ x0 + 1 :=
            Nat.max_le.2 ⟨Nat.le_trans (Nat.le_max_left ..) (Nat.le_succ _), Nat.succ_le_succ hmaxA⟩
          obtain ⟨hB, hlowB⟩ := hA.writeFresh_sound sf hbad.2.1 hx1 v2.isLt
          exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex'
            (Ty.writeFresh_noPc hnoPcA hbad.2.1)
            (by unfold State.inITBlock; rw [hitM2]; exact hitWf) hB
            (by unfold State.inITBlock; rw [hitM2, hwfIt, hsAit]; simpa [State.inITBlock] using hitEq)
            (fun x hx => (hlowB x (Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.le_max_left ..) (Nat.le_succ _)))).trans
              (hlowA x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..))))
            (by rw [hwfIt, hsAit]; exact hstep)
  | strd rt rt2 rn mode =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hbad : rt = Reg4.pc ∨ rt2 = Reg4.pc
    · rcases hbad with rfl | rfl <;> simp at hstep
    have hbad := not_or.1 hbad
    have hbadB : (rt == Reg4.pc || rt2 == Reg4.pc) = false := by
      simp [beq_false_of_ne hbad.1, beq_false_of_ne hbad.2]
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hstep
    split at hstep
    · cases hstep
    rename_i eaE wbE hmode
    cases hmemOk : f.memAccessOk S eaE 8 4 true with
    | false => simp [hmemOk] at hstep
    | true =>
      simp only [hmemOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      have ⟨hea, hwb⟩ := evalDualMode_sound h hmode
      have ⟨halign, hcanWr⟩ := memAccessOk_sound sf he hpre h hea (by omega) (by omega) hmemOk
      have hok : InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) (.strd rt rt2 rn mode) s := by
        unfold InstrOk; rw [hAccessExec]; exact hcanWr
      let ea := (evalDualMode s rn mode).1
      let wb := (evalDualMode s rn mode).2
      let m1 := writeLE s.mem ea (s.reg rt).toNat 4
      let m2 := writeLE m1 (ea + 4#32) (s.reg rt2).toNat 4
      let s1 := s.setMem m2
      let s2 := match (generalizing := false) wb with | some a => if rn == Reg4.pc then s1 else s1.setReg rn a | none => s1
      have hex' : exec prof (.strd rt rt2 rn mode) s =
          some ((s2.setPc (s.pc + BitVec.ofNat 32 (Instr.strd rt rt2 rn mode).width)).advanceIT) := by
        rw [hExec] <;> simp [ea, wb, m1, m2, s1, s2, halign, beq_false_of_ne hbad.1, beq_false_of_ne hbad.2]
      have hperm1 : ∀ j < 4, ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable (ea + BitVec.ofNat 32 j) :=
        fun j hj => hcanWr j (by omega)
      have hperm2 : ∀ j < 4, ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).writable ((ea + 4#32) + BitVec.ofNat 32 j) := by
        intro j hj
        have : (ea + 4#32) + BitVec.ofNat 32 j = ea + BitVec.ofNat 32 (4 + j) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [this]; exact hcanWr (4 + j) (by omega)
      let S1 :=
        if f.capCovers S eaE 8 4 true then S
        else match f.stackOffset? S eaE 8 4 with
          | some c =>
            let sA := match S.reg rt with | some v1 => S.setSlot4 c v1 | none => S.killSlots c (c + 4)
            match S.reg rt2 with | some v2 => sA.setSlot4 (c + 4) v2 | none => sA.killSlots (c + 4) (c + 8)
          | none => S.clearSlots
      have hS1 : Holds f E S1 s1 ι ∧ S1.regs = S.regs ∧ S1.it = S.it := by
        by_cases hcap : f.capCovers S eaE 8 4 true = true
        · simp only [S1, hcap, ↓reduceIte]
          obtain ⟨_, ⟨b, hbm, hfp, _⟩, _⟩ := capCovers_sound sf he hpre h hea (by omega) (by omega) hcap
          have hA := h.writeMem_cap (val := (s.reg rt).toNat) hpre hperm1 ⟨b, hbm, fun j hj => hfp j (by omega)⟩
          have hB := hA.writeMem_cap (val := (s.reg rt2).toNat) hpre hperm2 ⟨b, hbm, fun j hj => by
            have : (ea + 4#32) + BitVec.ofNat 32 j = ea + BitVec.ofNat 32 (4 + j) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [this]; exact hfp (4 + j) (by omega)⟩
          exact ⟨by simpa [s1, m2, m1, State.setMem] using hB, by simp, by simp⟩
        · simp only [S1, hcap, Bool.false_eq_true, ↓reduceIte]
          cases hstOff : f.stackOffset? S eaE 8 4 with
          | none =>
            have hA := h.writeMem_clearSlots (val := (s.reg rt).toNat) hperm1
            have hB := hA.writeMem_clearSlots (val := (s.reg rt2).toNat) hperm2
            exact ⟨by simpa [s1, m2, m1, State.setMem, Ty.clearSlots] using hB, rfl, rfl⟩
          | some c =>
            obtain ⟨heaEq, hc1, hc2, hc4⟩ := stackOffset_sound sf h hea hstOff
            replace hc2 : c + 8 ≤ 0 := hc2
            replace hc4 : c % 4 = 0 := hc4
            have heaEq' : ea = E.s0.reg Reg4.sp + BitVec.ofInt 32 c := heaEq
            have hea4 : ea + 4#32 = E.s0.reg Reg4.sp + BitVec.ofInt 32 (c + 4) := by
              rw [heaEq']; exact bv_add_ofInt_ofNat (E.s0.reg Reg4.sp) c 4
            have hA : Holds f E (match S.reg rt with | some v1 => S.setSlot4 c v1 | none => S.killSlots c (c + 4))
                (s.setMem m1) ι := by
              cases h1 : S.reg rt with
              | some v1 =>
                have := h.writeMem_setSlot4 (c := c) hpre hc1 (by omega) hc4 (h.regs (rt, v1) (lookup_mem h1)) (by rw [← heaEq']; exact hperm1)
                simpa [m1, heaEq'] using this
              | none =>
                have := h.writeMem_killSlots (c := c) (w := 4) (val := (s.reg rt).toNat) hpre hc1 (show c + 4 ≤ 0 by omega) (by rw [← heaEq']; exact hperm1)
                simpa [m1, heaEq'] using this
            have hB : Holds f E (match S.reg rt2 with
                  | some v2 => (match S.reg rt with | some v1 => S.setSlot4 c v1 | none => S.killSlots c (c + 4)).setSlot4 (c + 4) v2
                  | none => (match S.reg rt with | some v1 => S.setSlot4 c v1 | none => S.killSlots c (c + 4)).killSlots (c + 4) (c + 8))
                s1 ι := by
              cases h2 : S.reg rt2 with
              | some v2 =>
                have := hA.writeMem_setSlot4 (c := c + 4) hpre (by omega) (by omega) (by omega) (h.regs (rt2, v2) (lookup_mem h2)) (by rw [← hea4]; exact hperm2)
                simpa [s1, m2, hea4, State.setMem] using this
              | none =>
                have := hA.writeMem_killSlots (c := c + 4) (w := 4) (val := (s.reg rt2).toNat) hpre (by omega) (show c + 4 + 4 ≤ 0 by omega) (by rw [← hea4]; exact hperm2)
                simpa [s1, m2, hea4, State.setMem, show c + 4 + 4 = c + 8 by omega] using this
            have hregsEq : (match S.reg rt2 with
                  | some v2 => (match S.reg rt with | some v1 => S.setSlot4 c v1 | none => S.killSlots c (c + 4)).setSlot4 (c + 4) v2
                  | none => (match S.reg rt with | some v1 => S.setSlot4 c v1 | none => S.killSlots c (c + 4)).killSlots (c + 4) (c + 8)).regs = S.regs := by
              cases S.reg rt <;> cases S.reg rt2 <;> rfl
            have hitEqS1 : (match S.reg rt2 with
                  | some v2 => (match S.reg rt with | some v1 => S.setSlot4 c v1 | none => S.killSlots c (c + 4)).setSlot4 (c + 4) v2
                  | none => (match S.reg rt with | some v1 => S.setSlot4 c v1 | none => S.killSlots c (c + 4)).killSlots (c + 4) (c + 8)).it = S.it := by
              cases S.reg rt <;> cases S.reg rt2 <;> rfl
            exact ⟨hB, hregsEq, hitEqS1⟩
      let S2 := match (generalizing := false) wbE with | some a => if rn == Reg4.pc then S1 else S1.setReg rn a | none => S1
      have hS2 : Holds f E S2 s2 ι ∧ (∀ p ∈ S2.regs, p.1 ≠ Reg4.pc) ∧ s2.itState = s.itState ∧ S2.it = S.it := by
        rcases hwb with ⟨hwbC, hwbE⟩ | ⟨a, aE, hwbC, hwbE, hwb⟩
        · dsimp only [S2, s2, wb]; rw [hwbC, hwbE]; exact ⟨hS1.1, by rw [hS1.2.1]; exact hnoPc, rfl, hS1.2.2⟩
        · dsimp only [S2, s2, wb]; rw [hwbC, hwbE]
          by_cases hrn : rn = Reg4.pc
          · have hrnT : (rn == Reg4.pc) = true := by simp [hrn]
            rw [hrnT]; simp only [↓reduceIte]
            exact ⟨hS1.1, by rw [hS1.2.1]; exact hnoPc, rfl, hS1.2.2⟩
          · have hrnB : (rn == Reg4.pc) = false := beq_false_of_ne hrn
            rw [hrnB]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨hS1.1.setReg_expr hrn hwb, Ty.setReg_noPc (by rw [hS1.2.1]; exact hnoPc) hrn,
              by simp [State.setReg, State.setMem, hrn, s1], hS1.2.2⟩
      exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex' hS2.2.1
        (by unfold State.inITBlock; rw [hS2.2.2.1]; exact hitWf) hS2.1
        (by unfold State.inITBlock; rw [hS2.2.2.1, hS2.2.2.2]; simpa [State.inITBlock] using hitEq)
        (fun _ _ => rfl) (by rw [hS2.2.2.2]; exact hstep)
  | push rl wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hbad : rl.getLsbD 13 = true ∨ rl.getLsbD 15 = true
    · rcases hbad with h13 | h15
      · simp [h13] at hstep
      · simp [h15] at hstep
    have hbad := not_or.1 hbad
    have h13F : rl.getLsbD 13 = false := Bool.eq_false_iff.2 hbad.1
    have h15F : rl.getLsbD 15 = false := Bool.eq_false_iff.2 hbad.2
    have hbadB : (rl.getLsbD 13 || rl.getLsbD 15) = false := by rw [h13F, h15F]; rfl
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hsp : S.reg Reg4.sp with
    | none => rw [hsp] at hstep; cases hstep
    | some spCur =>
      rw [hsp] at hstep; dsimp only at hstep
      let regs := regListIndices rl
      let n := 4 * regs.length
      let newSpE := spCur.sub (.lit (Int.ofNat n))
      cases hcov : f.stackCovers S newSpE n 4 with
      | false => dsimp only [regs, n, newSpE] at hcov; rw [hcov] at hstep; cases hstep
      | true =>
        have hcov' := hcov; dsimp only [regs, n, newSpE] at hcov'
        simp only [hcov', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        have hpop : popcount16 rl = regs.length := popcount16_eq_length rl
        let newSp := s.reg Reg4.sp - BitVec.ofNat 32 n
        -- Note: `n ≤ 64`, so `(BitVec.ofNat 32 n).toNat = n`
        have hnLt : n < 2 ^ 32 := by
          have : regs.length ≤ 16 := by
            unfold regs regListIndices
            exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
          omega
        have hnewSpHas' : HasInt32 ι newSp newSpE := by
          have hlit : HasInt32 ι (BitVec.ofNat 32 n) (.lit (Int.ofNat n)) := by
            unfold HasInt32; simp [IExpr.eval_lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt]
          exact hasInt32_sub (h.regs (Reg4.sp, spCur) (lookup_mem hsp)) hlit
        have ⟨halign, hcanWr⟩ := stackCovers_sound sf he hpre h hnewSpHas' (by omega) hcov
        have hok : InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) (.push rl wd) s := by
          unfold InstrOk; rw [hAccessExec]; simp only [hpop]; exact hcanWr
        let m' := storeRegs s.mem newSp s regs
        have hex' : exec prof (.push rl wd) s =
            some ((((s.setMem m').setReg Reg4.sp newSp).setPc
              (s.pc + BitVec.ofNat 32 (Instr.push rl wd).width)).advanceIT) := by
          have h13' : rl[13] = false := by simpa using h13F
          have h15' : rl[15] = false := by simpa using h15F
          rw [hExec] <;> simp [hbadB, hpop, regs, n, newSp, m', halign, h13', h15']
        let S1 := match f.stackOffset? S newSpE n 4 with
          | some c0 => regs.zipIdx.foldl (fun (st : Ty) (r, j) =>
              let off := c0 + Int.ofNat (4 * j)
              match S.reg r with | some v => st.setSlot4 off v | none => st.killSlots off (off + 4)) S
          | none => S.clearSlots
        have hS1 : Holds f E S1 (s.setMem m') ι ∧ S1.regs = S.regs ∧ S1.it = S.it := by
          cases hstOff : f.stackOffset? S newSpE n 4 with
          | none =>
            simp only [S1, hstOff]
            exact ⟨⟨h.live, h.it, h.prot, h.regs, h.facts, h.flags, (fun _ hp => by cases hp),
              storeRegs_frame (s := s) regs newSp s.mem h.frame hcanWr⟩, rfl, rfl⟩
          | some c0 =>
            obtain ⟨hnewEq, hc1, hc2, hc4⟩ := stackOffset_sound sf h hnewSpHas' hstOff
            have hst := storeRegs_stack_slots hpre h regs c0 0 (by simpa using hc1) (by simpa [n] using hc2) hc4
              (by intro j hj; have hw := hcanWr j hj; rw [hnewEq] at hw; simpa using hw) S s.mem (by simpa [State.setMem] using h)
            have hfoldProps : ∀ (l : List (Reg4 × Nat)) (acc : Ty),
                (l.foldl (fun (st : Ty) (r, j) =>
                  let off := c0 + Int.ofNat (4 * j)
                  match S.reg r with | some v => st.setSlot4 off v | none => st.killSlots off (off + 4)) acc).regs = acc.regs ∧
                (l.foldl (fun (st : Ty) (r, j) =>
                  let off := c0 + Int.ofNat (4 * j)
                  match S.reg r with | some v => st.setSlot4 off v | none => st.killSlots off (off + 4)) acc).it = acc.it := by
              intro l; induction l with
              | nil => intro acc; exact ⟨rfl, rfl⟩
              | cons p ps ih =>
                intro acc; simp only [List.foldl_cons]
                obtain ⟨hr, hi⟩ := ih _
                rw [hr, hi]; cases S.reg p.1 <;> exact ⟨rfl, rfl⟩
            exact ⟨by simp [S1, hstOff, m', hnewEq] at hst ⊢; exact hst,
              by simpa [S1, hstOff] using (hfoldProps regs.zipIdx S).1,
              by simpa [S1, hstOff] using (hfoldProps regs.zipIdx S).2⟩
        have hS2 := hS1.1.setReg_expr (by decide : Reg4.sp ≠ Reg4.pc) hnewSpHas'
        exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex'
          (Ty.setReg_noPc (by rw [hS1.2.1]; exact hnoPc) (by decide))
          (by unfold State.inITBlock; simp [State.setReg, State.setMem]; simpa [State.inITBlock] using hitWf) hS2
          (by unfold State.inITBlock; simp [State.setReg, State.setMem, Ty.setReg, hS1.2.2]; simpa [State.inITBlock] using hitEq)
          (fun _ _ => rfl) (by rw [show (S1.setReg Reg4.sp newSpE).it = S.it from hS1.2.2]; exact hstep)
  | pop rl wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases h13 : rl.getLsbD 13 = true
    · simp [h13] at hstep
    have h13F : rl.getLsbD 13 = false := Bool.eq_false_iff.2 h13
    simp only [h13F, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hsp : S.reg Reg4.sp with
    | none => rw [hsp] at hstep; cases hstep
    | some spCur =>
      rw [hsp] at hstep
      let regs := regListIndices rl
      let n := 4 * regs.length
      cases hcov : f.stackCovers S spCur n 4 with
      | false => simp [regs, n, hcov] at hstep
      | true =>
        simp only [regs, n, hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        have hpop : popcount16 rl = regs.length := popcount16_eq_length rl
        have hspHas := h.regs (Reg4.sp, spCur) (lookup_mem hsp)
        have ⟨halign, hcanRd⟩ := stackCovers_sound sf he hpre h hspHas (by omega) hcov
        have hok : InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) (.pop rl wd) s := by
          unfold InstrOk; rw [hAccessExec]; simp only [hpop]; exact Shared.Perm.canRead_of_canWrite hcanRd
        have hnLt : n < 2 ^ 32 := by
          have : regs.length ≤ 16 := Nat.le_trans (List.length_filterMap_le _ _) (by simp)
          omega
        let newSp := s.reg Reg4.sp + BitVec.ofNat 32 n
        let newSpE := spCur.add (.lit (Int.ofNat n))
        have hnewSpHas : HasInt32 ι newSp newSpE := by
          have hlit : HasInt32 ι (BitVec.ofNat 32 n) (.lit (Int.ofNat n)) := by
            unfold HasInt32; simp [IExpr.eval_lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt]
          exact hasInt32_add hspHas hlit
        let c0? := f.stackOffset? S spCur n 4
        have hc0Eq : ∀ c0, c0? = some c0 → s.reg Reg4.sp = E.s0.reg Reg4.sp + BitVec.ofInt 32 c0 := fun c0 hc0 =>
          (stackOffset_sound sf h hspHas hc0).1
        let x0 := max f.fresh (S.maxVar + 1)
        have hLoop := loadRegs_pop_loop sf h regs c0? (s.reg Reg4.sp) 0 hc0Eq x0 (Nat.le_refl _)
          S s ι none h (fun _ _ => rfl) (Nat.le_refl _) hnoPc (regListIndices_nodup rl)
        simp only [Nat.mul_zero, BitVec.add_zero] at hLoop
        obtain ⟨hmem1, hpc1, hit1, hnoPc1, hisSome, hpcOk, ι1, h1, hlow1⟩ := hLoop
        let s1 := (loadRegs s s.mem (s.reg Reg4.sp) regs).1
        let pcv? := (loadRegs s s.mem (s.reg Reg4.sp) regs).2
        let S1 := (regs.zipIdx.foldl (fun (st, pcE) (r, j) =>
          let val? := c0?.bind (fun c0 => S.getSlot4 (c0 + Int.ofNat (4 * j)))
          if r == Reg4.pc then (st, val?)
          else match val? with | some ev => (st.setReg r ev, pcE) | none => (Fn.writeFresh st r (x0 + j) (2 ^ 32), pcE)) (S, none)).1
        let pcSlot? := (regs.zipIdx.foldl (fun (st, pcE) (r, j) =>
          let val? := c0?.bind (fun c0 => S.getSlot4 (c0 + Int.ofNat (4 * j)))
          if r == Reg4.pc then (st, val?)
          else match val? with | some ev => (st.setReg r ev, pcE) | none => (Fn.writeFresh st r (x0 + j) (2 ^ 32), pcE)) (S, none)).2
        replace hit1 : s1.itState = s.itState := hit1
        replace hnoPc1 : ∀ p ∈ S1.regs, p.1 ≠ Reg4.pc := hnoPc1
        replace hisSome : pcv?.isSome = regs.contains Reg4.pc := hisSome
        replace hpcOk : ∀ pcv, pcv? = some pcv → ∀ e, pcSlot? = some e → HasInt32 ι pcv e := hpcOk
        replace h1 : Holds f E S1 s1 ι1 := h1
        have hS1it : S1.it = S.it := by
          have go : ∀ (l : List (Reg4 × Nat)) (st : Ty) (pe : Option IExpr),
              (l.foldl (fun (st, pcE) (r, j) =>
                let val? := c0?.bind (fun c0 => S.getSlot4 (c0 + Int.ofNat (4 * j)))
                if r == Reg4.pc then (st, val?)
                else match val? with | some ev => (st.setReg r ev, pcE) | none => (Fn.writeFresh st r (x0 + j) (2 ^ 32), pcE)) (st, pe)).1.it = st.it := by
            intro l; induction l with
            | nil => intro _ _; rfl
            | cons p ps ih =>
              intro st pe; simp only [List.foldl_cons]; rw [ih]
              split
              · rfl
              · split <;> rfl
          exact go regs.zipIdx S none
        have hnewSpHas1 : HasInt32 ι1 newSp newSpE := by
          have heq := IExpr.eval_congr_vars newSpE (fun v hv =>
            hlow1 v (by
              have hspM : ∀ w ∈ spCur.vars, w ≤ S.maxVar := S.maxVar_bound.1 (Reg4.sp, spCur) (lookup_mem hsp)
              have hvm : v ∈ spCur.vars := by
                simp only [newSpE, IExpr.vars, IExpr.add, IExpr.lit, List.append_nil] at hv; exact hv
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (hspM v hvm)) (Nat.le_max_right ..)))
          unfold HasInt32 at hnewSpHas ⊢; rwa [heq]
        have h2 := h1.setReg_expr (by decide : Reg4.sp ≠ Reg4.pc) hnewSpHas1
        have hcont15 : regs.contains Reg4.pc = rl.getLsbD 15 := by
          cases h15 : rl.getLsbD 15 with
          | true =>
            have hm : Reg4.pc ∈ regs := regListIndices_mem_getLsbD.2 h15
            exact List.elem_eq_true_of_mem hm
          | false =>
            cases hc : regs.contains Reg4.pc with
            | false => rfl
            | true =>
              have hm : Reg4.pc ∈ regs := List.mem_of_elem_eq_true hc
              have := regListIndices_mem_getLsbD.1 hm
              rw [h15] at this; cases this
        by_cases h15 : rl.getLsbD 15 = true
        · -- Interworking return via `pop {..., pc}`!
          simp only [h15, ↓reduceIte] at hstep
          have hpcvSome : ∃ pcv, pcv? = some pcv := by
            rw [hcont15, h15] at hisSome
            cases hp : pcv? with
            | none => rw [hp] at hisSome; cases hisSome
            | some v => exact ⟨v, rfl⟩
          obtain ⟨pcv, hpcv⟩ := hpcvSome
          -- nextIt must be 0#8
          by_cases hnextIt : (if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8) = 0#8
          · simp only [hnextIt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hstep
            split at hstep
            case h_2 => cases hstep
            rename_i pcE lr0 hpcS0 hlrE
            have hpcS : pcSlot? = some pcE := hpcS0
            simp only [Bool.and_eq_true] at hstep
            obtain ⟨heqLr, hretOk⟩ := hstep
            have hpcvHas := hpcOk pcv hpcv pcE hpcS
            have hent := ent_sound heqLr ι hH
            have hmod := hasInt32_of_eqMod32 hpcvHas hent
            obtain ⟨vlr, hvlr, rfl⟩ : ∃ vlr, f.lrVar = some vlr ∧ lr0 = .var vlr := by
              unfold Fn.lrExpr at hlrE
              cases hl : f.lrVar with
              | none => rw [hl] at hlrE; cases hlrE
              | some v => rw [hl] at hlrE; cases hlrE; exact ⟨v, rfl, rfl⟩
            have hlrVal : ι vlr = Int.ofNat (E.s0.reg Reg4.lr).toNat := by
              have hm := lookup_mem hvlr
              rw [h.prot vlr (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
              exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
            have hpcvEqLr : pcv = E.s0.reg Reg4.lr := by
              rw [hasInt32_iff] at hmod
              simp only [IExpr.eval_var, hlrVal, Int.ofNat_eq_natCast] at hmod
              have hpLt := pcv.isLt; have hlLt := (E.s0.reg Reg4.lr).isLt
              apply BitVec.eq_of_toNat_eq; omega
            have hbx : bxWritePC pcv = some (returnPc (E.s0.reg Reg4.lr)) := by
              rw [hpcvEqLr]; unfold bxWritePC returnPc
              have hlt := he.lrNotExc; have hth := he.lrThumb
              simp [show ¬ ((E.s0.reg Reg4.lr).toNat ≥ 0xF0000000) by omega, hth]
            have hex' : exec prof (.pop rl wd) s =
                some ((((s1.setReg Reg4.sp newSp).setPc (returnPc (E.s0.reg Reg4.lr))).advanceIT)) := by
              have h13' : rl[13] = false := by simpa using h13F
              rw [hExec] <;> simp [h13', halign, hpop, regs, n, newSp, s1, pcv?, hpcv, hbx]
            have hitWf2 : !(s1.setReg Reg4.sp newSp).inITBlock → (s1.setReg Reg4.sp newSp).itState = 0#8 := by
              have e : (s1.setReg Reg4.sp newSp).itState = s.itState := by simp [State.setReg, hit1]
              unfold State.inITBlock; rw [e]; exact hitWf
            rw [advanceIT_state _ hitWf2] at hex'
            have hitZero : (if (s1.setReg Reg4.sp newSp).inITBlock then State.itAdvance (s1.setReg Reg4.sp newSp).itState else 0#8) = 0#8 := by
              have e : (s1.setReg Reg4.sp newSp).itState = s.itState := by simp [State.setReg, hit1]
              unfold State.inITBlock; rw [e]; exact hitEq.trans hnextIt
            rw [hitZero] at hex'
            have hst : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s
                { s1.setReg Reg4.sp newSp with pc := returnPc (E.s0.reg Reg4.lr), itState := 0#8 } :=
              .exec hd.2 hi hok hex'
            have h2' := h2.setPc_it (Ty.setReg_noPc hnoPc1 (by decide)) (returnPc (E.s0.reg Reg4.lr)) 0#8
            -- Note: `retOk` doesn't depend on `S.it`, so `retOk S2 = retOk { S2 with it := 0#8 }`
            exact step_to_ret (S := { S1.setReg Reg4.sp newSpE with it := 0#8 }) sf he hpre hd hst
              rfl rfl h2' hretOk
          · have hne : ((if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8) != 0#8) = true :=
              bne_iff_ne.2 hnextIt
            simp [hne] at hstep
            obtain ⟨hc, -⟩ := hstep
            exact (hnextIt (by rcases hc with hc | hc <;> simp [hc])).elim
        · have h15F : rl.getLsbD 15 = false := Bool.eq_false_iff.2 h15
          simp only [h15F, Bool.false_eq_true, ↓reduceIte] at hstep
          have hpcvNone : pcv? = none := by
            rw [hcont15, h15F] at hisSome
            cases hp : pcv? with
            | none => rfl
            | some _ => rw [hp] at hisSome; cases hisSome
          have hex' : exec prof (.pop rl wd) s =
              some ((((s1.setReg Reg4.sp newSp).setPc (s.pc + BitVec.ofNat 32 (Instr.pop rl wd).width)).advanceIT)) := by
            have h13' : rl[13] = false := by simpa using h13F
            rw [hExec] <;> simp [h13', halign, hpop, regs, n, newSp, s1, pcv?, hpcvNone]
          exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex'
            (Ty.setReg_noPc hnoPc1 (by decide))
            (by unfold State.inITBlock; simp [State.setReg, hit1]; simpa [State.inITBlock] using hitWf) h2
            (by unfold State.inITBlock; simp [State.setReg, Ty.setReg, hit1, hS1it]; simpa [State.inITBlock] using hitEq)
            (fun x hx => hlow1 x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..)))
            (by rw [show (S1.setReg Reg4.sp newSpE).it = S.it from hS1it]; exact hstep)
  | ldm rn rl wb wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hbad : rn = Reg4.pc ∨ rl.getLsbD 15 = true
    · rcases hbad with rfl | h15
      · simp at hstep
      · simp [h15] at hstep
    have hbad := not_or.1 hbad
    have h15F : rl.getLsbD 15 = false := Bool.eq_false_iff.2 hbad.2
    have hbadB : (rn == Reg4.pc || rl.getLsbD 15) = false := by
      rw [beq_false_of_ne hbad.1, h15F]; rfl
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hsn : S.reg rn with
    | none => rw [hsn] at hstep; cases hstep
    | some baseE =>
      rw [hsn] at hstep
      let regs := regListIndices rl
      let n := 4 * regs.length
      cases hmemOk : f.memAccessOk S baseE n 4 false with
      | false => simp [regs, n, hmemOk] at hstep
      | true =>
        simp only [regs, n, hmemOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        have hpop : popcount16 rl = regs.length := popcount16_eq_length rl
        have hbaseHas : HasInt32 ι (s.reg rn) baseE := h.regs (rn, baseE) (lookup_mem hsn)
        -- Note: if n = 0, aligned32 is still checked by memAccessOk via align = 4 ≥ 1!
        -- Wait: memAccessOk_sound takes `hwidth : 1 ≤ width`; what if `rl = 0` (`n = 0`)?
        -- For `n = 0`, `canRead a 0` is vacuously true and `stackCovers`/`capCovers` still checks `ent H (.dvd 4 baseE)`!
        have ⟨halign, hcanRd⟩ : aligned32 (s.reg rn) 4 ∧ ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canRead (s.reg rn) n := by
          by_cases hn0 : n = 0
          · rw [hn0] at hmemOk ⊢
            refine ⟨?_, fun j hj => nomatch hj⟩
            -- Both stackCovers and capCovers check `ent H (.dvd 4 baseE)`!
            unfold Fn.memAccessOk at hmemOk
            rw [Bool.or_eq_true] at hmemOk
            rcases hmemOk with hst | hcap
            · unfold Fn.stackCovers at hst
              cases hsp0 : f.spExpr with
              | none => rw [hsp0] at hst; cases hst
              | some sp0 =>
                rw [hsp0] at hst; simp only [Bool.and_eq_true] at hst
                have hdvd := ent_sound (show ent (f.hypsOf S) (.dvd 4 baseE) = true by simpa using hst.1.1) ι hH
                have hlo := ent_sound hst.1.2 ι hH
                have hhi := ent_sound hst.2 ι hH
                simp only [Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_add, IExpr.eval_lit,
                  decide_eq_true_eq] at hdvd hlo hhi
                obtain ⟨vsp, hvsp, rfl⟩ : ∃ vsp, f.spVar = some vsp ∧ sp0 = .var vsp := by
                  unfold Fn.spExpr at hsp0
                  cases hv : f.spVar with | none => rw [hv] at hsp0; cases hsp0 | some v => rw [hv] at hsp0; cases hsp0; exact ⟨v, rfl, rfl⟩
                have hvspVal : ι vsp = Int.ofNat (E.s0.reg Reg4.sp).toNat := by
                  rw [h.prot vsp (List.mem_append_right _ (List.mem_map.2 ⟨_, lookup_mem hvsp, rfl⟩))]
                  exact entryVal_reg sf.regVarNodup E.ιp E.s0 (lookup_mem hvsp)
                simp only [IExpr.eval_var, hvspVal, Int.ofNat_eq_natCast] at hlo hhi
                have hspB := hpre.2.2.2.2.2; have hspL := (E.s0.reg Reg4.sp).isLt
                have heq := hasInt32_toNat_eq hbaseHas (by omega) (by omega)
                unfold aligned32; omega
            · unfold Fn.capCovers at hcap
              dsimp only at hcap
              have hal : ent (f.hypsOf S) (.dvd 4 baseE) = true := by
                revert hcap; cases ent (f.hypsOf S) (.dvd 4 baseE) <;> simp
              have hdvd := ent_sound hal ι hH
              simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at hdvd
              simp only [hal, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hcap
              obtain ⟨b, hbm, hbok⟩ := hcap
              obtain ⟨_, bc, hkind, _, _, hgrd⟩ := sf.sigF.borrowOk b hbm
              rw [hkind] at hbok; simp only [Bool.and_eq_true] at hbok
              have h1 := ent_sound hbok.1.2 ι hH; have h2 := ent_sound hbok.2 ι hH
              simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit, decide_eq_true_eq] at h1 h2
              have hbv := hpre.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
              unfold capValid32 at hbv; rw [hkind] at hbv
              obtain ⟨hb0, hl0, hsum, _⟩ := hbv (by simp [hgrd, Constr.holds, Constr.eval])
              have hιpB : bc.base.eval ι = bc.base.eval E.ιp := IExpr.eval_congr_vars bc.base (fun v hv => by
                have hvm := sf.sigF.borrowVars b hbm v (by unfold capVars; rw [hkind]; simp [hv])
                rw [h.prot v (List.mem_append_left _ hvm)]; exact entryVal_param (fun u hu => (sf.regVarDisj u hu).1) E.ιp E.s0 hvm)
              have hιpL : bc.len.eval ι = bc.len.eval E.ιp := IExpr.eval_congr_vars bc.len (fun v hv => by
                have hvm := sf.sigF.borrowVars b hbm v (by unfold capVars; rw [hkind]; simp [hv])
                rw [h.prot v (List.mem_append_left _ hvm)]; exact entryVal_param (fun u hu => (sf.regVarDisj u hu).1) E.ιp E.s0 hvm)
              rw [hιpB] at h1 h2; rw [hιpL] at h2
              simp only [Int.ofNat_eq_natCast] at h1 h2
              by_cases htop : baseE.eval ι = 2 ^ 32
              · have := hasInt32_iff.1 hbaseHas
                unfold aligned32; omega
              · have heq := hasInt32_toNat_eq hbaseHas (by omega) (by omega)
                unfold aligned32; omega
          · exact memAccessOk_sound sf he hpre h hbaseHas (by omega) (by omega) hmemOk
        have hok : InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) (.ldm rn rl wb wd) s := by
          unfold InstrOk; rw [hAccessExec]; simp only [hpop]; exact hcanRd
        have hnoPcList : ∀ r ∈ regs, r ≠ Reg4.pc := fun r hr heq => by
          subst heq
          have := regListIndices_mem_getLsbD.1 hr
          exact hbad.2 this
        let x0 := max f.fresh (S.maxVar + 1)
        obtain ⟨hpcvNone, hmem1, hpc1, hit1, hnoPc1, ι1, h1, hlow1⟩ :=
          loadRegs_fresh_sound sf s.mem regs hnoPcList (s.reg rn) x0 0 S s ι h hnoPc (Nat.le_refl _)
        let s1 := (loadRegs s s.mem (s.reg rn) regs).1
        let S1 := (regs.zipIdx 0).foldl (fun st (r, j) => Fn.writeFresh st r (x0 + j) (2 ^ 32)) S
        replace hit1 : s1.itState = s.itState := hit1
        replace hmem1 : s1.mem = s.mem := hmem1
        replace hnoPc1 : ∀ p ∈ S1.regs, p.1 ≠ Reg4.pc := hnoPc1
        replace h1 : Holds f E S1 s1 ι1 := h1
        have hS1it : S1.it = S.it := by
          have go : ∀ (l : List (Reg4 × Nat)) (st : Ty),
              (l.foldl (fun st (r, j) => Fn.writeFresh st r (x0 + j) (2 ^ 32)) st).it = st.it := by
            intro l; induction l with | nil => intro _; rfl | cons p ps ih => intro st; rw [List.foldl_cons, ih]; simp [Fn.writeFresh, Ty.addFacts, Ty.setReg]
          exact go (regs.zipIdx 0) S
        have hnLt : n < 2 ^ 32 := by
          have : regs.length ≤ 16 := Nat.le_trans (List.length_filterMap_le _ _) (by simp)
          omega
        let s2 := if wb && !rl.getLsbD rn.val then s1.setReg rn (s.reg rn + BitVec.ofNat 32 n) else s1
        let S2 := if wb && !rl.getLsbD rn.val then S1.setReg rn (baseE.add (.lit (Int.ofNat n))) else S1
        have hex' : exec prof (.ldm rn rl wb wd) s =
            some ((s2.setPc (s.pc + BitVec.ofNat 32 (Instr.ldm rn rl wb wd).width)).advanceIT) := by
          rw [hExec] <;> simp [beq_false_of_ne hbad.1, halign, hpop, regs, n, s1, s2, hpcvNone]
        have h2 : Holds f E S2 s2 ι1 ∧ (∀ p ∈ S2.regs, p.1 ≠ Reg4.pc) ∧ s2.itState = s.itState ∧ S2.it = S.it := by
          by_cases hwb : (wb && !rl.getLsbD rn.val) = true
          · simp only [S2, s2, hwb, ↓reduceIte]
            have hnewBase : HasInt32 ι1 (s.reg rn + BitVec.ofNat 32 n) (baseE.add (.lit (Int.ofNat n))) := by
              have hbase1 : HasInt32 ι1 (s.reg rn) baseE := by
                have heq := IExpr.eval_congr_vars baseE (fun v hv =>
                  hlow1 v (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (S.maxVar_bound.1 (rn, baseE) (lookup_mem hsn) v hv))
                    (Nat.le_max_right ..)))
                unfold HasInt32 at hbaseHas ⊢; rwa [heq]
              have hlit : HasInt32 ι1 (BitVec.ofNat 32 n) (.lit (Int.ofNat n)) := by
                unfold HasInt32; simp [IExpr.eval_lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt]
              exact hasInt32_add hbase1 hlit
            exact ⟨h1.setReg_expr hbad.1 hnewBase, Ty.setReg_noPc hnoPc1 hbad.1,
              by simp [State.setReg, hbad.1, hit1], hS1it⟩
          · simp only [S2, s2, hwb, Bool.false_eq_true, ↓reduceIte]
            exact ⟨h1, hnoPc1, hit1, hS1it⟩
        exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex' h2.2.1
          (by unfold State.inITBlock; rw [h2.2.2.1]; exact hitWf) h2.1
          (by unfold State.inITBlock; rw [h2.2.2.1, h2.2.2.2]; simpa [State.inITBlock] using hitEq)
          (fun x hx => hlow1 x (Nat.lt_of_lt_of_le hx (Nat.le_max_left ..)))
          (by rw [h2.2.2.2]; exact hstep)
  | stm rn rl wb wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hbad : rn = Reg4.pc ∨ rl.getLsbD 15 = true
    · rcases hbad with rfl | h15
      · simp at hstep
      · simp [h15] at hstep
    have hbad := not_or.1 hbad
    have h15F : rl.getLsbD 15 = false := Bool.eq_false_iff.2 hbad.2
    have hbadB : (rn == Reg4.pc || rl.getLsbD 15) = false := by
      rw [beq_false_of_ne hbad.1, h15F]; rfl
    simp only [hbadB, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hsn : S.reg rn with
    | none => rw [hsn] at hstep; cases hstep
    | some baseE =>
      rw [hsn] at hstep
      let regs := regListIndices rl
      let n := 4 * regs.length
      cases hmemOk : f.memAccessOk S baseE n 4 true with
      | false => simp [regs, n, hmemOk] at hstep
      | true =>
        simp only [regs, n, hmemOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        have hpop : popcount16 rl = regs.length := popcount16_eq_length rl
        have hbaseHas : HasInt32 ι (s.reg rn) baseE := h.regs (rn, baseE) (lookup_mem hsn)
        have ⟨halign, hcanWr⟩ : aligned32 (s.reg rn) 4 ∧ ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canWrite (s.reg rn) n := by
          by_cases hn0 : n = 0
          · rw [hn0] at hmemOk ⊢
            refine ⟨?_, fun j hj => nomatch hj⟩
            unfold Fn.memAccessOk at hmemOk
            rw [Bool.or_eq_true] at hmemOk
            rcases hmemOk with hst | hcap
            · unfold Fn.stackCovers at hst
              cases hsp0 : f.spExpr with
              | none => rw [hsp0] at hst; cases hst
              | some sp0 =>
                rw [hsp0] at hst; simp only [Bool.and_eq_true] at hst
                have hdvd := ent_sound (show ent (f.hypsOf S) (.dvd 4 baseE) = true by simpa using hst.1.1) ι hH
                have hlo := ent_sound hst.1.2 ι hH
                have hhi := ent_sound hst.2 ι hH
                simp only [Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_add, IExpr.eval_lit,
                  decide_eq_true_eq] at hdvd hlo hhi
                obtain ⟨vsp, hvsp, rfl⟩ : ∃ vsp, f.spVar = some vsp ∧ sp0 = .var vsp := by
                  unfold Fn.spExpr at hsp0
                  cases hv : f.spVar with | none => rw [hv] at hsp0; cases hsp0 | some v => rw [hv] at hsp0; cases hsp0; exact ⟨v, rfl, rfl⟩
                have hvspVal : ι vsp = Int.ofNat (E.s0.reg Reg4.sp).toNat := by
                  rw [h.prot vsp (List.mem_append_right _ (List.mem_map.2 ⟨_, lookup_mem hvsp, rfl⟩))]
                  exact entryVal_reg sf.regVarNodup E.ιp E.s0 (lookup_mem hvsp)
                simp only [IExpr.eval_var, hvspVal, Int.ofNat_eq_natCast] at hlo hhi
                have hspB := hpre.2.2.2.2.2; have hspL := (E.s0.reg Reg4.sp).isLt
                have heq := hasInt32_toNat_eq hbaseHas (by omega) (by omega)
                unfold aligned32; omega
            · unfold Fn.capCovers at hcap
              dsimp only at hcap
              have hal : ent (f.hypsOf S) (.dvd 4 baseE) = true := by
                revert hcap; cases ent (f.hypsOf S) (.dvd 4 baseE) <;> simp
              have hdvd := ent_sound hal ι hH
              simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at hdvd
              simp only [hal, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hcap
              obtain ⟨b, hbm, hbok⟩ := hcap
              obtain ⟨_, bc, hkind, _, _, hgrd⟩ := sf.sigF.borrowOk b hbm
              rw [hkind] at hbok; simp only [Bool.and_eq_true] at hbok
              have h1 := ent_sound hbok.1.2 ι hH; have h2 := ent_sound hbok.2 ι hH
              simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit, decide_eq_true_eq] at h1 h2
              have hbv := hpre.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
              unfold capValid32 at hbv; rw [hkind] at hbv
              obtain ⟨hb0, hl0, hsum, _⟩ := hbv (by simp [hgrd, Constr.holds, Constr.eval])
              have hιpB : bc.base.eval ι = bc.base.eval E.ιp := IExpr.eval_congr_vars bc.base (fun v hv => by
                have hvm := sf.sigF.borrowVars b hbm v (by unfold capVars; rw [hkind]; simp [hv])
                rw [h.prot v (List.mem_append_left _ hvm)]; exact entryVal_param (fun u hu => (sf.regVarDisj u hu).1) E.ιp E.s0 hvm)
              have hιpL : bc.len.eval ι = bc.len.eval E.ιp := IExpr.eval_congr_vars bc.len (fun v hv => by
                have hvm := sf.sigF.borrowVars b hbm v (by unfold capVars; rw [hkind]; simp [hv])
                rw [h.prot v (List.mem_append_left _ hvm)]; exact entryVal_param (fun u hu => (sf.regVarDisj u hu).1) E.ιp E.s0 hvm)
              rw [hιpB] at h1 h2; rw [hιpL] at h2
              simp only [Int.ofNat_eq_natCast] at h1 h2
              by_cases htop : baseE.eval ι = 2 ^ 32
              · have := hasInt32_iff.1 hbaseHas
                unfold aligned32; omega
              · have heq := hasInt32_toNat_eq hbaseHas (by omega) (by omega)
                unfold aligned32; omega
          · exact memAccessOk_sound sf he hpre h hbaseHas (by omega) (by omega) hmemOk
        have hok : InstrOk prof ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) (.stm rn rl wb wd) s := by
          unfold InstrOk; rw [hAccessExec]; simp only [hpop]; exact hcanWr
        let m' := storeRegs s.mem (s.reg rn) s regs
        let s1 := s.setMem m'
        let s2 := if wb then s1.setReg rn (s.reg rn + BitVec.ofNat 32 n) else s1
        have hex' : exec prof (.stm rn rl wb wd) s =
            some ((s2.setPc (s.pc + BitVec.ofNat 32 (Instr.stm rn rl wb wd).width)).advanceIT) := by
          have h15' : rl[15] = false := by simpa using h15F
          rw [hExec] <;> simp [hbadB, halign, hpop, regs, n, m', s1, s2, hbad.1, h15']
        let S1 := if f.capCovers S baseE n 4 true then S else S.clearSlots
        have hS1 : Holds f E S1 s1 ι ∧ S1.regs = S.regs ∧ S1.it = S.it := by
          have hfr := storeRegs_frame (s := s) regs (s.reg rn) s.mem h.frame hcanWr
          by_cases hcap : f.capCovers S baseE n 4 true = true
          · simp only [S1, hcap, ↓reduceIte]
            refine ⟨⟨h.live, h.it, h.prot, h.regs, h.facts, h.flags, ?_, hfr⟩, by simp, by simp⟩
            intro p hp
            obtain ⟨hc1, hc2, hc4, hval⟩ := h.slots4 p hp
            refine ⟨hc1, hc2, hc4, ?_⟩
            by_cases hn0 : n = 0
            · have hnil : regs = [] := List.eq_nil_of_length_eq_zero (by simp only [n] at hn0; omega)
              simp [s1, m', hnil, storeRegs]; exact hval
            · obtain ⟨_, ⟨b, hbm, hfp, _⟩, _⟩ := capCovers_sound sf he hpre h hbaseHas (by omega) (by omega) hcap
              have hdisj := cap_write_disj_slot hpre ⟨b, hbm, hfp⟩ hc1 hc2
              have heq := storeRegs_disj (s := s) regs (s.reg rn) s.mem hdisj
              simpa [s1, m', heq] using hval
          · simp only [S1, hcap, Bool.false_eq_true, ↓reduceIte]
            exact ⟨⟨h.live, h.it, h.prot, h.regs, h.facts, h.flags, (fun _ hp => by simp [Ty.clearSlots] at hp), hfr⟩, rfl, rfl⟩
        have hnLt : n < 2 ^ 32 := by
          have : regs.length ≤ 16 := Nat.le_trans (List.length_filterMap_le _ _) (by simp)
          omega
        let S2 := if wb then S1.setReg rn (baseE.add (.lit (Int.ofNat n))) else S1
        have hS2 : Holds f E S2 s2 ι ∧ (∀ p ∈ S2.regs, p.1 ≠ Reg4.pc) ∧ s2.itState = s.itState ∧ S2.it = S.it := by
          obtain hwbF | hwb : wb = false ∨ wb = true := by cases wb <;> simp
          · simp only [S2, s2, hwbF, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hS1.1, by rw [hS1.2.1]; exact hnoPc, rfl, hS1.2.2⟩
          · simp only [S2, s2, hwb, ↓reduceIte]
            have hlit : HasInt32 ι (BitVec.ofNat 32 n) (.lit (Int.ofNat n)) := by
              unfold HasInt32; simp [IExpr.eval_lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt]
            exact ⟨hS1.1.setReg_expr hbad.1 (hasInt32_add hbaseHas hlit),
              Ty.setReg_noPc (by rw [hS1.2.1]; exact hnoPc) hbad.1,
              by simp [State.setReg, State.setMem, hbad.1, s1], hS1.2.2⟩
        exact finish_step_reach sf he hpre hk hd hi hok hpc hw hex' hS2.2.1
          (by unfold State.inITBlock; rw [hS2.2.2.1]; exact hitWf) hS2.1
          (by unfold State.inITBlock; rw [hS2.2.2.1, hS2.2.2.2]; simpa [State.inITBlock] using hitEq)
          (fun _ _ => rfl) (by rw [hS2.2.2.2]; exact hstep)
  | b imm wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    let tgt := (f.pcOf k + 4#32) + BitVec.ofInt 32 imm
    cases hidx : f.indexOfPc tgt with
    | none => rw [hidx] at hstep; cases hstep
    | some k' =>
      rw [hidx] at hstep
      have htgtEq : f.pcOf k' = tgt := by
        unfold Fn.indexOfPc at hidx
        have h1 := List.find?_some hidx
        exact eq_of_beq h1
      have hev : tgt.getLsbD 0 = false := by rw [← htgtEq]; exact pcOf_even sf k'
      have hex' : exec prof (.b imm wd) s = some ((s.setPc tgt).advanceIT) := by
        have hev' : ((f.pcOf k + 4#32) + BitVec.ofInt 32 imm)[0] = false := by simpa [tgt] using hev
        rw [hExec] <;> simp [hpc, tgt, hev']
      rw [advanceIT_state s hitWf] at hex'
      have hst : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s
          { s with pc := tgt, itState := if s.inITBlock then State.itAdvance s.itState else 0#8 } :=
        .exec hd.2 hi (hPureOk (by simpa using hAccessExec)) hex'
      rw [hitEq] at hst
      have h1 := h.setPc_it hnoPc tgt (if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8)
      exact step_to_edge sf he hpre hk hd hst htgtEq.symm h1 (fun _ _ => rfl) hstep
  | bCond cond imm wd =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hIn : ((S.it.toNat &&& 0xF) != 0) = true
    · simp [hIn] at hstep
    have hInF : ((S.it.toNat &&& 0xF) != 0) = false := Bool.eq_false_iff.2 hIn
    simp only [hInF, Bool.false_eq_true, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true] at hstep
    obtain ⟨htakenOk, hfallOk⟩ := hstep
    have hsInF : s.inITBlock = false := by rw [hinIT]; exact hInF
    let tgt := (f.pcOf k + 4#32) + BitVec.ofInt 32 imm
    cases hc : condHolds cond s.flagN s.flagZ s.flagC s.flagV with
    | true =>
      have hSt : Holds f E (match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond true) with
          | some p => S.addFacts [p] | none => S) s ι := by
        cases hfl : S.flags with
        | none => exact h
        | some fl =>
          cases hcf : Fn.condFact (f.hypsOf S) fl cond true with
          | none => simp only [Option.bind_some, hcf]; exact h
          | some φ =>
            simp only [Option.bind_some, hcf]
            have hφ := condFact_sound hH (h.flags fl hfl) hcf hc
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hφ)
      have hHSt := baseFacts_hold sf he rfl hpre hSt
      by_cases hbot : ent (f.hypsOf (match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond true) with
          | some p => S.addFacts [p] | none => S)) .ff = true
      · exfalso; have := ent_sound hbot ι hHSt; simp [Constr.holds, Constr.eval] at this
      · replace htakenOk := ite_true_elim htakenOk (Bool.eq_false_iff.2 fun hb => hbot hb)
        cases hidx : f.indexOfPc tgt with
        | none => rw [hidx] at htakenOk; cases htakenOk
        | some k' =>
          rw [hidx] at htakenOk
          have htgtEq : f.pcOf k' = tgt := by
            unfold Fn.indexOfPc at hidx; have hp := List.find?_some hidx; exact eq_of_beq hp
          have hev : tgt.getLsbD 0 = false := by rw [← htgtEq]; exact pcOf_even sf k'
          have hex' : exec prof (.bCond cond imm wd) s = some (s.setPc tgt) := by
            have hev' : ((f.pcOf k + 4#32) + BitVec.ofInt 32 imm)[0] = false := by simpa [tgt] using hev
            rw [hExec] <;> simp [hsInF, hc, hpc, tgt, hev']
          have hst : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s { s with pc := tgt, itState := s.itState } :=
            .exec hd.2 hi (hPureOk (by simpa using hAccessExec)) hex'
          have hnoPcSt : ∀ p ∈ (match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond true) with
              | some p => S.addFacts [p] | none => S).regs, p.1 ≠ Reg4.pc := by
            cases S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond true) <;> exact hnoPc
          have h1 := hSt.setPc_it hnoPcSt tgt s.itState
          have hitSt : { (match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond true) with
              | some p => S.addFacts [p] | none => S) with it := s.itState } =
              (match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond true) with
              | some p => S.addFacts [p] | none => S) := by
            cases S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond true) <;> simp [Ty.addFacts, h.it]
          rw [hitSt] at h1
          exact step_to_edge sf he hpre hk hd hst htgtEq.symm h1 (fun _ _ => rfl) htakenOk
    | false =>
      have hSf : Holds f E (match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond false) with
          | some p => S.addFacts [p] | none => S) s ι := by
        cases hfl : S.flags with
        | none => exact h
        | some fl =>
          cases hcf : Fn.condFact (f.hypsOf S) fl cond false with
          | none => simp only [Option.bind_some, hcf]; exact h
          | some φ =>
            simp only [Option.bind_some, hcf]
            have hφ := condFact_sound hH (h.flags fl hfl) hcf hc
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hφ)
      have hHSf := baseFacts_hold sf he rfl hpre hSf
      by_cases hbot : ent (f.hypsOf (match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond false) with
          | some p => S.addFacts [p] | none => S)) .ff = true
      · exfalso; have := ent_sound hbot ι hHSf; simp [Constr.holds, Constr.eval] at this
      · replace hfallOk := ite_true_elim hfallOk (Bool.eq_false_iff.2 fun hb => hbot hb)
        have hpcNext : s.pc + BitVec.ofNat 32 (Instr.bCond cond imm wd).width = f.pcOf (k + 1) := by
          rw [hpc]; exact pcOf_step hw
        have hex' : exec prof (.bCond cond imm wd) s = some (s.setPc (f.pcOf (k + 1))) := by
          rw [hExec] <;> simp [hsInF, hc, hpcNext]
        have hst : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s { s with pc := f.pcOf (k + 1), itState := s.itState } :=
          .exec hd.2 hi (hPureOk (by simpa using hAccessExec)) hex'
        have hnoPcSf : ∀ p ∈ (match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond false) with
            | some p => S.addFacts [p] | none => S).regs, p.1 ≠ Reg4.pc := by
          cases S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond false) <;> exact hnoPc
        have h1 := hSf.setPc_it hnoPcSf (f.pcOf (k + 1)) s.itState
        have hitSf : { (match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond false) with
            | some p => S.addFacts [p] | none => S) with it := s.itState } =
            (match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond false) with
            | some p => S.addFacts [p] | none => S) := by
          cases S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond false) <;> simp [Ty.addFacts, h.it]
        rw [hitSf] at h1
        exact step_to_edge sf he hpre hk hd hst rfl h1 (fun _ _ => rfl) hfallOk
  | cbz nz rn imm =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hIn : ((S.it.toNat &&& 0xF) != 0) = true
    · simp [hIn] at hstep
    have hInF : ((S.it.toNat &&& 0xF) != 0) = false := Bool.eq_false_iff.2 hIn
    simp only [hInF, Bool.false_eq_true, ↓reduceIte] at hstep
    obtain ⟨htakenOk, hfallOk⟩ := Bool.and_eq_true_iff.mp hstep
    let tgt := (f.pcOf k + 4#32) + BitVec.ofNat 32 imm
    let eq0Of (e : IExpr) : Constr :=
      let u32 := ent (f.hypsOf S) (.le (.lit 0) e) && ent (f.hypsOf S) (.lt e (.lit (2 ^ 32)))
      if u32 then Constr.eq e (.lit 0) else eqMod32 e (.lit 0)
    have hEqFact : ∀ (e : IExpr), S.reg rn = some e →
        (s.reg rn == 0#32) = true → (eq0Of e).holds ι := fun e hsr h0 => by
      have hz : s.reg rn = 0#32 := eq_of_beq h0
      have hhas : HasInt32 ι (s.reg rn) e := h.regs (rn, e) (lookup_mem hsr)
      dsimp only [eq0Of]
      split
      · rename_i hu
        rw [Bool.and_eq_true] at hu
        have h1 := ent_sound hu.1 ι hH; have h2 := ent_sound hu.2 ι hH
        simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
          decide_eq_true_eq] at h1 h2
        have hlt32 : e.eval ι < 2 ^ 32 := by omega
        have heq := hasInt32_toNat_eq hhas h1 hlt32
        simp only [Constr.holds, Constr.eval, IExpr.eval_lit, decide_eq_true_eq]
        rw [hz] at heq; simp at heq; omega
      · rw [hz, hasInt32_iff] at hhas
        simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_lit, Int.sub_zero, decide_eq_true_eq]
        simpa using hhas.symm
    have hNeFact : ∀ (e : IExpr), S.reg rn = some e →
        (s.reg rn == 0#32) = false → (Constr.not (eq0Of e)).holds ι := fun e hsr hne => by
      have hne' : s.reg rn ≠ 0#32 := fun hz => by rw [hz] at hne; simp at hne
      have hhas : HasInt32 ι (s.reg rn) e := h.regs (rn, e) (lookup_mem hsr)
      dsimp only [eq0Of]
      split
      · rename_i hu
        rw [Bool.and_eq_true] at hu
        have h1 := ent_sound hu.1 ι hH; have h2 := ent_sound hu.2 ι hH
        simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
          decide_eq_true_eq] at h1 h2
        have hlt32 : e.eval ι < 2 ^ 32 := by omega
        have heq := hasInt32_toNat_eq hhas h1 hlt32
        simp only [Constr.holds, Constr.eval, IExpr.eval_lit, Bool.not_eq_true', decide_eq_false_iff_not]
        intro h0; apply hne'; apply BitVec.eq_of_toNat_eq; simp; omega
      · rw [hasInt32_iff] at hhas
        simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_lit, Int.sub_zero,
          Bool.not_eq_true', decide_eq_false_iff_not]
        intro h0; apply hne'; apply BitVec.eq_of_toNat_eq
        have hlt := (s.reg rn).isLt
        have hmod0 : e.eval ι % (2 ^ 32 : Int) = 0 := h0
        rw [hmod0] at hhas
        simp; omega
    let fPair : Option Constr × Option Constr := match S.reg rn with
      | some e =>
        if nz then (some (Constr.not (eq0Of e)), some (eq0Of e)) else (some (eq0Of e), some (Constr.not (eq0Of e)))
      | none => (none, none)
    cases htaken : (if nz then !(s.reg rn == 0#32) else (s.reg rn == 0#32)) with
    | true =>
      have hSt : Holds f E (match fPair.1 with | some p => S.addFacts [p] | none => S) s ι := by
        cases hsr : S.reg rn with
        | none => simp [fPair, hsr]; exact h
        | some e =>
          simp only [fPair, hsr]
          cases nz with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at htaken ⊢
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hEqFact e hsr htaken)
          | true =>
            simp only [↓reduceIte, Bool.not_eq_true'] at htaken ⊢
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hNeFact e hsr htaken)
      have hHSt := baseFacts_hold sf he rfl hpre hSt
      by_cases hbot : ent (f.hypsOf (match fPair.1 with | some p => S.addFacts [p] | none => S)) .ff = true
      · exfalso; have := ent_sound hbot ι hHSt; simp [Constr.holds, Constr.eval] at this
      · replace htakenOk := ite_true_elim htakenOk (Bool.eq_false_iff.2 fun hb => hbot hb)
        cases hidx : f.indexOfPc tgt with
        | none => rw [hidx] at htakenOk; cases htakenOk
        | some k' =>
          rw [hidx] at htakenOk
          have htgtEq : f.pcOf k' = tgt := by
            unfold Fn.indexOfPc at hidx; have hp := List.find?_some hidx; exact eq_of_beq hp
          have hev : tgt.getLsbD 0 = false := by rw [← htgtEq]; exact pcOf_even sf k'
          have hex' : exec prof (.cbz nz rn imm) s = some (s.setPc tgt) := by
            rw [hExec]; have hev2 : tgt[0] = false := by rw [← BitVec.getLsbD_eq_getElem (by decide)]; exact hev
            simp [htaken, hpc, tgt, hev, hev2]
          have hst : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s { s with pc := tgt, itState := s.itState } :=
            .exec hd.2 hi (hPureOk (by simpa using hAccessExec)) hex'
          have hnoPcSt : ∀ p ∈ (match fPair.1 with | some p => S.addFacts [p] | none => S).regs, p.1 ≠ Reg4.pc := by
            cases fPair.1 <;> exact hnoPc
          have h1 := hSt.setPc_it hnoPcSt tgt s.itState
          have hitSt : { (match fPair.1 with | some p => S.addFacts [p] | none => S) with it := s.itState } =
              (match fPair.1 with | some p => S.addFacts [p] | none => S) := by
            cases fPair.1 <;> simp [Ty.addFacts, h.it]
          rw [hitSt] at h1
          exact step_to_edge sf he hpre hk hd hst htgtEq.symm h1 (fun _ _ => rfl) htakenOk
    | false =>
      have hSf : Holds f E (match fPair.2 with | some p => S.addFacts [p] | none => S) s ι := by
        cases hsr : S.reg rn with
        | none => simp [fPair, hsr]; exact h
        | some e =>
          simp only [fPair, hsr]
          cases nz with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at htaken ⊢
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hNeFact e hsr htaken)
          | true =>
            simp only [↓reduceIte, Bool.not_eq_false'] at htaken ⊢
            exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hEqFact e hsr htaken)
      have hHSf := baseFacts_hold sf he rfl hpre hSf
      by_cases hbot : ent (f.hypsOf (match fPair.2 with | some p => S.addFacts [p] | none => S)) .ff = true
      · exfalso; have := ent_sound hbot ι hHSf; simp [Constr.holds, Constr.eval] at this
      · replace hfallOk := ite_true_elim hfallOk (Bool.eq_false_iff.2 fun hb => hbot hb)
        have hpcNext : s.pc + BitVec.ofNat 32 (Instr.cbz nz rn imm).width = f.pcOf (k + 1) := by
          rw [hpc]; exact pcOf_step hw
        have hex' : exec prof (.cbz nz rn imm) s = some (s.setPc (f.pcOf (k + 1))) := by
          rw [hExec] <;> simp [htaken, hpcNext]
        have hst : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s { s with pc := f.pcOf (k + 1), itState := s.itState } :=
          .exec hd.2 hi (hPureOk (by simpa using hAccessExec)) hex'
        have hnoPcSf : ∀ p ∈ (match fPair.2 with | some p => S.addFacts [p] | none => S).regs, p.1 ≠ Reg4.pc := by
          cases fPair.2 <;> exact hnoPc
        have h1 := hSf.setPc_it hnoPcSf (f.pcOf (k + 1)) s.itState
        have hitSf : { (match fPair.2 with | some p => S.addFacts [p] | none => S) with it := s.itState } =
            (match fPair.2 with | some p => S.addFacts [p] | none => S) := by
          cases fPair.2 <;> simp [Ty.addFacts, h.it]
        rw [hitSf] at h1
        exact step_to_edge sf he hpre hk hd hst rfl h1 (fun _ _ => rfl) hfallOk
  | bl imm =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    let tgt := (f.pcOf k + 4#32) + BitVec.ofInt 32 imm
    cases hlu : f.callees.lookup tgt with
    | none => rw [hlu] at hstep; cases hstep
    | some σg =>
      rw [hlu] at hstep; dsimp only at hstep
      cases happ : f.applyCall S σg (if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8) with
      | none => rw [happ] at hstep; cases hstep
      | some S' =>
        rw [happ] at hstep; dsimp only at hstep
        have hmemC := lookup_mem hlu
        have htgtEven : tgt.getLsbD 0 = false := (sf.calleesOk (tgt, σg) hmemC).1
        have hpc4 : s.pc + 4#32 = f.pcOf (k + 1) := by
          rw [hpc]; exact pcOf_step (by simpa [Instr.width] using hw)
        let s1 := (((s.setReg Reg4.lr ((s.pc + 4#32) ||| 1#32)).setPc tgt).advanceIT)
        have hex' : exec prof (.bl imm) s = some s1 := by
          rw [hExec] <;> simp only [hpc, ← show tgt = (f.pcOf k + 4#32) + BitVec.ofInt 32 imm from rfl,
            htgtEven, Bool.false_eq_true, ↓reduceIte, s1]
        have hitWf1 : !(s.setReg Reg4.lr ((s.pc + 4#32) ||| 1#32)).inITBlock →
            (s.setReg Reg4.lr ((s.pc + 4#32) ||| 1#32)).itState = 0#8 := by
          have hm : (s.setReg Reg4.lr ((s.pc + 4#32) ||| 1#32)).itState = s.itState := by simp [State.setReg]
          unfold State.inITBlock; rw [hm]; exact hitWf
        have hs1Eq : s1 = { s.setReg Reg4.lr ((f.pcOf (k + 1)) ||| 1#32) with
            pc := tgt, itState := if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8 } := by
          dsimp only [s1]
          rw [advanceIT_state _ hitWf1, hpc4]
          congr 1
          all_goals
            have hm : (s.setReg Reg4.lr ((f.pcOf (k + 1)) ||| 1#32)).itState = s.itState := by simp [State.setReg]
            unfold State.inITBlock; rw [hm]; simpa [State.inITBlock] using hitEq
        have hst : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s s1 :=
          .exec hd.2 hi (hPureOk (by simpa using hAccessExec)) hex'
        exact applyCall_sound sf he hpre hprot hcall hk hmemC hd hst h
          (by rw [hs1Eq])
          (by rw [hs1Eq]; simp [State.reg, State.setReg])
          (by rw [hs1Eq])
          (by rw [hs1Eq]; exact h.live)
          (by rw [hs1Eq]; simp [State.setReg])
          (fun r hlr hpcR => by rw [hs1Eq]; simp [State.reg, State.setReg, hlr, hpcR])
          happ hstep
  | blx rm =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    cases hsm : S.reg rm with
    | none => rw [hsm] at hstep; cases hstep
    | some re =>
      rw [hsm] at hstep; dsimp only at hstep
      cases hfind : f.callees.find? (fun p => ent (f.hypsOf S) (eqMod32 re (.lit (Int.ofNat (p.1.toNat + 1))))) with
      | none => rw [hfind] at hstep; cases hstep
      | some cal =>
        rcases cal with ⟨tgt, σg⟩
        rw [hfind] at hstep; dsimp only at hstep
        cases happ : f.applyCall S σg (if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8) with
        | none => rw [happ] at hstep; cases hstep
        | some S' =>
          rw [happ] at hstep; dsimp only at hstep
          have hmemC := List.mem_of_find?_eq_some hfind
          have hentEq : ent (f.hypsOf S) (eqMod32 re (.lit (Int.ofNat (tgt.toNat + 1)))) = true := by
            have h1 := List.find?_some hfind; exact h1
          have ⟨htgtEven, htgtLt, _⟩ := sf.calleesOk (tgt, σg) hmemC
          dsimp only at htgtEven htgtLt
          have hrmEq : s.reg rm = BitVec.ofNat 32 (tgt.toNat + 1) := by
            have hhas := h.regs (rm, re) (lookup_mem hsm)
            have hmod := hasInt32_of_eqMod32 hhas (ent_sound hentEq ι hH)
            rw [hasInt32_iff] at hmod
            simp only [IExpr.eval_lit, Int.ofNat_eq_natCast] at hmod
            have hrLt := (s.reg rm).isLt
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tgt.toNat + 1 < 2 ^ 32)]
            omega
          have htgtMod2 : tgt.toNat % 2 = 0 := by
            rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero] at htgtEven
            have : tgt.toNat % 2 ≠ 1 := by simpa using htgtEven
            omega
          have hlsb1 : (s.reg rm).getLsbD 0 = true := by
            rw [hrmEq, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
              Nat.testBit_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tgt.toNat + 1 < 2 ^ 32 by omega)]
            simp; omega
          have hmaskTgt : s.reg rm &&& 0xFFFFFFFE#32 = tgt := by
            rw [hrmEq]
            have hor : BitVec.ofNat 32 (tgt.toNat + 1) = tgt ||| 1#32 := by
              have hnat : ∀ q : Nat, (2 * q) ||| 1 = 2 * q + 1 := fun q => by
                apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_or]
                cases j with
                | zero => simp [Nat.testBit_zero]
                | succ m =>
                  rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
                  have h10 : (1 : Nat) / 2 = 0 := rfl
                  rw [h10, Nat.zero_testBit, Bool.or_false]; congr 1; omega
              apply BitVec.eq_of_toNat_eq
              have hq : tgt.toNat = 2 * (tgt.toNat / 2) := by omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_or,
                show (1#32 : Word32).toNat = 1 from rfl, hq, hnat, ← hq]
            rw [hor]
            apply BitVec.eq_of_getLsbD_eq
            intro j hj
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
            cases j with
            | zero => simpa using htgtEven.symm
            | succ m =>
              have h1 : (1#32 : Word32).getLsbD (m + 1) = false := by
                rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_eq_testBit_toNat]; simp [Nat.testBit_succ]
              have h2 : (0xFFFFFFFE#32 : Word32).getLsbD (m + 1) = true := by
                have hdec : ∀ (n : Fin 31), (0xFFFFFFFE#32 : Word32).getLsbD (n.val + 1) = true := by decide
                exact hdec ⟨m, by omega⟩
              simp [h1, h2]
          have hpc2 : s.pc + 2#32 = f.pcOf (k + 1) := by
            rw [hpc]; exact pcOf_step (by simpa [Instr.width] using hw)
          let s1 := (((s.setReg Reg4.lr ((s.pc + 2#32) ||| 1#32)).setPc tgt).advanceIT)
          have hex' : exec prof (.blx rm) s = some s1 := by
            rw [hExec] <;> simp [hlsb1, hmaskTgt, s1]
          have hitWf1 : !(s.setReg Reg4.lr ((s.pc + 2#32) ||| 1#32)).inITBlock →
              (s.setReg Reg4.lr ((s.pc + 2#32) ||| 1#32)).itState = 0#8 := by
            have hm : (s.setReg Reg4.lr ((s.pc + 2#32) ||| 1#32)).itState = s.itState := by simp [State.setReg]
            unfold State.inITBlock; rw [hm]; exact hitWf
          have hs1Eq : s1 = { s.setReg Reg4.lr ((f.pcOf (k + 1)) ||| 1#32) with
              pc := tgt, itState := if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8 } := by
            dsimp only [s1]
            rw [advanceIT_state _ hitWf1, hpc2]
            congr 1
            all_goals
              have hm : (s.setReg Reg4.lr ((f.pcOf (k + 1)) ||| 1#32)).itState = s.itState := by simp [State.setReg]
              unfold State.inITBlock; rw [hm]; simpa [State.inITBlock] using hitEq
          have hst : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s s1 :=
            .exec hd.2 hi (hPureOk (by simpa using hAccessExec)) hex'
          exact applyCall_sound sf he hpre hprot hcall hk hmemC hd hst h
            (by rw [hs1Eq])
            (by rw [hs1Eq]; simp [State.reg, State.setReg])
            (by rw [hs1Eq])
            (by rw [hs1Eq]; exact h.live)
            (by rw [hs1Eq]; simp [State.setReg])
            (fun r hlr hpcR => by rw [hs1Eq]; simp [State.reg, State.setReg, hlr, hpcR])
            happ hstep
  | bx rm =>
    unfold Fn.stepBody at hstep; dsimp only at hstep
    by_cases hnextIt : (if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8) = 0#8
    · simp only [hnextIt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hsm : S.reg rm with
      | none => rw [hsm] at hstep; cases hstep
      | some re =>
      cases hlrE : f.lrExpr with
      | none => rw [hsm, hlrE] at hstep; cases hstep
      | some lr0 =>
        rw [hsm, hlrE] at hstep
        simp only [Bool.and_eq_true] at hstep
        obtain ⟨heqLr, hretOk⟩ := hstep
        have hhas := h.regs (rm, re) (lookup_mem hsm)
        have hmod := hasInt32_of_eqMod32 hhas (ent_sound heqLr ι hH)
        obtain ⟨vlr, hvlr, rfl⟩ : ∃ vlr, f.lrVar = some vlr ∧ lr0 = .var vlr := by
          unfold Fn.lrExpr at hlrE
          cases hl : f.lrVar with
          | none => rw [hl] at hlrE; cases hlrE
          | some v => rw [hl] at hlrE; cases hlrE; exact ⟨v, rfl, rfl⟩
        have hlrVal : ι vlr = Int.ofNat (E.s0.reg Reg4.lr).toNat := by
          have hm := lookup_mem hvlr
          rw [h.prot vlr (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
          exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
        have hrmEqLr : s.reg rm = E.s0.reg Reg4.lr := by
          rw [hasInt32_iff] at hmod
          simp only [IExpr.eval_var, hlrVal, Int.ofNat_eq_natCast] at hmod
          have hrLt := (s.reg rm).isLt; have hlLt := (E.s0.reg Reg4.lr).isLt
          apply BitVec.eq_of_toNat_eq; omega
        have hbx : bxWritePC (s.reg rm) = some (returnPc (E.s0.reg Reg4.lr)) := by
          rw [hrmEqLr]; unfold bxWritePC returnPc
          have hlt := he.lrNotExc; have hth := he.lrThumb
          simp [show ¬ ((E.s0.reg Reg4.lr).toNat ≥ 0xF0000000) by omega, hth]
        have hex' : exec prof (.bx rm) s = some ((s.setPc (returnPc (E.s0.reg Reg4.lr))).advanceIT) := by
          rw [hExec] <;> simp [hbx]
        rw [advanceIT_state s hitWf, hitEq, hnextIt] at hex'
        have hst : Step prof c ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) s
            { s with pc := returnPc (E.s0.reg Reg4.lr), itState := 0#8 } :=
          .exec hd.2 hi (hPureOk (by simpa using hAccessExec)) hex'
        have h1 := h.setPc_it hnoPc (returnPc (E.s0.reg Reg4.lr)) 0#8
        exact step_to_ret sf he hpre hd hst rfl rfl h1 hretOk
    · have hne : ((if (S.it.toNat &&& 0xF) != 0 then State.itAdvance S.it else 0#8) != 0#8) = true :=
        bne_iff_ne.2 hnextIt
      simp only [hne, ↓reduceIte] at hstep; cases hstep
  | fpUnsupported _ | sysUnsupported _ _ =>
    unfold Fn.stepBody at hstep; simp at hstep

set_option maxHeartbeats 2000000 in
/-- Point-level soundness for `Fn.instrOk`: handles both normal instructions and IT-block
    taken / skipped execution paths. -/
theorem point_sound {prof : Profile} {c : Code} {f : Fn} {D : Dom32}
    (sf : StructFacts f) (hD : Shared.Dom.sub [(f.entry, f.byteSize)] D)
    (hck : ∀ k < f.size, f.instrOk prof c k = true)
    {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 : State}
    (he : Entry D f.entry s0) (hcall : f.CalleesOk prof c D T)
    (hpre : Sig32.Pre f.sig T ιp F s0)
    (hprot : Protected c ((Sig32.spec f.sig T).perm (ιp, F) s0))
    (hitTypes : ∀ p ∈ f.types, (p.2.it.toNat &&& 0xF) = 0 → p.2.it = 0#8)
    (a : Nat × Val) (s : State) (hat : At f ⟨T, ιp, F, s0⟩ a s) :
    Reach prof c ((Sig32.spec f.sig T).perm (ιp, F) s0) D
      (PointPost f ⟨T, ιp, F, s0⟩ D a) s := by
  obtain ⟨k, ι⟩ := a
  obtain ⟨hk, hpc, S, hS, h⟩ := hat
  dsimp only at hk hpc hS h
  have hd : InD D s := ⟨by rw [hpc]; exact hD _ (pcOf_mem sf hk), h.live⟩
  have hnoPc : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc := sf.tysNoPc (k, S) (lookup_mem hS)
  have hitWf : !s.inITBlock → s.itState = 0#8 := fun hnot => by
    unfold State.inITBlock at hnot
    have h0 : (S.it.toNat &&& 0xF) = 0 := by
      rw [h.it] at hnot
      have : (S.it.toNat &&& 0xF != 0) = false := by simpa using hnot
      simpa using this
    rw [h.it]
    exact hitTypes (k, S) (lookup_mem hS) h0
  have hi0 := hck k hk
  unfold Fn.instrOk at hi0
  rw [hS] at hi0
  cases hi : c.instr (f.pcOf k) with
  | none => rw [hi] at hi0; cases hi0
  | some i =>
    rw [hi] at hi0
    have hi' : c.instr s.pc = some i := by rw [hpc]; exact hi
    cases hprof : prof.allowsFeature i.feature with
    | false => simp [hprof] at hi0
    | true =>
      simp only [hprof, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hi0
      by_cases hw : f.offOf (k + 1) = f.offOf k + i.width
      · simp only [hw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hi0
        have hinIT : s.inITBlock = ((S.it.toNat &&& 0xF) != 0) := by
          unfold State.inITBlock; rw [h.it]
        have hcond_false : ∀ (b x : Bool), (if b = true then false else x) = true → b = false ∧ x = true := by
          intro b x; cases b <;> simp
        obtain ⟨hillF, hi0⟩ := hcond_false _ _ hi0
        have hill : itIllegal i s = false := by
          have hitS := h.it
          unfold itIllegal State.lastInITBlock
          rw [hinIT, hitS]
          cases i <;> try simpa [bne] using hillF
          all_goals (split at hillF <;> simp_all [bne, Instr.isBranch])
        by_cases hIn : ((S.it.toNat &&& 0xF) != 0) = true
        · -- Inside IT block: split on `condHolds s.currentCond ...`!
          simp only [hIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hi0
          obtain ⟨htakenOk, hskipOk⟩ := hi0
          have hsIn : s.inITBlock = true := by rw [hinIT]; exact hIn
          have hH := baseFacts_hold sf he rfl hpre h
          let cond : Cond := BitVec.ofNat 4 (S.it.toNat >>> 4)
          have hcurCond : s.currentCond = cond := by
            unfold State.currentCond; rw [hsIn, h.it]; rfl
          cases hch : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV with
          | true =>
            -- Taken IT instruction: add `takenFact` to S and call `stepExecuted_sound`
            have hc : condHolds cond s.flagN s.flagZ s.flagC s.flagV = true := by rw [← hcurCond]; exact hch
            let St := match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond true) with
              | some p => S.addFacts [p] | none => S
            have hSt : Holds f ⟨T, ιp, F, s0⟩ St s ι := by
              dsimp only [St]
              cases hfl : S.flags with
              | none => exact h
              | some fl =>
                cases hcf : Fn.condFact (f.hypsOf S) fl cond true with
                | none => simp only [Option.bind_some, hcf]; exact h
                | some φ =>
                  simp only [Option.bind_some, hcf]
                  have hφ := condFact_sound hH (h.flags fl hfl) hcf hc
                  exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hφ)
            rcases htakenOk with hbot | hstOk
            · exfalso
              have hHSt := baseFacts_hold sf he rfl hpre hSt
              have := ent_sound hbot ι hHSt; simp [Constr.holds, Constr.eval] at this
            · have hnoPcSt : ∀ p ∈ St.regs, p.1 ≠ Reg4.pc := by
                dsimp only [St]; cases S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond true) <;> exact hnoPc
              exact stepExecuted_sound sf he hpre hprot hcall hk hpc hd hi' hprof hw hill
                (fun _ => hch) hnoPcSt hitWf hSt hstOk
          | false =>
            -- Skipped IT instruction: `exec` does nothing except advance PC and advance IT!
            have hc : condHolds cond s.flagN s.flagZ s.flagC s.flagV = false := by rw [← hcurCond]; exact hch
            let Ss := match S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond false) with
              | some p => S.addFacts [p] | none => S
            have hSs : Holds f ⟨T, ιp, F, s0⟩ Ss s ι := by
              dsimp only [Ss]
              cases hfl : S.flags with
              | none => exact h
              | some fl =>
                cases hcf : Fn.condFact (f.hypsOf S) fl cond false with
                | none => simp only [Option.bind_some, hcf]; exact h
                | some φ =>
                  simp only [Option.bind_some, hcf]
                  have hφ := condFact_sound hH (h.flags fl hfl) hcf hc
                  exact h.withFacts (fun p hp => by simp at hp; subst hp; exact hφ)
            rcases hskipOk with hbot | hedgeOk
            · exfalso
              have hHSs := baseFacts_hold sf he rfl hpre hSs
              have := ent_sound hbot ι hHSs; simp [Constr.holds, Constr.eval] at this
            · have hokSkip : InstrOk prof ((Sig32.spec f.sig T).perm (ιp, F) s0) i s := by
                unfold InstrOk access
                simp [hprof, hsIn, hch]
                cases i <;> try simp_all [itIllegal, State.lastInITBlock, Instr.isBranch]
                case movReg =>
                  split at hill <;> simp_all [itIllegal, State.lastInITBlock, Instr.isBranch]
                  rw [if_neg (fun hc => hc.2 (hill hc.1))]; trivial
                all_goals (rw [if_neg (fun hc => hc.2 (hill hc.1))]; trivial)
              have hpcNext : s.pc + BitVec.ofNat 32 i.width = f.pcOf (k + 1) := by
                rw [hpc]; exact pcOf_step hw
              have hexSkip : exec prof i s = some { s with pc := f.pcOf (k + 1), itState := State.itAdvance S.it } := by
                unfold exec
                simp only [hprof, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hill, hsIn, hch,
                  Bool.not_false, Bool.and_self]
                unfold State.advanceIT State.setPc State.inITBlock
                rw [hpcNext, h.it]; simp [hIn]
              have hst : Step prof c ((Sig32.spec f.sig T).perm (ιp, F) s0) s
                  { s with pc := f.pcOf (k + 1), itState := State.itAdvance S.it } :=
                .exec hd.2 hi' hokSkip hexSkip
              have hnoPcSs : ∀ p ∈ Ss.regs, p.1 ≠ Reg4.pc := by
                dsimp only [Ss]; cases S.flags.bind (fun fl => Fn.condFact (f.hypsOf S) fl cond false) <;> exact hnoPc
              exact step_to_edge sf he hpre hk hd hst rfl (hSs.setPc_it hnoPcSs _ _) (fun _ _ => rfl) hedgeOk
        · -- Not in IT block: call `stepExecuted_sound` directly!
          have hInF : ((S.it.toNat &&& 0xF) != 0) = false := Bool.eq_false_iff.2 hIn
          simp only [hInF, Bool.not_false, ↓reduceIte] at hi0
          exact stepExecuted_sound sf he hpre hprot hcall hk hpc hd hi' hprof hw hill
            (fun hInS => by rw [hinIT, hInF] at hInS; cases hInS) hnoPc hitWf h hi0
      · have hne : (f.offOf (k + 1) != f.offOf k + i.width) = true := bne_iff_ne.2 hw
        simp [hne] at hi0

/-! ## Top-level soundness theorems (`Fn.check_sound*` and `Prog.check_sound`) -/

private theorem itTypesWf_spec {f : Fn} (h : f.itTypesWf = true) :
    ∀ p ∈ f.types, (p.2.it.toNat &&& 0xF) = 0 → p.2.it = 0#8 := by
  unfold Fn.itTypesWf at h
  rw [List.all_eq_true] at h
  intro p hp h0
  have h1 := h p hp
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
  exact h1.resolve_left (fun hc => hc h0)

/-- **Soundness of the ARMv7E-M checker**, with callees (`MeetsF`). -/
theorem Fn.check_soundIn {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32) {D : Dom32}
    (hD : Shared.Dom.sub [(f.entry, f.byteSize)] D)
    (hcall : f.CalleesOk prof c D T)
    (h : f.check prof c = true) :
    MeetsF prof c D f.entry T f.sig := by
  unfold Fn.check at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hst, hentry⟩, hinstr⟩ := h
  have sf := structOk_spec hst
  intro ⟨ιp, F⟩ s0 he hpre hprot
  cases hty0 : f.tyAt 0 with
  | none => rw [hty0] at hentry; cases hentry
  | some S0 =>
    rw [hty0] at hentry
    have hpre' : Sig32.Pre f.sig T ιp F s0 := hpre
    have h0 := entryTy_holds sf he hpre'
    have h1 := sub_sound (E := ⟨T, ιp, F, s0⟩) sf he hpre' h0 hentry
    have hk0 : 0 < f.size := by have := sf.offsetsLen; unfold Fn.size; omega
    have hpc0 : s0.pc = f.pcOf 0 := by
      unfold Fn.pcOf Fn.offOf
      cases hoff : f.offsets with
      | nil => have := sf.offsetsHead; rw [hoff] at this; cases this
      | cons a _ =>
        have hh := sf.offsetsHead; rw [hoff] at hh; cases hh
        simp [he.pc]
    have hat : At f ⟨T, ιp, F, s0⟩ (0, IExpr.upd (entryVal f ιp s0) (f.inferSubst f.entryTy S0)) s0 :=
      ⟨hk0, hpc0, S0, hty0, h1⟩
    exact Core.Reach.points f.rk (fun a s => At f ⟨T, ιp, F, s0⟩ a s)
      (point_sound sf hD hinstr he hcall hpre hprot (itTypesWf_spec sf.itWf))
      _ s0 hat

/-- **Soundness of the ARMv7E-M checker** for a leaf function (no callees), with memory frame (`MeetsF`). -/
theorem Fn.check_soundF {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32)
    (h : f.check prof c = true)
    (hn : f.callees = [] := by rfl) :
    MeetsF prof c [(f.entry, f.byteSize)] f.entry T f.sig :=
  f.check_soundIn c T (fun _ hm => hm) (fun _ hp => by rw [hn] at hp; cases hp) h

/-- **Soundness of the ARMv7E-M checker** for a leaf function (`Meets`). -/
theorem Fn.check_sound {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32)
    (h : f.check prof c = true)
    (hn : f.callees = [] := by rfl) :
    Meets prof c [(f.entry, f.byteSize)] f.entry T f.sig :=
  (f.check_soundF c T h hn).meets

/-- **Hardware adequacy corollary**: a checked function running on actual loaded RAM bytes
    (mixed-width 16-bit/32-bit Thumb-2 halfwords) terminates cleanly and meets its signature. -/
theorem Fn.check_sound_hw {prof : Profile} (f : Fn) (c : Code) (T : TokEnv32) {D : Dom32}
    (hD : Shared.Dom.sub [(f.entry, f.byteSize)] D)
    (hcall : f.CalleesOk prof c D T)
    (h : f.check prof c = true)
    {ιp : Val} {F : TokFp32} {s0 : State}
    (he : Entry D f.entry s0) (hpre : Sig32.Pre f.sig T ιp F s0)
    (hload : c.Loaded s0.mem)
    (hprot : Protected c ((Sig32.spec f.sig T).perm (ιp, F) s0)) :
    (∀ t, HwRun prof D s0 t → InD D t →
      (∃ t', HwStep prof t t') ∧
        ∀ t', HwStep prof t t' → Step prof c ((Sig32.spec f.sig T).perm (ιp, F) s0) t t') ∧
    (∀ t, HwRun prof D s0 t → ¬ InD D t → (Sig32.spec f.sig T).Done (ιp, F) s0 t) ∧
    (¬ ∃ seq : Nat → State, seq 0 = s0 ∧ ∀ n, InD D (seq n) ∧ HwStep prof (seq n) (seq (n + 1))) :=
  VerifiedImg.hw (f.check_soundIn c T hD hcall h).meets (a := (ιp, F)) he hpre hprot hload

/-! ## Multi-function program soundness (`Prog.check_sound`) -/

def Lib.Ok (prof : Profile) (c : Code) (T : TokEnv32) (L : Lib) : Prop :=
  ∀ e σ Dg, L.lookup e = some (σ, Dg) → MeetsF prof c Dg e T σ

private theorem apartFrom_spec {f : Fn} {Dg : Dom32} (h : f.apartFrom Dg = true) :
    ∀ a, Shared.Dom.mem [(f.entry, f.byteSize)] a → ¬ Dg.mem a := by
  unfold Fn.apartFrom at h
  rw [List.all_eq_true] at h
  intro a ha hDg
  simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at ha
  rw [Shared.Dom.mem, List.any_eq_true] at hDg
  obtain ⟨r, hr, har⟩ := hDg
  simp only [decide_eq_true_eq] at har
  have hap := of_decide_eq_true (h r hr)
  have h1 : (a - f.entry).toNat < f.byteSize := ha
  have h2 : (a - r.1).toNat < r.2 := har
  -- Disjoint modular intervals [f.entry, f.entry + f.byteSize) and [r.1, r.1 + r.2)
  have hsum1 : (r.1 - f.entry).toNat + (f.entry - r.1).toNat = 2 ^ 32 ∨ r.1 = f.entry := by
    by_cases heq : r.1 = f.entry
    · exact .inr heq
    · left
      have hne : r.1.toNat ≠ f.entry.toNat := fun h' => heq (BitVec.eq_of_toNat_eq h')
      have hr := r.1.isLt; have hf := f.entry.isLt
      simp only [BitVec.toNat_sub]; omega
  have htri : (a - f.entry).toNat = ((r.1 - f.entry).toNat + (a - r.1).toNat) % 2 ^ 32 := by
    have : a - f.entry = (r.1 - f.entry) + (a - r.1) := by bv_omega
    rw [this, BitVec.toNat_add]
  rcases hsum1 with hsum | heq
  · omega
  · rw [heq] at hap; simp at hap; omega

private theorem domIn_sub_self (f : Fn) (L : Lib) :
    Shared.Dom.sub [(f.entry, f.byteSize)] (f.domIn L) := by
  intro a ha
  unfold Fn.domIn
  unfold Shared.Dom.mem at ha ⊢
  simp only [List.any_cons, List.any_nil, Bool.or_false] at ha ⊢
  rw [Bool.or_eq_true]; exact .inl ha

private theorem domIn_sub_callee {f : Fn} {L : Lib} {p : Addr32 × Typed.Sig} {σ : Typed.Sig} {Dg : Dom32}
    (hp : p ∈ f.callees) (hlu : L.lookup p.1 = some (σ, Dg)) :
    Shared.Dom.sub Dg (f.domIn L) := by
  intro a ha
  unfold Fn.domIn
  unfold Shared.Dom.mem at ha ⊢
  rw [List.any_cons, Bool.or_eq_true]
  right
  rw [List.any_eq_true] at ha ⊢
  obtain ⟨r, hr, har⟩ := ha
  refine ⟨r, List.mem_flatMap.2 ⟨p, hp, ?_⟩, har⟩
  rw [hlu]; exact hr

theorem Prog.check_sound {prof : Profile} {c : Code} {T : TokEnv32} {L : Lib}
    (fs : List Fn) (hL : Lib.Ok prof c T L)
    (h : Prog.check prof c L fs = true) :
    Lib.Ok prof c T (Prog.lib L fs) := by
  induction fs generalizing L with
  | nil => exact hL
  | cons f rest ih =>
    unfold Prog.check at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hfc, hcalls⟩, hrest⟩ := h
    have hcalOk : f.CalleesOk prof c (f.domIn L) T := by
      intro p hp
      unfold Fn.callsOk at hcalls
      rw [List.all_eq_true] at hcalls
      have hc := hcalls p hp
      cases hlu : L.lookup p.1 with
      | none => rw [hlu] at hc; cases hc
      | some sg =>
        rcases sg with ⟨σ, Dg⟩
        rw [hlu] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hσ, hap⟩ := hc
        subst hσ
        exact ⟨Dg, domIn_sub_callee hp hlu, apartFrom_spec hap, hL p.1 p.2 Dg hlu⟩
    have hfMeets : MeetsF prof c (f.domIn L) f.entry T f.sig :=
      f.check_soundIn c T (domIn_sub_self f L) hcalOk hfc
    have hL' : Lib.Ok prof c T ((f.entry, f.sig, f.domIn L) :: L) := by
      intro e σ Dg hlu
      simp only [List.lookup] at hlu
      cases heq : (e == f.entry) with
      | true =>
        rw [heq] at hlu; cases hlu
        have : e = f.entry := eq_of_beq heq
        subst this; exact hfMeets
      | false =>
        rw [heq] at hlu
        exact hL e σ Dg hlu
    exact ih hL' hrest

theorem Prog.meets_of_mem {prof : Profile} {c : Code} {T : TokEnv32} {L : Lib}
    {fs : List Fn} (hL : Lib.Ok prof c T L)
    (h : Prog.check prof c L fs = true)
    {e : Addr32} {σ : Typed.Sig} {Dg : Dom32}
    (hlu : (Prog.lib L fs).lookup e = some (σ, Dg)) :
    MeetsF prof c Dg e T σ :=
  Prog.check_sound fs hL h e σ Dg hlu

end NoCompiler.Armv7em
