import NoCompiler.Shared.BV
import NoCompiler.Armv7em.Lower.Shift

namespace NoCompiler.Armv7em.Lower
open NoCompiler.Shared

def assignWords : State → List Reg4 → List Word32 → State
  | s, r :: rs, v :: vs => assignWords (s.setReg r v) rs vs
  | s, _, _ => s

private theorem view_assignWords (s : State) (rs : List Reg4) (vs : List Word32) (temp : Word32)
    (hn : Reg4.pc ∉ rs) :
    ((view s).setReg none temp).setRegs (rs.map some) vs =
      (view (assignWords s rs vs)).setReg none temp := by
  induction rs generalizing s vs with
  | nil => cases vs <;> rfl
  | cons r rs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      obtain ⟨hr, hs⟩ : Reg4.pc ≠ r ∧ Reg4.pc ∉ rs := by simpa using hn
      simp only [List.map_cons, MState.setRegs, assignWords]
      have heq : ((view s).setReg none temp).setReg (some r) v =
          (view (s.setReg r v)).setReg none temp := by
        simp [view, MState.setReg, State.setReg, hr.symm]
        funext r'
        cases r' <;> simp
      rw [heq]
      exact ih _ _ hs

private theorem assignWords_pc (s : State) (rs : List Reg4) (vs : List Word32)
    (hn : Reg4.pc ∉ rs) : (assignWords s rs vs).pc = s.pc := by
  induction rs generalizing s vs with
  | nil => rfl
  | cons r rs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      obtain ⟨hr, hs⟩ : Reg4.pc ≠ r ∧ Reg4.pc ∉ rs := by simpa using hn
      change (assignWords (s.setReg r v) rs vs).pc = s.pc
      rw [ih _ _ hs]
      simp [State.setReg, hr.symm]

private theorem assignWords_aux (s : State) (rs : List Reg4) (vs : List Word32)
    (hn : Reg4.pc ∉ rs) :
    (view (assignWords s rs vs)).aux = (view s).aux := by
  induction rs generalizing s vs with
  | nil => rfl
  | cons r rs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      obtain ⟨hr, hs⟩ : Reg4.pc ≠ r ∧ Reg4.pc ∉ rs := by simpa using hn
      change (view (assignWords (s.setReg r v) rs vs)).aux = (view s).aux
      rw [ih _ _ hs]
      simp [State.setReg, view, hr.symm]

private def installFlags (s : State) (flags : Flags) : State :=
  { s with flagN := flags.n, flagZ := flags.z, flagC := flags.c, flagV := flags.v, flagQ := flags.q }

private def source (r : Reg4) : Reg := if r = Reg4.pc then none else some r

private theorem source_value (s : State) (r : Reg4) :
    ((view s).setReg none (s.pc + 4#32)).reg (source r) = s.reg r := by
  by_cases h : r = Reg4.pc <;> simp [source, view, MState.setReg, State.reg, h]

private def dataWriteWith (bad : Bool) (dst src : List Reg4) (operation : Opaque)
    (width : Nat) : List Op :=
  withIT false width
    ([.guard (if bad || dst.contains Reg4.pc then .not .tt else .tt),
      .setReg none (readReg Reg4.pc), .opaque operation (dst.map some) (src.map source)] ++ fallthrough width)

def dataWrite (bad : Bool) (dst src : List Reg4)
    (operation : List Word32 → Flags → List Word32 × Flags) (width : Nat) : List Op :=
  dataWriteWith bad dst src (.data operation) width

private def preserveNZCV (before after : Flags) : Flags :=
  { before with q := after.q }

def dataResult (s : State) (bad : Bool) (dst src : List Reg4)
    (operation : List Word32 → Flags → List Word32 × Flags) (width : Nat) : Option State :=
  let nextPc := s.pc + BitVec.ofNat 32 width
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then
    some ((s.setPc nextPc).advanceIT)
  else if bad || dst.contains Reg4.pc then none
  else
    let (vs, flags) := operation (src.map s.reg) (view s).flags
    let t := installFlags (assignWords s dst vs) (preserveNZCV (view s).flags flags)
    some ((t.setPc nextPc).advanceIT)

private theorem finishData (s : State) (temp : Word32) (width : Nat) :
    seqR (MOp.run sem (fallthrough width) ((view s).setReg none temp))
      (fun m => (.ok (m.setReg none 0), [])) =
      (.ok (view ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT)), []) := by
  by_cases h : s.itState.toNat &&& 15 = 0 <;>
    simp [fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, BinOp.eval, sem, view,
      MState.setReg, MState.setRegs, seqR, State.advanceIT, State.inITBlock, State.setPc, h] <;>
    funext r <;> cases r <;> simp

private theorem dataWriteWith_run (s : State) (bad : Bool) (dst src : List Reg4) (op : Opaque)
    (operation : List Word32 → Flags → List Word32 × Flags) (width : Nat)
    (hsem : ∀ args flags aux, sem.opSem op args flags aux =
      ((operation args flags).1, preserveNZCV flags (operation args flags).2, aux)) :
    MOp.run sem (dataWriteWith bad dst src op width) (view s) =
      ((dataResult s bad dst src operation width).elim .fault (fun t => .ok (view t)), []) := by
  unfold dataWriteWith dataResult
  rw [withIT_linear_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [hs]
  rw [if_neg hs, if_neg hs]
  by_cases hb : (bad || dst.contains Reg4.pc) = true
  · simp at hb
    simp [hb, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR]
  rw [if_neg hb]
  have hn : Reg4.pc ∉ dst := by
    intro he
    apply hb
    simp [he]
  let t := (view s).setReg none (s.pc + 4#32)
  have args : (src.map source).map t.reg = src.map s.reg := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => source_value s r
  let pair := operation (src.map s.reg) (view s).flags
  let s' := installFlags (assignWords s dst pair.1) (preserveNZCV (view s).flags pair.2)
  have hop : MOp.exec1 sem t (.opaque op (dst.map some) (src.map source)) =
      (.ok ((view s').setReg none (s.pc + 4#32)), []) := by
    simp only [MOp.exec1, MOp.step, args, hsem]
    change (Out.ok { t.setRegs (dst.map some) pair.1 with flags := preserveNZCV (view s).flags pair.2, aux := t.aux }, []) = _
    have haux : (view (assignWords s dst pair.1)).aux = t.aux := assignWords_aux _ _ _ hn
    rw [← haux]
    unfold t
    rw [view_assignWords _ _ _ _ hn]
    cases hp : pair.2
    simp [s', installFlags, preserveNZCV, view, MState.setReg, hp]
  have hpc : s'.pc = s.pc := assignWords_pc _ _ _ hn
  have hguard : MOp.exec1 sem (view s) (.guard .tt) = (.ok (view s), []) := rfl
  have hread : MOp.exec1 sem (view s) (.setReg none (readReg Reg4.pc)) = (.ok t, []) := rfl
  have hseq (m : MState 32 Reg Aux) (k : MState 32 Reg Aux → Out 32 Reg Aux × List (Ev 32)) :
      seqR (.ok m, []) k = k m := by simp [seqR]
  simp only [List.cons_append, List.nil_append, hb, ↓reduceIte, MOp.run_cons, hguard, hread, hop, hseq]
  rw [finishData, hpc]
  unfold s' pair
  cases operation (src.map s.reg) (view s).flags
  rfl

theorem dataWrite_run (s : State) (bad : Bool) (dst src : List Reg4)
    (operation : List Word32 → Flags → List Word32 × Flags) (width : Nat) :
    MOp.run sem (dataWrite bad dst src operation width) (view s) =
      ((dataResult s bad dst src operation width).elim .fault (fun t => .ok (view t)), []) :=
  dataWriteWith_run s bad dst src (.data operation) operation width (fun args flags aux => by
    cases h : operation args flags <;> simp [sem, h, preserveNZCV])

private theorem setQ_eq (s : State) (q : Bool) :
    s.setQ q = { s with flagQ := s.flagQ || q } := by
  cases q <;> simp [State.setQ]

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

private def bitAt (x : VExp 32 Reg) (i : Nat) : VExp 32 Reg :=
  .zext 1 (.bin .lshr x (.lit (BitVec.ofNat 32 i)))

private theorem bitAt_eval (m : MState 32 Reg Aux) (x : VExp 32 Reg)
    (i : Nat) (hi : i < 32) :
    (bitAt x i).eval m = (if (x.eval m).getLsbD i then 1#32 else 0#32) := by
  have h : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
  simp only [bitAt, VExp.eval, BinOp.eval, BitVec.toNat_ofNat, h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  cases j <;> cases hb : (x.eval m).getLsbD i <;>
    simp [BitVec.getLsbD_setWidth, hb]

/-- Select the index of the highest set bit, expressed as a distance from bit 31.
The one-bit coefficient selects the new distance or the previous result. -/
private def leadingZerosExpr (x : VExp 32 Reg) : Nat → VExp 32 Reg
  | 0 => .lit 32
  | i + 1 =>
    let bit := bitAt x i
    .bin .add (.bin .mul bit (.lit (BitVec.ofNat 32 (31 - i))))
      (.bin .mul (.bin .sub (.lit 1) bit) (leadingZerosExpr x i))

private theorem leadingZerosExpr_eval (m : MState 32 Reg Aux) (x : VExp 32 Reg)
    (n : Nat) (hn : n ≤ 32) :
    (leadingZerosExpr x n).eval m = BitVec.ofNat 32 (clz32.go (x.eval m) n) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    simp only [leadingZerosExpr, VExp.eval, BinOp.eval, clz32.go,
      bitAt_eval m x i (by omega), ih (by omega)]
    split <;> simp

private theorem clz32_as_bitvec (x : Word32) : BitVec.ofNat 32 (clz32 x) = x.clz := by
  suffices h : ∀ n, BitVec.ofNat 32 (clz32.go x (n + 1)) = x.clzAuxRec n from h 31
  intro n
  induction n with
  | zero =>
    simp only [clz32.go, BitVec.clzAuxRec]
    split <;> rfl
  | succ n ih =>
    rw [clz32.go, BitVec.clzAuxRec]
    split <;> simp only [↓reduceIte, *]

private theorem clz32_nonzero (x : Word32) (h : x ≠ 0) :
    (x.clz.setWidth 5).setWidth 32 = x.clz := by
  apply BitVec.setWidth_setWidth_eq_self
  have hx := BitVec.clz_lt_iff_ne_zero.mpr h
  exact hx

def countLeadingZeros (rd rm : Reg4) : List Op :=
  let input := readReg rm
  withIT false 4
    ([.guard (if rd = Reg4.pc then .not .tt else .tt),
      .ite (.eq input (.lit 0))
        [.setReg (some rd) (.lit 32)]
        [.setReg (some rd) (.zext 5 (leadingZerosExpr input 32))]] ++ fallthrough 4)

theorem countLeadingZeros_run (prof : Profile) (rd rm : Reg4) (s : State) :
    MOp.run sem (countLeadingZeros rd rm) (view s) =
      ((exec prof (.clz rd rm) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [countLeadingZeros, withIT_linear_run]
  have hn := leadingZerosExpr_eval (view s) (readReg rm) 32 (by decide)
  rw [evalReadReg] at hn
  change (leadingZerosExpr (readReg rm) 32).eval (view s) =
    BitVec.ofNat 32 (clz32 (s.reg rm)) at hn
  by_cases hin : s.itState.toNat &&& 15 = 0 <;>
  by_cases hc : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hr : rd = Reg4.pc <;>
  by_cases hz : s.reg rm = 0#32 <;>
  simp [hin, hc, hr, hz, exec, Instr.feature, Instr.isBranch, Profile.allowsFeature, itIllegal,
    MOp.run_cons, MOp.exec1, MOp.step, fallthrough, CExp.eval, VExp.eval, seqR, evalReadReg,
    hn, clz32_nonzero, clz32_as_bitvec, spWriteGuard, Instr.width, State.inITBlock] <;>
    simp [hz, MState.setReg, MState.setRegs, sem, view, State.setReg, State.setPc,
      State.inITBlock, State.advanceIT, BinOp.eval, hin, hc, hr] <;>
    try (funext r; cases r <;> simp)

private def byteAt (x : VExp 32 Reg) (source target : Word32) : VExp 32 Reg :=
  .bin .shl (.zext 8 (.bin .lshr x (.lit source))) (.lit target)

private def reverseBit (x : VExp 32 Reg) (i : Nat) : VExp 32 Reg :=
  .bin .shl (bitAt x i) (.lit (BitVec.ofNat 32 (31 - i)))

private theorem reverseBit_eval (m : MState 32 Reg Aux) (x : VExp 32 Reg)
    (i : Nat) (hi : i < 32) :
    (reverseBit x i).eval m =
      (if (x.eval m).getLsbD i then 1#32 <<< (31 - i) else 0#32) := by
  have h : (31 - i) % 2 ^ 32 = 31 - i := Nat.mod_eq_of_lt (by omega)
  simp only [reverseBit, VExp.eval, BinOp.eval, BitVec.toNat_ofNat, h, bitAt_eval m x i hi]
  split <;> simp

private theorem reverseBits_eval (m : MState 32 Reg Aux) (x : VExp 32 Reg)
    (indices : List Nat) (hindices : ∀ i ∈ indices, i < 32) (acc : VExp 32 Reg) :
    (indices.foldl (fun acc i => .bin .or acc (reverseBit x i)) acc).eval m =
      indices.foldl (fun acc i =>
        if (x.eval m).getLsbD i then acc ||| (1#32 <<< (31 - i)) else acc) (acc.eval m) := by
  induction indices generalizing acc with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih (fun j hj => hindices j (List.mem_cons_of_mem i hj))]
    simp only [VExp.eval, BinOp.eval, reverseBit_eval m x i (hindices i (by simp))]
    split <;> simp

private def reverseExpr (x : VExp 32 Reg) : RevKind → VExp 32 Reg
  | .rev => .bin .or (.bin .or (byteAt x 0 24) (byteAt x 8 16))
                    (.bin .or (byteAt x 16 8) (byteAt x 24 0))
  | .rev16 => .bin .or (.bin .or (byteAt x 16 24) (byteAt x 24 16))
                      (.bin .or (byteAt x 0 8) (byteAt x 8 0))
  | .revsh => .sext 16 (.bin .or (byteAt x 0 8) (byteAt x 8 0))
  | .rbit => (List.range 32).foldl (fun acc i => .bin .or acc (reverseBit x i)) (.lit 0)

private theorem reverseExpr_eval (kind : RevKind) (x : VExp 32 Reg) (m : MState 32 Reg Aux) :
    (reverseExpr x kind).eval m = rev32 kind (x.eval m) := by
  cases kind
  case rbit =>
    simp only [reverseExpr]
    rw [reverseBits_eval m x _ (fun _ hi => List.mem_range.mp hi)]
    rfl
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [reverseExpr, rev32, byteAt, VExp.eval, BinOp.eval, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend,
      BitVec.msb_eq_getLsbD_last]
    by_cases h8 : i < 8 <;> by_cases h16 : i < 16 <;> by_cases h24 : i < 24 <;>
      simp (disch := omega) [hi, h8, h16, h24, decide_eq_true, decide_eq_false,
        ite_eq_left, ite_eq_right, Nat.sub_sub] <;> try omega

def reverse (kind : RevKind) (rd rm : Reg4) (width : Nat) : List Op :=
  writeValue rd (reverseExpr (readReg rm) kind) false false none width

theorem reverse_run (prof : Profile) (kind : RevKind) (rd rm : Reg4) (width : Nat) (s : State) :
    MOp.run sem (reverse kind rd rm width) (view s) =
      ((exec prof (.rev kind rd rm width) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [reverse, writeValue_run, reverseExpr_eval, evalReadReg]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, hr, hs]

private def extendExpr (signed half : Bool) (rm : Reg4) (rot : Nat) : VExp 32 Reg :=
  let bits := if half then 16 else 8
  let value := (shiftImmediate (readReg rm) .ror rot).1
  if signed then .sext bits value else .zext bits value

private theorem extendExpr_eval (signed half : Bool) (rm : Reg4) (rot : Nat) (s : State) :
    (extendExpr signed half rm rot).eval (view s) = extendWord (s.reg rm) signed half rot s.flagC := by
  have hrot := congrArg Prod.fst (shiftImmediate_sound (view s) (readReg rm) .ror rot)
  change (shiftImmediate (readReg rm) .ror rot).1.eval (view s) =
    (shiftC ((readReg rm).eval (view s)) .ror rot s.flagC).1 at hrot
  rw [evalReadReg] at hrot
  cases signed <;> cases half <;>
    simp [extendExpr, VExp.eval, hrot, extendWord, ← BitVec.setWidth_ushiftRight_eq_extractLsb]

def extendData (signed half : Bool) (rd rm : Reg4) (rot width : Nat) : List Op :=
  writeValue rd (extendExpr signed half rm rot) false false none width

theorem extendData_run (prof : Profile) (signed half : Bool) (rd rm : Reg4) (rot width : Nat) (s : State) :
    MOp.run sem (extendData signed half rd rm rot width) (view s) =
      ((exec prof (.extend signed half rd rm rot width) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [extendData, writeValue_run, extendExpr_eval]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, eq_comm (a := Reg4.pc), hr, hs]

private def satClamp (rd : Reg4) (value : VExp 32 Reg) (lo hi : Int) (bits : Option Nat) : List Op :=
  let lower := VExp.lit (BitVec.ofInt 32 lo)
  let upper := VExp.lit (BitVec.ofInt 32 hi)
  let markQ := MOp.opaque (.data fun _ flags => ([], { flags with q := true })) [] []
  let unchanged := bits.elim value fun n => .zext n value
  [.ite (.slt upper value) [markQ, .setReg (some rd) upper]
    [.ite (.slt value lower) [markQ, .setReg (some rd) lower]
      [.setReg (some rd) unchanged]]]

private theorem satClamp_run (s : State) (rd : Reg4) (value : VExp 32 Reg)
    (lo hi : Int) (bits : Option Nat) (word : Word32)
    (hr : rd ≠ Reg4.pc) (hv : value.eval (view s) = word)
    (hl : (BitVec.ofInt 32 lo).toInt = lo) (hh : (BitVec.ofInt 32 hi).toInt = hi)
    (hpass : lo ≤ word.toInt → word.toInt ≤ hi →
      bits.elim word (fun n => (word.setWidth n).setWidth 32) = word) :
    MOp.run sem (satClamp rd value lo hi bits) (view s) =
      (.ok (view (if hi < word.toInt then (s.setReg rd (BitVec.ofInt 32 hi)).setQ true
        else if word.toInt < lo then (s.setReg rd (BitVec.ofInt 32 lo)).setQ true
        else s.setReg rd word)), []) := by
  by_cases hhi : hi < word.toInt
  · simp only [satClamp, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, VExp.eval,
      BitVec.slt_eq_decide, hv, hh, hhi, decide_true, ↓reduceIte]
    simp [MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, seqR, sem, view, MState.setRegs,
      MState.setReg, State.setReg, setQ_eq, hr]
    funext r
    cases r <;> simp
  by_cases hlo : word.toInt < lo
  · simp only [satClamp, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, VExp.eval,
      BitVec.slt_eq_decide, hv, hl, hh, hlo, hhi, decide_false, decide_true,
      Bool.false_eq_true, ↓reduceIte]
    simp [MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, seqR, sem, view, MState.setRegs,
      MState.setReg, State.setReg, setQ_eq, hr]
    funext r
    cases r <;> simp
  · have hval : (bits.elim value fun n => VExp.zext n value).eval (view s) = word := by
      cases bits <;> simpa [hv, VExp.eval] using hpass (by omega) (by omega)
    simp only [satClamp, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, VExp.eval,
      BitVec.slt_eq_decide, hv, hl, hh, hlo, hhi, decide_false, Bool.false_eq_true,
      ↓reduceIte, hval]
    simp [seqR, view, MState.setReg, State.setReg, hr]
    funext r
    cases r <;> simp

private def satBody (signed : Bool) (rd rn : Reg4) (bits : Nat) (sh : ShiftType) (amt : Nat) : List Op :=
  let value := (shiftImmediate (readReg rn) sh amt).1
  if signed then
    if bits = 0 ∨ 32 < bits then [.setReg (some rd) (.lit 0)]
    else
      let bound : Nat := 2 ^ (bits - 1)
      satClamp rd value (-(Int.ofNat bound)) (Int.ofNat (bound - 1)) none
  else
    if 31 < bits then [.setReg (some rd) (.lit 0)]
    else satClamp rd value 0 (Int.ofNat (2 ^ bits - 1)) (some bits)

private theorem satBody_run (s : State) (signed : Bool) (rd rn : Reg4)
    (bits : Nat) (sh : ShiftType) (amt : Nat) (hr : rd ≠ Reg4.pc) :
    MOp.run sem (satBody signed rd rn bits sh amt) (view s) =
      (.ok (view ((s.setReg rd (saturateWord (s.reg rn) signed bits sh amt s.flagC).1).setQ
        (saturateWord (s.reg rn) signed bits sh amt s.flagC).2)), []) := by
  have hv := congrArg Prod.fst (shiftImmediate_sound (view s) (readReg rn) sh amt)
  change ((shiftImmediate (readReg rn) sh amt).1.eval (view s)) =
    (shiftC ((readReg rn).eval (view s)) sh amt s.flagC).1 at hv
  rw [evalReadReg] at hv
  let word := (shiftC (s.reg rn) sh amt s.flagC).1
  have invalid :
      MOp.run sem [MOp.setReg (some rd) (VExp.lit 0)] (view s) =
        (.ok (view (s.setReg rd 0)), []) := by
    simp [MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, seqR, view, MState.setReg,
      State.setReg, hr]
    funext r
    cases r <;> simp
  have zeroInt : (BitVec.ofInt 32 0).toInt = 0 := rfl
  cases signed
  · by_cases hbits : 31 < bits
    · simpa [satBody, saturateWord, unsignedSat, hbits, State.setQ] using invalid
    simp only [satBody, Bool.false_eq_true, ↓reduceIte, hbits]
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show bits ≤ 31 by omega)
    have hpos := Nat.one_le_two_pow (n := bits)
    have hh : (BitVec.ofInt 32 (Int.ofNat (2 ^ bits - 1))).toInt = Int.ofNat (2 ^ bits - 1) :=
      BitVec.toInt_ofInt_eq_self (by decide) (by simp only [Int.ofNat_eq_coe]; omega) (by simp only [Int.ofNat_eq_coe]; omega)
    have hbare : ∀ l : Int, 0 ≤ l → l ≤ Int.ofNat (2 ^ bits - 1) →
        word.toInt = l → (word.setWidth bits).setWidth 32 = word := by
      intro l hlo hhi hw
      apply BitVec.setWidth_setWidth_eq_self
      rw [BitVec.lt_def, BitVec.toNat_twoPow_of_lt (by omega)]
      have hn : word.toInt.toNat = word.toNat :=
        BitVec.toNat_toInt_of_sle (BitVec.sle_iff_toInt_le.mpr (by simpa using (show 0 ≤ word.toInt by omega)))
      simp only [Int.ofNat_eq_coe] at hhi
      omega
    rw [satClamp_run s rd _ 0 _ (some bits) word hr hv zeroInt hh (fun h₁ h₂ => hbare _ h₁ h₂ rfl)]
    unfold saturateWord unsignedSat
    simp only [hbits, ↓reduceIte]
    by_cases h₁ : (Int.ofNat (2 ^ bits - 1)) < word.toInt <;>
      by_cases h₂ : word.toInt < 0 <;>
      simp only [word, Int.ofNat_eq_coe, Int.natCast_pow, Int.cast_ofNat_Int] at h₁ h₂ ⊢ <;> simp [h₁, h₂, State.setQ]
  · by_cases hbits : bits = 0 ∨ 32 < bits
    · simpa [satBody, saturateWord, signedSat, hbits, State.setQ] using invalid
    simp only [satBody, ↓reduceIte, hbits]
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show bits - 1 ≤ 31 by omega)
    have hpos := Nat.one_le_two_pow (n := bits - 1)
    have hl : (BitVec.ofInt 32 (-(Int.ofNat (2 ^ (bits - 1))))).toInt =
        -(Int.ofNat (2 ^ (bits - 1))) :=
      BitVec.toInt_ofInt_eq_self (by decide) (by simp only [Int.ofNat_eq_coe]; omega) (by simp only [Int.ofNat_eq_coe]; omega)
    have hh : (BitVec.ofInt 32 (Int.ofNat (2 ^ (bits - 1) - 1))).toInt =
        Int.ofNat (2 ^ (bits - 1) - 1) :=
      BitVec.toInt_ofInt_eq_self (by decide) (by simp only [Int.ofNat_eq_coe]; omega) (by simp only [Int.ofNat_eq_coe]; omega)
    rw [satClamp_run s rd _ _ _ none word hr hv hl hh (fun _ _ => rfl)]
    unfold saturateWord signedSat
    simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, hbits, ↓reduceIte]
    by_cases h₁ : (Int.ofNat (2 ^ (bits - 1) - 1)) < word.toInt <;>
      by_cases h₂ : word.toInt < -(Int.ofNat (2 ^ (bits - 1))) <;>
      simp only [word, Int.ofNat_eq_coe, Int.natCast_pow, Int.cast_ofNat_Int] at h₁ h₂ ⊢ <;> simp [h₁, h₂, State.setQ]

def saturating (signed : Bool) (rd rn : Reg4) (satBits : Nat) (sh : ShiftType) (amt : Nat) : List Op :=
  withIT false 4
    ([.guard (if rd = Reg4.pc then .not .tt else .tt)] ++
      satBody signed rd rn satBits sh amt ++ fallthrough 4)

theorem saturating_run (prof : Profile) (signed : Bool) (rd rn : Reg4) (satBits : Nat)
    (sh : ShiftType) (amt : Nat) (s : State) :
    MOp.run sem (saturating signed rd rn satBits sh amt) (view s) =
      ((exec prof (.sat signed rd rn satBits sh amt) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [saturating, withIT_linear_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [hs, exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, Instr.width]
  by_cases hr : rd = Reg4.pc
  · simp [hs, hr, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR, exec,
      Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard]
  have hguard : MOp.exec1 sem (view s) (.guard .tt) = (.ok (view s), []) := rfl
  have hseq (m : MState 32 Reg Aux) (k : MState 32 Reg Aux → Out 32 Reg Aux × List (Ev 32)) :
      seqR (.ok m, []) k = k m := by simp [seqR]
  have hscratch (t : State) : (view t).setReg none 0 = view t := by
    simp [MState.setReg, view]
    funext r
    cases r <;> simp
  simp only [hs, hr, ↓reduceIte, Bool.false_eq_true, List.cons_append, List.nil_append,
    MOp.run_cons, hguard, hseq]
  rw [MOp.run_append, satBody_run s signed rd rn satBits sh amt hr, hseq, ← hscratch, finishData]
  simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width, hs, hr, State.setReg, setQ_eq]

private def signedHalf (r : Reg4) (top : Bool) : VExp 32 Reg :=
  .sext 16 (.bin .lshr (readReg r) (.lit (if top then 16 else 0)))

private theorem signedHalf_eval (s : State) (r : Reg4) (top : Bool) (m : MState 32 Reg Aux)
    (hread : (readReg r).eval m = s.reg r) :
    (signedHalf r top).eval m = BitVec.ofInt 32 (signExtendHalf (s.reg r) top) := by
  have ext (x : BitVec 16) : BitVec.ofInt 32 x.toInt = x.signExtend 32 := by
    rw [← BitVec.toInt_signExtend_of_le (v := 32) (by decide : 16 ≤ 32), BitVec.ofInt_toInt]
  have zero : (0 : Word32).toNat = 0 := rfl
  have sixteen : (16 : Word32).toNat = 16 := rfl
  cases top <;>
    simp only [signedHalf, VExp.eval, BinOp.eval, hread, signExtendHalf,
      Bool.false_eq_true, ite_false, ite_true, ext, zero, sixteen, BitVec.ushiftRight_zero,
      ← BitVec.setWidth_ushiftRight_eq_extractLsb]

def multiplyHalves (rd rn rm : Reg4) (nTop mTop : Bool) : List Op :=
  writeValue rd (.bin .mul (signedHalf rn nTop) (signedHalf rm mTop)) false false none 4

theorem multiplyHalves_run (prof : Profile) (rd rn rm : Reg4) (nTop mTop : Bool) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyHalves rd rn rm nTop mTop) (view s) =
      ((exec prof (.smulxy rd rn rm nTop mTop) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [multiplyHalves, writeValue_run]
  simp only [VExp.eval, BinOp.eval, signedHalf_eval s _ _ _ (evalReadReg s _), ← BitVec.ofInt_mul]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, mulHalf, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, hr, hs, hp]

private def writeWithQ (rd : Reg4) (src : List Reg4) (value : VExp 32 Reg)
    (operation : List Word32 → Flags → List Word32 × Flags) : List Op :=
  withIT false 4
    ([.guard (if rd = Reg4.pc then .not .tt else .tt),
      .setReg none (readReg Reg4.pc),
      .opaque (.data fun args flags => ([], (operation args flags).2)) [] (src.map source),
      .setReg (some rd) value] ++ fallthrough 4)

private theorem readReg_afterQ (s : State) (r : Reg4) (q : Bool) :
    (readReg r).eval ((view { s with flagQ := q }).setReg none (s.pc + 4#32)) = s.reg r := by
  by_cases hr : r = Reg4.pc <;>
    simp [readReg, VExp.eval, BinOp.eval, view, MState.setReg, State.reg, hr]

private theorem writeWithQ_run (s : State) (rd : Reg4) (src : List Reg4) (value : VExp 32 Reg)
    (operation : List Word32 → Flags → List Word32 × Flags) (word : Word32)
    (hresult : (operation (src.map s.reg) (view s).flags).1 = [word])
    (hvalue : ∀ q, value.eval ((view { s with flagQ := q }).setReg none (s.pc + 4#32)) = word) :
    MOp.run sem (writeWithQ rd src value operation) (view s) =
      MOp.run sem (dataWrite false [rd] src operation 4) (view s) := by
  rw [dataWrite_run, writeWithQ, withIT_linear_run]
  let temp := s.pc + 4#32
  let results := operation (src.map s.reg) (view s).flags
  let flagged := { s with flagQ := results.2.q }
  have hargs : (src.map source).map ((view s).setReg none temp).reg = src.map s.reg := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => source_value s r
  have hq : MOp.exec1 sem ((view s).setReg none temp)
      (.opaque (.data fun args flags => ([], (operation args flags).2)) [] (src.map source)) =
        (.ok ((view flagged).setReg none temp), []) := by
    simp only [MOp.exec1, MOp.step, hargs]
    rfl
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [hs, dataResult]
  by_cases hr : rd = Reg4.pc
  · simp [hs, hr, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR, dataResult]
  let written := flagged.setReg rd word
  have hw : MOp.exec1 sem ((view flagged).setReg none temp) (.setReg (some rd) value) =
      (.ok ((view written).setReg none temp), []) := by
    have hv : value.eval ((view flagged).setReg none temp) = word := hvalue results.2.q
    simp only [MOp.exec1, MOp.step, hv]
    simp [written, view, MState.setReg, State.setReg, hr]
    funext r
    cases r <;> simp
  have hguard : MOp.exec1 sem (view s) (.guard .tt) = (.ok (view s), []) := rfl
  have hpc : MOp.exec1 sem (view s) (.setReg none (readReg Reg4.pc)) =
      (.ok ((view s).setReg none temp), []) := rfl
  have hseq (m : MState 32 Reg Aux) (k : MState 32 Reg Aux → Out 32 Reg Aux × List (Ev 32)) :
      seqR (.ok m, []) k = k m := by simp [seqR]
  simp only [hs, hr, ↓reduceIte, Bool.false_eq_true, List.cons_append, List.nil_append,
    MOp.run_cons, hguard, hpc, hq, hw, hseq]
  rw [finishData]
  simp only [dataResult, hs, Bool.not_eq_true, ↓reduceIte, Bool.false_or, List.contains_cons,
    List.contains_nil, Bool.or_false, beq_iff_eq, eq_comm (a := Reg4.pc), hr]
  simp [written, flagged, results, hresult, hr, assignWords, installFlags,
    preserveNZCV, State.setReg]
  rfl

private def halfAcc (nTop mTop : Bool) (args : List Word32) (flags : Flags) :
    List Word32 × Flags :=
  match args with
  | [x, y, z] => let (v, sat) := mulHalfAdd x y z nTop mTop
      ([v], { flags with q := flags.q || sat })
  | _ => ([], flags)

private def halfAccValue (rn rm ra : Reg4) (nTop mTop : Bool) : VExp 32 Reg :=
  .bin .add (.bin .mul (signedHalf rn nTop) (signedHalf rm mTop)) (readReg ra)

def multiplyHalfAccumulate (rd rn rm ra : Reg4) (nTop mTop : Bool) : List Op :=
  writeWithQ rd [rn, rm, ra] (halfAccValue rn rm ra nTop mTop) (halfAcc nTop mTop)

theorem multiplyHalfAccumulate_run (prof : Profile) (rd rn rm ra : Reg4) (nTop mTop : Bool)
    (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyHalfAccumulate rd rn rm ra nTop mTop) (view s) =
      ((exec prof (.smlaxy rd rn rm ra nTop mTop) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyHalfAccumulate
  rw [writeWithQ_run s rd [rn, rm, ra] _ _ (mulHalfAdd (s.reg rn) (s.reg rm) (s.reg ra) nTop mTop).1,
    dataWrite_run]
  · by_cases hr : rd = Reg4.pc <;>
    by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
    simp [dataResult, halfAcc, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature,
      Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg,
      setQ_eq, eq_comm (a := Reg4.pc), hr, hs, hp]
  · rfl
  · intro q
    simp only [halfAccValue, VExp.eval, BinOp.eval, signedHalf_eval s _ _ _ (readReg_afterQ s _ q),
      readReg_afterQ, ← BitVec.ofInt_mul, mulHalfAdd]
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt]

private theorem signExtendHalf_swap (x : Word32) (top : Bool) :
    signExtendHalf (shiftC x .ror 16 false).1 top = signExtendHalf x (!top) := by
  cases top <;>
    simp only [signExtendHalf, shiftC, Nat.reduceBEq, Nat.reduceMod, Nat.reduceSub, ↓reduceIte,
      Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
    apply congrArg BitVec.toInt <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight] <;>
    simp (disch := omega) [hi, BitVec.getLsbD_of_ge] <;> omega

private def dualValue (rn rm : Reg4) (acc : Option Reg4) (exchange : Bool) : VExp 32 Reg :=
  let product := .bin .add (.bin .mul (signedHalf rn false) (signedHalf rm exchange))
    (.bin .mul (signedHalf rn true) (signedHalf rm (!exchange)))
  match acc with
  | none => product
  | some r => .bin .add product (readReg r)

private theorem dualValue_eval (s : State) (rn rm : Reg4) (acc : Option Reg4) (exchange q : Bool) :
    (dualValue rn rm acc exchange).eval ((view { s with flagQ := q }).setReg none (s.pc + 4#32)) =
      (mulDualAdd (s.reg rn) (s.reg rm) (acc.map fun r => (s.reg r).toInt) exchange).1 := by
  cases acc <;> cases exchange <;>
    simp only [dualValue, mulDualAdd, VExp.eval, BinOp.eval,
      signedHalf_eval s _ _ _ (readReg_afterQ s _ q), readReg_afterQ,
      signExtendHalf_swap, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
      Option.map_none, Option.map_some, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  all_goals simp only [BitVec.ofInt_add, BitVec.ofInt_toInt]

private def dualOperation (exchange : Bool) (args : List Word32) (flags : Flags) :
    List Word32 × Flags :=
  match args with
  | x :: y :: rest =>
    let (v, sat) := mulDualAdd x y (rest.head?.map BitVec.toInt) exchange
    ([v], { flags with q := flags.q || sat })
  | _ => ([], flags)

def multiplyDual (rd rn rm : Reg4) (exchange : Bool) : List Op :=
  writeWithQ rd [rn, rm] (dualValue rn rm none exchange) (dualOperation exchange)

theorem multiplyDual_run (prof : Profile) (rd rn rm : Reg4) (exchange : Bool) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyDual rd rn rm exchange) (view s) =
      ((exec prof (.smuad rd rn rm exchange) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyDual
  rw [writeWithQ_run s rd [rn, rm] _ _ (mulDualAdd (s.reg rn) (s.reg rm) none exchange).1,
    dataWrite_run]
  · by_cases hr : rd = Reg4.pc <;>
    by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
    simp [dataResult, dualOperation, assignWords, installFlags, preserveNZCV, view, exec,
      Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard,
      Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs, hp]
  · rfl
  · exact dualValue_eval s rn rm none exchange

def multiplyDualAccumulate (rd rn rm ra : Reg4) (exchange : Bool) : List Op :=
  writeWithQ rd [rn, rm, ra] (dualValue rn rm (some ra) exchange) (dualOperation exchange)

theorem multiplyDualAccumulate_run (prof : Profile) (rd rn rm ra : Reg4) (exchange : Bool) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyDualAccumulate rd rn rm ra exchange) (view s) =
      ((exec prof (.smlad rd rn rm ra exchange) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyDualAccumulate
  rw [writeWithQ_run s rd [rn, rm, ra] _ _ (mulDualAdd (s.reg rn) (s.reg rm) (some (s.reg ra).toInt) exchange).1,
    dataWrite_run]
  · by_cases hr : rd = Reg4.pc <;>
    by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
    simp [dataResult, dualOperation, assignWords, installFlags, preserveNZCV, view, exec,
      Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard,
      Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs, hp]
  · rfl
  · exact dualValue_eval s rn rm (some ra) exchange

def saturatingAddSub (sub dbl : Bool) (rd rm rn : Reg4) : List Op :=
  dataWrite false [rd] [rm, rn] (fun args flags =>
    match args with
    | [x, y] => let (v, sat) := qAddSub x y sub dbl
        ([v], { flags with q := flags.q || sat })
    | _ => ([], flags)) 4

theorem saturatingAddSub_run (prof : Profile) (sub dbl : Bool) (rd rm rn : Reg4) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (saturatingAddSub sub dbl rd rm rn) (view s) =
      ((exec prof (.qaddsub sub dbl rd rm rn) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold saturatingAddSub
  rw [dataWrite_run]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs, hp]

private def laneArith (sub : Bool) (rn rm : Reg4) (shift : Word32) : VExp 32 Reg :=
  .zext 16 (.bin (if sub then .sub else .add)
    (.bin .lshr (readReg rn) (.lit shift)) (.bin .lshr (readReg rm) (.lit shift)))

private theorem laneArith_eval (s : State) (sub : Bool) (rn rm : Reg4) (shift : Word32) :
    (laneArith sub rn rm shift).eval (view s) =
      ((if sub then
          (s.reg rn).extractLsb' shift.toNat 16 - (s.reg rm).extractLsb' shift.toNat 16
        else
          (s.reg rn).extractLsb' shift.toNat 16 + (s.reg rm).extractLsb' shift.toNat 16)).setWidth 32 := by
  cases sub <;>
    simp only [laneArith, VExp.eval, BinOp.eval, Bool.false_eq_true, ite_false, ite_true,
      evalReadReg, Shared.setWidth_sub (by decide : 16 ≤ 32),
      BitVec.setWidth_add _ _ (by decide : 16 ≤ 32),
      ← BitVec.setWidth_ushiftRight_eq_extractLsb]

private def parallelAddExpr (sub : Bool) (rn rm : Reg4) : VExp 32 Reg :=
  .bin .or (.bin .shl (laneArith sub rn rm 16) (.lit 16)) (laneArith sub rn rm 0)

def parallelAdd (sub : Bool) (rd rn rm : Reg4) : List Op :=
  writeValue rd (parallelAddExpr sub rn rm) false false none 4

private theorem parallelAdd_eval (s : State) (sub : Bool) (rn rm : Reg4) :
    (parallelAddExpr sub rn rm).eval (view s) =
      parallelAdd16 (s.reg rn) (s.reg rm) sub := by
  have zero : (0 : Word32).toNat = 0 := rfl
  have sixteen : (16 : Word32).toNat = 16 := rfl
  simp only [parallelAddExpr, VExp.eval, BinOp.eval, laneArith_eval, zero, sixteen, parallelAdd16]
  rw [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]

theorem parallelAdd_run (prof : Profile) (signed : Bool) (sub : Bool) (rd rn rm : Reg4) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (parallelAdd sub rd rn rm) (view s) =
      ((exec prof (.padd16 signed sub rd rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  rw [parallelAdd, writeValue_run, parallelAdd_eval]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [moveResult, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, hr, hs, hp]

private def wideResult (p : BitVec 64) : List Word32 :=
  [p.extractLsb' 0 32, p.extractLsb' 32 32]

def multiplyWide (signed : Bool) (rdLo rdHi rn rm : Reg4) : List Op :=
  dataWrite (rdLo == rdHi) [rdLo, rdHi] [rn, rm] (fun args flags =>
    match args with
    | [x, y] => (wideResult (mulWideWord signed x y), flags)
    | _ => ([], flags)) 4

def multiplyWideAccumulate (signed : Bool) (rdLo rdHi rn rm : Reg4) : List Op :=
  dataWrite (rdLo == rdHi) [rdLo, rdHi] [rn, rm, rdLo, rdHi] (fun args flags =>
    match args with
    | [x, y, lo, hi] => (wideResult (mulWideWord signed x y + (hi ++ lo)), flags)
    | _ => ([], flags)) 4

theorem umull_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (s : State) :
    MOp.run sem (multiplyWide false rdLo rdHi rn rm) (view s) =
      ((exec prof (.umull rdLo rdHi rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyWide
  rw [dataWrite_run]
  by_cases hlo : rdLo = Reg4.pc <;>
  by_cases hhi : rdHi = Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, wideResult, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := Reg4.pc), hlo, hhi, heq, hs]

theorem smull_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (s : State) :
    MOp.run sem (multiplyWide true rdLo rdHi rn rm) (view s) =
      ((exec prof (.smull rdLo rdHi rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyWide
  rw [dataWrite_run]
  by_cases hlo : rdLo = Reg4.pc <;>
  by_cases hhi : rdHi = Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, wideResult, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := Reg4.pc), hlo, hhi, heq, hs]

theorem umlal_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (s : State) :
    MOp.run sem (multiplyWideAccumulate false rdLo rdHi rn rm) (view s) =
      ((exec prof (.umlal rdLo rdHi rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyWideAccumulate
  rw [dataWrite_run]
  by_cases hlo : rdLo = Reg4.pc <;>
  by_cases hhi : rdHi = Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, wideResult, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := Reg4.pc), hlo, hhi, heq, hs]

theorem smlal_run (prof : Profile) (rdLo rdHi rn rm : Reg4) (s : State) :
    MOp.run sem (multiplyWideAccumulate true rdLo rdHi rn rm) (view s) =
      ((exec prof (.smlal rdLo rdHi rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyWideAccumulate
  rw [dataWrite_run]
  by_cases hlo : rdLo = Reg4.pc <;>
  by_cases hhi : rdHi = Reg4.pc <;>
  by_cases heq : rdLo = rdHi <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, wideResult, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, eq_comm (a := Reg4.pc), hlo, hhi, heq, hs]

end NoCompiler.Armv7em.Lower
