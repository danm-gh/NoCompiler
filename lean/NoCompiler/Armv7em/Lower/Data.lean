import NoCompiler.Armv7em.Lower.Control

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

def dataWrite (bad : Bool) (dst src : List Reg4)
    (operation : List Word32 → Flags → List Word32 × Flags) (width : Nat) : List Op :=
  withIT false width
    ([.guard (if bad || dst.contains Reg4.pc then .not .tt else .tt),
      .setReg none (readReg Reg4.pc), .opaque (.data operation) (dst.map some) (src.map source)] ++ fallthrough width)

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

theorem dataWrite_run (s : State) (bad : Bool) (dst src : List Reg4)
    (operation : List Word32 → Flags → List Word32 × Flags) (width : Nat) :
    MOp.run sem (dataWrite bad dst src operation width) (view s) =
      ((dataResult s bad dst src operation width).elim .fault (fun t => .ok (view t)), []) := by
  unfold dataWrite dataResult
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
  have hop : MOp.exec1 sem t (.opaque (.data operation) (dst.map some) (src.map source)) =
      (.ok ((view s').setReg none (s.pc + 4#32)), []) := by
    simp only [MOp.exec1, MOp.step, sem, args]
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

private theorem setQ_eq (s : State) (q : Bool) :
    s.setQ q = { s with flagQ := s.flagQ || q } := by
  cases q <;> simp [State.setQ]

def countLeadingZeros (rd rm : Reg4) : List Op :=
  dataWrite false [rd] [rm] (fun args flags =>
    match args with
    | [x] => ([BitVec.ofNat 32 (clz32 x)], flags)
    | _ => ([], flags)) 4

theorem countLeadingZeros_run (prof : Profile) (rd rm : Reg4) (s : State) :
    MOp.run sem (countLeadingZeros rd rm) (view s) =
      ((exec prof (.clz rd rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold countLeadingZeros
  rw [dataWrite_run]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs]

def reverse (kind : RevKind) (rd rm : Reg4) (width : Nat) : List Op :=
  dataWrite false [rd] [rm] (fun args flags =>
    match args with
    | [x] => ([rev32 kind x], flags)
    | _ => ([], flags)) width

theorem reverse_run (prof : Profile) (kind : RevKind) (rd rm : Reg4) (width : Nat) (s : State) :
    MOp.run sem (reverse kind rd rm width) (view s) =
      ((exec prof (.rev kind rd rm width) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold reverse
  rw [dataWrite_run]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs]

def extendData (signed half : Bool) (rd rm : Reg4) (rot width : Nat) : List Op :=
  dataWrite false [rd] [rm] (fun args flags =>
    match args with
    | [x] => ([extendWord x signed half rot flags.c], flags)
    | _ => ([], flags)) width

theorem extendData_run (prof : Profile) (signed half : Bool) (rd rm : Reg4) (rot width : Nat) (s : State) :
    MOp.run sem (extendData signed half rd rm rot width) (view s) =
      ((exec prof (.extend signed half rd rm rot width) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold extendData
  rw [dataWrite_run]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs]

def saturating (signed : Bool) (rd rn : Reg4) (satBits : Nat) (sh : ShiftType) (amt : Nat) : List Op :=
  dataWrite false [rd] [rn] (fun args flags =>
    match args with
    | [x] => let (v, sat) := saturateWord x signed satBits sh amt flags.c
        ([v], { flags with q := flags.q || sat })
    | _ => ([], flags)) 4

theorem saturating_run (prof : Profile) (signed : Bool) (rd rn : Reg4) (satBits : Nat) (sh : ShiftType) (amt : Nat) (s : State) :
    MOp.run sem (saturating signed rd rn satBits sh amt) (view s) =
      ((exec prof (.sat signed rd rn satBits sh amt) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold saturating
  rw [dataWrite_run]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs]

def multiplyHalfAccumulate (rd rn rm ra : Reg4) (nTop mTop : Bool) : List Op :=
  dataWrite false [rd] [rn, rm, ra] (fun args flags =>
    match args with
    | [x, y, z] => let (v, sat) := mulHalfAdd x y z nTop mTop
        ([v], { flags with q := flags.q || sat })
    | _ => ([], flags)) 4

theorem multiplyHalfAccumulate_run (prof : Profile) (rd rn rm ra : Reg4) (nTop mTop : Bool) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyHalfAccumulate rd rn rm ra nTop mTop) (view s) =
      ((exec prof (.smlaxy rd rn rm ra nTop mTop) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyHalfAccumulate
  rw [dataWrite_run]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs, hp]

def multiplyHalves (rd rn rm : Reg4) (nTop mTop : Bool) : List Op :=
  dataWrite false [rd] [rn, rm] (fun args flags =>
    match args with
    | [x, y] => ([mulHalf x y nTop mTop], flags)
    | _ => ([], flags)) 4

theorem multiplyHalves_run (prof : Profile) (rd rn rm : Reg4) (nTop mTop : Bool) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyHalves rd rn rm nTop mTop) (view s) =
      ((exec prof (.smulxy rd rn rm nTop mTop) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyHalves
  rw [dataWrite_run]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs, hp]

def multiplyDual (rd rn rm : Reg4) (exchange : Bool) : List Op :=
  dataWrite false [rd] [rn, rm] (fun args flags =>
    match args with
    | [x, y] => let (v, sat) := mulDualAdd x y none exchange
        ([v], { flags with q := flags.q || sat })
    | _ => ([], flags)) 4

theorem multiplyDual_run (prof : Profile) (rd rn rm : Reg4) (exchange : Bool) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyDual rd rn rm exchange) (view s) =
      ((exec prof (.smuad rd rn rm exchange) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyDual
  rw [dataWrite_run]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs, hp]

def multiplyDualAccumulate (rd rn rm ra : Reg4) (exchange : Bool) : List Op :=
  dataWrite false [rd] [rn, rm, ra] (fun args flags =>
    match args with
    | [x, y, z] => let (v, sat) := mulDualAdd x y (some z.toInt) exchange
        ([v], { flags with q := flags.q || sat })
    | _ => ([], flags)) 4

theorem multiplyDualAccumulate_run (prof : Profile) (rd rn rm ra : Reg4) (exchange : Bool) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (multiplyDualAccumulate rd rn rm ra exchange) (view s) =
      ((exec prof (.smlad rd rn rm ra exchange) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold multiplyDualAccumulate
  rw [dataWrite_run]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs, hp]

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

def parallelAdd (sub : Bool) (rd rn rm : Reg4) : List Op :=
  dataWrite false [rd] [rn, rm] (fun args flags =>
    match args with
    | [x, y] => ([parallelAdd16 x y sub], flags)
    | _ => ([], flags)) 4

theorem parallelAdd_run (prof : Profile) (signed : Bool) (sub : Bool) (rd rn rm : Reg4) (s : State) (hp : prof.dsp = true) :
    MOp.run sem (parallelAdd sub rd rn rm) (view s) =
      ((exec prof (.padd16 signed sub rd rn rm) s).elim .fault (fun t => .ok (view t)), []) := by
  unfold parallelAdd
  rw [dataWrite_run]
  by_cases hr : rd = Reg4.pc <;>
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [dataResult, assignWords, installFlags, preserveNZCV, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, Instr.isBranch, spWriteGuard, Instr.width, State.setReg, setQ_eq, eq_comm (a := Reg4.pc), hr, hs, hp]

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
