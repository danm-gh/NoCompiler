import NoCompiler.ISA.AArch64.Lower.Data
import NoCompiler.ISA.AArch64.Lower.Logic
import NoCompiler.ISA.AArch64.Lower.Pair
import NoCompiler.ISA.AArch64.Lower.Mixed
import NoCompiler.ISA.AArch64.Lower.VectorStructure

namespace NoCompiler.A64.Lower

open Shared

def body : Arm64.Instr → Option (List Op)
  | .adr page rd off => some (adr page rd off)
  | .addSubCarry w op rd rn rm => some (addSubCarry w op rd rn rm)
  | .condSelect w op rd rn rm c => some (conditionalSelect w op rd rn rm c)
  | .condCompareImm w sub rn imm nz c =>
    some (conditionalCompare w sub rn (.lit (imm.zeroExtend 64)) nz c)
  | .condCompareReg w sub rn rm nz c =>
    some (conditionalCompare w sub rn (width w (read rm)) nz c)
  | .extr w rd rn rm lsb => some (extract w rd rn rm lsb)
  | .bitfield w op rd rn r s => some (value (.bitfield w op r s) rd [rd, rn])
  | .dataProc1 w op rd rn => some (value (.unary w op) rd [rn])
  | .dataProc2 w op rd rn rm => some (value (.binary w op) rd [rn, rm])
  | .dataProc3 w op rd rn rm ra => some (multiplyAdd w op rd rn rm ra)
  | .crc32 c sz rd rn rm => some (value (.crc c sz) rd [rn, rm])
  | .nop => some [.setPc nextPc]
  | .b off => some [.setPc (target off)]
  | .bl off => some (write Arm64.Reg.lr nextPc ++ [.setPc (target off)])
  | .br r | .ret r => some [.setPc (read r)]
  | .blr r => some (blr r)
  | .bCond c off => some (jumpIf (condition c) off)
  | .cbz w nz r off => some (jumpIf (testZero w nz r) off)
  | .tbz _ nz r bit off => some (jumpIf (testBit nz r bit) off)
  | .logicalImm w op rd rn mask => some (logical w op rd rn (.lit mask))
  | .logicalShift w op rd rn rm kind n => some (logical w op rd rn (shift w (read rm) kind n))
  | .addSubShift w op rd rn rm kind n => some (addSub w op rd rn (shift w (read rm) kind n))
  | .addSubExt w op rd rn rm ext n => some (addSub w op rd rn (extendShift w rm ext n))
  | .addSubImm w op rd rn imm sh => some (addSubImm w op rd rn imm sh)
  | .moveWide w op rd imm hw => some (moveWide w op rd imm hw)
  | _ => none

def memoryBody : Arm64.Instr → Option (List Op)
  | .ldr w size signed rt addr => some (load w size signed rt addr)
  | .str size rt addr => some (store size rt addr)
  | .ldp w signed rt1 rt2 addr => some (loadPair w signed rt1 rt2 addr)
  | .stp w rt1 rt2 addr => some (storePair w rt1 rt2 addr)
  | .simdLd1r q size rn post rm vt => some (replicateLoad q size rn post rm vt)
  | .ldrSimd sz v addr => some (vectorBlock false sz [v] addr)
  | .strSimd sz v addr => some (vectorBlock true sz [v] addr)
  | .ldpSimd sz v1 v2 addr => some (vectorBlock false sz [v1, v2] addr)
  | .stpSimd sz v1 v2 addr => some (vectorBlock true sz [v1, v2] addr)
  | .simdLdSt1Multi load q _ n rn post rm v => some (vectorStructure load q n rn post rm v)
  | _ => none

private def memoryEffects (i : Arm64.Instr) (s : Arm64.State) : Bool × List (Ev 64) :=
  match i with
  | .ldr _ size _ _ addr =>
    let ea := A64.ea s addr
    (Arm64.checkAddrSPAligned s addr && s.mem.canRead ea size.bytes, [.rd ea size.bytes])
  | .str size _ addr =>
    let ea := A64.ea s addr
    (Arm64.checkAddrSPAligned s addr && s.mem.canWrite ea size.bytes, [.wr ea size.bytes])
  | .ldp w signed _ _ addr =>
    let size := loadPairSize w signed
    let ea := A64.ea s addr
    (pairOk s false size addr, [.rd ea size.bytes, .rd (ea + BitVec.ofNat 64 size.bytes) size.bytes])
  | .stp w _ _ addr =>
    let size := intPairSize w
    let ea := A64.ea s addr
    (pairOk s true size addr, [.wr ea size.bytes, .wr (ea + BitVec.ofNat 64 size.bytes) size.bytes])
  | .simdLd1r _ size rn _ _ _ =>
    let sz := Arm64.MemWidth.ofBits size
    let ea := s.readReg64 rn
    (Arm64.checkRegSPAligned s rn && s.mem.canRead ea sz.bytes, [.rd ea sz.bytes])
  | .ldrSimd sz v addr =>
    (vectorOk s false ([v].length * sz.bytes) addr, groupTrace false sz (A64.ea s addr) [v])
  | .strSimd sz v addr =>
    (vectorOk s true ([v].length * sz.bytes) addr, groupTrace true sz (A64.ea s addr) [v])
  | .ldpSimd sz v1 v2 addr =>
    (vectorOk s false (2 * sz.bytes) addr, groupTrace false sz (A64.ea s addr) [v1, v2])
  | .stpSimd sz v1 v2 addr =>
    (vectorOk s true (2 * sz.bytes) addr, groupTrace true sz (A64.ea s addr) [v1, v2])
  | .simdLdSt1Multi load q _ n rn _ _ v =>
    let sz := Arm64.SimdMemSize.ofQ q
    (vectorOk s (!load) (n * sz.bytes) (structureAddr rn),
      groupTrace (!load) sz (s.readReg64 rn) (adjacentRegs n v))
  | _ => (false, [])

def lower (i : Arm64.Instr) : Option (List Op) :=
  ((mixedOp? i).map mixed <|> (memoryBody i <|> ((vectorOp? i).map vector <|> body i))).map (running ++ ·)

/-- Match the running-state premises of the ordinary A64 step. -/
def execute (i : Arm64.Instr) (s : Arm64.State) : Option Arm64.State :=
  if s.status = .Running ∧ (A64.exec i s).status = .Running then some (A64.exec i s)
  else none

theorem body_run {i : Arm64.Instr} {ops : List Op} (h : body i = some ops) (s : Arm64.State) :
    MOp.run sem ops (view s) = (.ok (view (A64.exec i s)), []) := by
  cases i <;> simp only [body, Option.some.injEq] at h <;> try contradiction
  all_goals subst ops
  case adr => exact run_adr ..
  case addSubCarry => exact run_addSubCarry ..
  case condSelect => exact run_conditionalSelect ..
  case condCompareImm => exact run_conditionalCompareImm ..
  case condCompareReg => exact run_conditionalCompareReg ..
  case bitfield => exact run_bitfield ..
  case extr => exact run_extract ..
  case dataProc1 => exact run_dataProc1 ..
  case dataProc2 => exact run_dataProc2 ..
  case dataProc3 => exact run_multiplyAdd ..
  case crc32 => exact run_crc ..
  case blr => exact run_blr ..
  case moveWide => exact run_moveWide ..
  case addSubImm => exact run_addSubImm ..
  case addSubShift => exact run_addSubShift ..
  case addSubExt => exact run_addSubExt ..
  case logicalImm => exact run_logicalImm ..
  case logicalShift => exact run_logicalShift ..
  all_goals
    simp [MOp.run_append, run_write, run_pc, run_jumpIf, eval_testZero, eval_testBit,
      A64.exec, Arm64.execInstWithSvc, seqR, nextPc, target, VExp.eval, BinOp.eval] <;> rfl

private theorem body_status {i : Arm64.Instr} {ops : List Op} (h : body i = some ops)
    (s : Arm64.State) : (A64.exec i s).status = s.status := by
  cases i <;> simp only [body] at h <;> try contradiction
  all_goals simp only [A64.exec, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execAddSubImm,
    Arm64.execAddSubShift, Arm64.execAddSubExt,
    Arm64.execLogicalImm, Arm64.execLogicalShift, Arm64.execCondCompare, Arm64.execCondSelect,
    Arm64.execAddSubCarry, Arm64.execBitfield, Arm64.execDataProc1, Arm64.execDataProc2,
    Arm64.execDataProc3, Arm64.State.writeReg32, Arm64.State.setPState, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC]
  all_goals repeat' first | rfl | split

private theorem body_perm {i : Arm64.Instr} {ops : List Op} (h : body i = some ops)
    (P : Perm) (s : Arm64.State) : InstrOk P i s := by
  cases i <;> simp only [body] at h <;> try contradiction
  all_goals exact True.intro

private theorem ldr_status (s : Arm64.State) (w size signed rt addr) :
    (A64.exec (.ldr w size signed rt addr) s).status = .Running ↔
      s.status = .Running ∧
        (Arm64.checkAddrSPAligned s addr && s.mem.canRead (A64.ea s addr) size.bytes) = true := by
  simp only [A64.exec, Arm64.execInstWithSvc, Arm64.execLdr, A64.ea, Bool.and_eq_true]
  by_cases hsp : Arm64.checkAddrSPAligned s addr = true <;> simp [hsp, Arm64.State.setStatus]
  by_cases hp : s.mem.canRead (Arm64.evalAddrMode s addr).1 size.bytes = true <;>
    simp [hp, Arm64.State.advancePC, Arm64.State.writeReg,
      Arm64.State.writeReg64]
  split <;> rfl

private theorem str_status (s : Arm64.State) (size rt addr) :
    (A64.exec (.str size rt addr) s).status = .Running ↔
      s.status = .Running ∧
        (Arm64.checkAddrSPAligned s addr && s.mem.canWrite (A64.ea s addr) size.bytes) = true := by
  simp only [A64.exec, Arm64.execInstWithSvc, Arm64.execStr, A64.ea, Bool.and_eq_true]
  by_cases hsp : Arm64.checkAddrSPAligned s addr = true <;> simp [hsp, Arm64.State.setStatus]
  by_cases hp : s.mem.canWrite (Arm64.evalAddrMode s addr).1 size.bytes = true <;>
    simp [hp, Arm64.State.setMem, Arm64.State.advancePC,
      Arm64.State.writeReg64]
  split <;> rfl

private theorem ldp_status (s : Arm64.State) (w signed rt1 rt2 addr) :
    (A64.exec (.ldp w signed rt1 rt2 addr) s).status = .Running ↔
      s.status = .Running ∧ pairOk s false (loadPairSize w signed) addr = true := by
  cases w <;> cases signed <;> simp only [A64.exec, Arm64.execInstWithSvc, Arm64.execLdp,
    pairOk, loadPairSize, intPairSize, physicalPerm, Bool.false_eq_true, ↓reduceIte,
    A64.ea, Arm64.MemWidth.bytes, Bool.and_eq_true]
  all_goals
    by_cases hsp : Arm64.checkAddrSPAligned s addr = true <;> simp [hsp, Arm64.State.setStatus]
    split
    · rename_i hp
      rcases hp with h | h <;> simp [h]
    · rename_i hp
      simp at hp
      simp [hp, Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64]
      split <;> rfl

private theorem stp_status (s : Arm64.State) (w rt1 rt2 addr) :
    (A64.exec (.stp w rt1 rt2 addr) s).status = .Running ↔
      s.status = .Running ∧ pairOk s true (intPairSize w) addr = true := by
  cases w <;> simp only [A64.exec, Arm64.execInstWithSvc, Arm64.execStp,
    pairOk, intPairSize, physicalPerm, ↓reduceIte, A64.ea, Arm64.MemWidth.bytes,
    Bool.and_eq_true]
  all_goals
    by_cases hsp : Arm64.checkAddrSPAligned s addr = true <;> simp [hsp, Arm64.State.setStatus]
    split
    · rename_i hp
      rcases hp with h | h <;> simp [h]
    · rename_i hp
      simp at hp
      simp [hp, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setMem]
      split <;> rfl

private theorem ld1r_status (s : Arm64.State) (q size rn post rm vt) :
    (A64.exec (.simdLd1r q size rn post rm vt) s).status = .Running ↔
      s.status = .Running ∧ (memoryEffects (.simdLd1r q size rn post rm vt) s).1 = true := by
  simp only [memoryEffects, A64.exec, Arm64.execInstWithSvc, Bool.and_eq_true]
  by_cases hsp : Arm64.checkRegSPAligned s rn = true <;> simp [hsp, Arm64.State.setStatus]
  by_cases hp : s.mem.canRead (s.readReg64 rn) (Arm64.MemWidth.ofBits size).bytes = true <;>
    simp [hp, Arm64.State.setStatus]
  cases post <;> rfl

private theorem memory_status {i : Arm64.Instr} {ops : List Op}
    (hi : memoryBody i = some ops) (s : Arm64.State) :
    (A64.exec i s).status = .Running ↔ s.status = .Running ∧ (memoryEffects i s).1 = true := by
  cases i <;> simp only [memoryBody] at hi <;> try contradiction
  case ldrSimd => exact vectorInstr_status s false false _ _ 0 _
  case strSimd => exact vectorInstr_status s true false _ _ 0 _
  case ldpSimd => exact vectorInstr_status s false true _ _ _ _
  case stpSimd => exact vectorInstr_status s true true _ _ _ _
  case simdLdSt1Multi => exact structure_status ..
  · exact ldr_status ..
  · exact str_status ..
  · exact ldp_status ..
  · exact stp_status ..
  · exact ld1r_status ..

/-- Accesses that pass the SP guard and reach a scalar memory operation. -/
private def faultingMemoryEvents (i : Arm64.Instr) (s : Arm64.State) : List (Ev 64) :=
  match i with
  | .ldr _ size _ _ addr =>
    if Arm64.checkAddrSPAligned s addr then [.rd (A64.ea s addr) size.bytes] else []
  | .str size _ addr =>
    if Arm64.checkAddrSPAligned s addr then [.wr (A64.ea s addr) size.bytes] else []
  | .simdLd1r _ size rn _ _ _ =>
    if Arm64.checkRegSPAligned s rn then [.rd (s.readReg64 rn) (Arm64.MemWidth.ofBits size).bytes] else []
  | _ => []

private theorem memory_run {i : Arm64.Instr} {ops : List Op} (hi : memoryBody i = some ops)
    (s : Arm64.State) :
    MOp.run sem ops (view s) = if (memoryEffects i s).1 then
      (.ok (view (A64.exec i s)), (memoryEffects i s).2) else (.fault, faultingMemoryEvents i s) := by
  cases i <;> simp only [memoryBody, Option.some.injEq] at hi <;> try contradiction
  all_goals subst ops
  case ldrSimd => exact run_vectorInstr s false false _ _ 0 _
  case strSimd => exact run_vectorInstr s true false _ _ 0 _
  case ldpSimd => exact run_vectorInstr s false true _ _ _ _
  case stpSimd => exact run_vectorInstr s true true _ _ _ _
  case simdLdSt1Multi => exact run_vectorStructure ..
  · exact run_load ..
  · exact run_store ..
  · exact run_loadPair ..
  · exact run_storePair ..
  · exact run_replicateLoad ..

private theorem memory_perm {i : Arm64.Instr} {ops : List Op} (hi : memoryBody i = some ops)
    (s : Arm64.State) (P : Perm) :
    InstrOk P i s ↔ ∀ e ∈ (memoryEffects i s).2, e.allowedBy P := by
  cases i <;> simp only [memoryBody] at hi <;> try contradiction
  case ldrSimd => exact vectorInstr_perm s P false false _ _ 0 _
  case strSimd => exact vectorInstr_perm s P true false _ _ 0 _
  case ldpSimd => exact vectorInstr_perm s P false true _ _ _ _
  case stpSimd => exact vectorInstr_perm s P true true _ _ _ _
  case simdLdSt1Multi => exact vectorStructure_perm ..
  case ldp => exact loadPair_perm ..
  case stp => exact storePair_perm ..
  all_goals
    simp only [memoryEffects, List.mem_singleton]
    exact ⟨fun hp _ he => he ▸ hp, fun hp => hp _ rfl⟩

/-- The exact result of an available lowering. On success the trace carries all
ordinary accesses. The scalar memory operations fail before any access. -/
theorem run_lower {i : Arm64.Instr} {ops : List Op} (h : lower i = some ops) (s : Arm64.State) :
    ∃ trace : List (Ev 64),
      MOp.run sem ops (view s) =
        (if (execute i s).isSome then .ok (view (A64.exec i s)) else .fault, trace) ∧
      ((execute i s).isSome = true →
        ∀ P : Perm, InstrOk P i s ↔ ∀ e ∈ trace, e.allowedBy P) := by
  cases hmix : mixedOp? i with
  | some op =>
    simp [lower, hmix] at h
    subst ops
    have hi : op.val = i := by
      unfold mixedOp? at hmix
      split at hmix
      · exact congrArg Subtype.val (Option.some.inj hmix).symm
      · contradiction
    rw [running_run]
    by_cases hs : s.status = .Running
    · rw [ite_eq_left hs, run_mixed op s hs, hi]
      refine ⟨[], ?_, fun _ P => ?_⟩
      · by_cases ht : (A64.exec i s).status = .Running <;> simp [execute, hs, ht]
      · have hp := mixed_perm op s P
        rw [hi] at hp
        simpa using hp
    · exact ⟨[], by simp [execute, hs], by simp [execute, hs]⟩
  | none =>
    cases hm : memoryBody i with
    | none =>
      cases hv : vectorOp? i with
      | none =>
        cases hb : body i with
        | none => simp [lower, hmix, hm, hv, hb] at h
        | some code =>
          simp [lower, hmix, hm, hv, hb] at h
          subst ops
          refine ⟨[], ?_, ?_⟩
          · rw [running_run, body_run hb]
            by_cases hs : s.status = .Running <;> simp [execute, body_status hb s, hs]
          · intro _ P
            simpa using body_perm hb P s
      | some op =>
        simp [lower, hmix, hm, hv] at h
        subst ops
        have hi : op.val = i := by
          unfold vectorOp? at hv
          split at hv
          · exact congrArg Subtype.val (Option.some.inj hv).symm
          · contradiction
        rw [running_run]
        by_cases hs : s.status = .Running
        · rw [ite_eq_left hs, run_vector op s hs, hi]
          refine ⟨[], ?_, fun _ P => ?_⟩
          · by_cases ht : (A64.exec i s).status = .Running <;> simp [execute, hs, ht]
          · have hp := vector_perm op s P
            rw [hi] at hp
            simpa using hp
        · exact ⟨[], by simp [execute, hs], by simp [execute, hs]⟩
    | some code =>
      simp [lower, hmix, hm] at h
      subst ops
      rw [running_run]
      by_cases hs : s.status = .Running
      · simp only [hs, ↓reduceIte, memory_run hm, execute, memory_status hm, true_and]
        by_cases ha : (memoryEffects i s).1 = true
        · exact ⟨(memoryEffects i s).2, by simp [ha], fun _ P => memory_perm hm s P⟩
        · exact ⟨faultingMemoryEvents i s, by simp [ha], by simp [ha]⟩
      · exact ⟨[], by simp [hs, execute], by simp [hs, execute]⟩

def isa : IsaLowering 64 where
  State := Arm64.State
  Instr := Arm64.Instr
  R := Slot
  X := Opaque
  A := Arm64.State
  I := sem
  view := view
  unview := unview
  unview_view := unview_view
  exec := execute
  InstrOk := InstrOk
  handoff := fun _ _ => none
  lower := lower
  lower_exact i _ s h := by
    obtain ⟨_, hr, _⟩ := run_lower h s
    rw [hr]
    by_cases hs : s.status = .Running ∧ (A64.exec i s).status = .Running <;>
      simp [execute, hs, Out.toOption]
  lower_access i _ s P h hnf := by
    obtain ⟨_, hr, hp⟩ := run_lower h s
    rw [hr] at hnf ⊢
    by_cases hx : (execute i s).isSome = true
    · simpa using hp hx P
    · simp [hx] at hnf
  lower_sys _ _ s h := by
    obtain ⟨_, hr, _⟩ := run_lower h s
    rw [hr]
    split <;> rfl

/-- Reflect a successful, permitted ordinary run back to the native state and step checks. -/
theorem ordinary_of_run {i : Arm64.Instr} {s : Arm64.State} {ops : List Op}
    {t : MState 64 Slot Arm64.State} {es : List (Ev 64)} (P : Perm)
    (hl : lower i = some ops) (hx : MOp.run sem ops (view s) = (.ok t, es))
    (ha : ∀ e ∈ es, e.allowedBy P) :
    InstrOk P i s ∧ (A64.exec i s).status = .Running ∧ A64.exec i s = unview t := by
  have hfst : (isa.runAt i ops s).1 = .ok t := congrArg Prod.fst hx
  have hok := (isa.lower_access_ok P hl hfst).mpr (by
    change ∀ e ∈ (MOp.run sem ops (view s)).2, e.allowedBy P
    rw [hx]
    exact ha)
  have he := isa.exec_of_run_ok hl hfst
  change execute i s = some (unview t) at he
  unfold execute at he
  split at he
  · rename_i hr
    exact ⟨hok, hr.2, Option.some.inj he⟩
  · contradiction

end NoCompiler.A64.Lower
