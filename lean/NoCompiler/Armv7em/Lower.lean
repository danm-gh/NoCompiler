import NoCompiler.Armv7em.Machine
import NoCompiler.Shared.MOp
import NoCompiler.Shared.AccessTrace

namespace NoCompiler.Armv7em

open Shared

namespace Lower

abbrev Aux := BitVec 8 × Bool
abbrev Reg := Option Reg4

inductive Opaque where
  | advanceIT
  | itDecision (branch : Bool)
  | itActive
  | setIT (bits : BitVec 8)
  | condValue (cond : Cond)

/-- Store the register file verbatim. Pipeline reads of PC can use the separate pc field. -/
def view (s : State) : MState 32 Reg Aux :=
  { reg := fun r => r.elim 0 s.regs, mem := s.mem,
    flags := ⟨s.flagN, s.flagZ, s.flagC, s.flagV, s.flagQ⟩,
    pc := s.pc, aux := (s.itState, s.halted) }

def unview (s : MState 32 Reg Aux) : State :=
  { regs := fun r => s.reg (some r), mem := s.mem, pc := s.pc, flagN := s.flags.n, flagZ := s.flags.z,
    flagC := s.flags.c, flagV := s.flags.v, flagQ := s.flags.q, itState := s.aux.1,
    halted := s.aux.2 }

private theorem unview_view (s : State) : unview (view s) = s := by cases s; rfl

def sem : OpSem 32 Reg Opaque Aux where
  opSem x _ flags aux := match x with
    | .advanceIT =>
      let it := aux.1
      let next := if (it.toNat &&& 0xF) != 0 then State.itAdvance it else it
      ([], flags, (next, aux.2))
    | .itDecision branch =>
      let mask := aux.1.toNat &&& 0xF
      let cond := BitVec.ofNat 4 (aux.1.toNat >>> 4)
      let decision : Word32 :=
        if mask = 0 then 0
        else if branch && mask != 8 then 2
        else if condHolds cond flags.n flags.z flags.c flags.v then 0 else 1
      ([decision], flags, aux)
    | .itActive =>
      ([if aux.1.toNat &&& 0xF = 0 then 0 else 1], flags, aux)
    | .setIT bits => ([], flags, (bits, aux.2))
    | .condValue cond =>
      ([if condHolds cond flags.n flags.z flags.c flags.v then 1 else 0], flags, aux)

abbrev Op := MOp 32 Reg Opaque

private def fallthrough (width : Nat) : List Op :=
  [.setPc (.bin .add .pc (.lit (BitVec.ofNat 32 width))), .opaque .advanceIT [] []]

private def enterIT (firstCond : Cond) (mask : BitVec 4) : List Op :=
  [.opaque .itActive [none] [],
   .guard (.eq (.reg none) (.lit 0#32)),
   .guard (if firstCond = 0xF#4 ∨ mask = 0#4 then .not .tt else .tt),
   .setPc (.bin .add .pc (.lit 2#32)),
   .opaque (.setIT (firstCond ++ mask)) [] [],
   .setReg none (.lit 0#32)]

private def withIT (isBranch : Bool) (width : Nat) (body : List Op) : List Op :=
  let scratch : VExp 32 Reg := .reg none
  [.opaque (.itDecision isBranch) [none] [],
   .guard (.not (.eq scratch (.lit 2#32))),
   .ite (.eq scratch (.lit 1#32)) (fallthrough width) body,
   .setReg none (.lit 0#32)]

private def branch (imm : Int) (width : Nat) : List Op :=
  let target := VExp.bin .add (.bin .add .pc (.lit 4#32)) (.lit (BitVec.ofInt 32 imm))
  withIT true width [.guard (.eq (.bin .and target (.lit 1#32)) (.lit 0#32)), .setPc target,
    .opaque .advanceIT [] []]

private def readReg (r : Reg4) : VExp 32 Reg :=
  if r = Reg4.pc then .bin .add .pc (.lit 4#32) else .reg (some r)

private def outsideIT : List Op :=
  [.opaque .itActive [none] [], .guard (.eq (.reg none) (.lit 0#32))]

private def conditionalJump (cond : CExp 32 Reg) (offset : Word32) (width : Nat) : Op :=
  let target := VExp.bin .add (.bin .add .pc (.lit 4#32)) (.lit offset)
  .ite cond [.guard (.eq (.bin .and target (.lit 1#32)) (.lit 0#32)), .setPc target]
    [.setPc (.bin .add .pc (.lit (BitVec.ofNat 32 width)))]

private def conditionalBranch (cond : Cond) (imm : Int) (width : Nat) : List Op :=
  outsideIT ++ [.opaque (.condValue cond) [none] [],
    conditionalJump (.eq (.reg none) (.lit 1#32)) (BitVec.ofInt 32 imm) width, .setReg none (.lit 0#32)]

private def compareBranch (nz : Bool) (rn : Reg4) (imm : Nat) : List Op :=
  let zero := CExp.eq (readReg rn) (.lit 0#32)
  outsideIT ++ [conditionalJump (if nz then .not zero else zero) (BitVec.ofNat 32 imm) 2,
    .setReg none (.lit 0#32)]

private def moveImmediate (rd : Reg4) (value : Word32) (setFlags suppress : Bool)
    (carry : Option Bool) (width : Nat) : List Op :=
  let cin := match carry with
    | none => CExp.flag .c
    | some b => if b then .tt else .not .tt
  let flags : Op := .setFlags (.nzc (.lit value) cin)
  let flagOps :=
    if !setFlags then []
    else if !suppress then [flags]
    else [.opaque .itActive [none] [],
      .ite (.eq (.reg none) (.lit 0#32)) [flags] []]
  withIT false width
    ([.guard (if rd = Reg4.pc then .not .tt else .tt), .setReg (some rd) (.lit value)] ++
      flagOps ++ fallthrough width)

private def adr (rd : Reg4) (imm : Int) (width : Nat) : List Op :=
  let base := VExp.bin .and (readReg Reg4.pc) (.lit 0xfffffffc#32)
  let value := VExp.bin .add base (.lit (BitVec.ofInt 32 imm))
  withIT false width
    (.guard (if rd = Reg4.pc then .not .tt else .tt) ::
      .setReg (some rd) value :: fallthrough width)

def literalAddress (imm : Int) : VExp 32 Reg :=
  .bin .add (.bin .and (readReg Reg4.pc) (.lit 0xfffffffc#32)) (.lit (BitVec.ofInt 32 imm))

private def loadLiteral (size : MemWidth) (signed : Bool) (rt : Reg4) (imm : Int)
    (width : Nat) : List Op :=
  withIT false width
    (.load (some rt) ⟨size.bytes, size.bytes, signed⟩ (literalAddress imm) :: fallthrough width)

private def addresses (rn : Reg4) : AddrMode → VExp 32 Reg × Option (VExp 32 Reg)
  | .off imm => (.bin .add (readReg rn) (.lit (BitVec.ofInt 32 imm)), none)
  | .pre imm =>
    let ea := VExp.bin .add (readReg rn) (.lit (BitVec.ofInt 32 imm))
    (ea, some ea)
  | .post imm => (readReg rn, some (.bin .add (readReg rn) (.lit (BitVec.ofInt 32 imm))))
  | .reg rm shift =>
    let index := VExp.bin .shl (readReg rm) (.lit (BitVec.ofNat 32 (min shift 32)))
    (.bin .add (readReg rn) index, none)

private def store (size : MemWidth) (rt rn : Reg4) (mode : AddrMode) (width : Nat) : List Op :=
  let (addr, wb) := addresses rn mode
  let wbGuard := match wb with
    | some e => if rn = Reg4.sp then [.guard (.eq (.bin .and e (.lit 3#32)) (.lit 0#32))] else []
    | none => []
  let writeback := match wb with
    | some e => if rn = Reg4.pc then [] else [.setReg (some rn) e]
    | none => []
  withIT false width
    (wbGuard ++ [.guard (if rt = Reg4.pc then .not .tt else .tt),
      .store ⟨size.bytes, size.bytes, false⟩ addr (readReg rt)] ++ writeback ++ fallthrough width)

private def loadReg (size : MemWidth) (signed : Bool) (rt rn : Reg4) (mode : AddrMode)
    (width : Nat) : List Op :=
  let (addr, wb) := addresses rn mode
  let wbGuard := match wb with
    | some e => if rn = Reg4.sp then [.guard (.eq (.bin .and e (.lit 3#32)) (.lit 0#32))] else []
    | none => []
  let writeback := match wb with
    | some e => if rn = Reg4.pc then [] else [.setReg (some rn) e]
    | none => []
  withIT false width
    (wbGuard ++ [.load none ⟨size.bytes, size.bytes, signed⟩ addr] ++ writeback ++
      [.setReg (some rt) (.reg none)] ++ fallthrough width)

private def fromDual : DualMode → AddrMode
  | .off imm => .off imm
  | .pre imm => .pre imm
  | .post imm => .post imm

private def storeDual (rt rt2 rn : Reg4) (mode : DualMode) : List Op :=
  let (addr, wb) := addresses rn (fromDual mode)
  let writeback := match wb with
    | some e => if rn = Reg4.pc then [] else [.setReg (some rn) e]
    | none => []
  let second := VExp.bin .add addr (.lit 4#32)
  withIT false 4
    ([.guard (if rt = Reg4.pc ∨ rt2 = Reg4.pc then .not .tt else .tt),
      .store ⟨4, 4, false⟩ addr (readReg rt),
      .store ⟨4, 1, false⟩ second (readReg rt2)] ++ writeback ++ fallthrough 4)

private def loadDual (rt rt2 rn : Reg4) (mode : DualMode) : List Op :=
  let addr := (addresses rn (fromDual mode)).1
  let ea : VExp 32 Reg := .reg none
  let wb := match mode with
    | .off _ => none
    | .pre _ => some ea
    | .post imm => some (.bin .add ea (.lit (BitVec.ofInt 32 imm)))
  let writeback := match wb with
    | some value =>
      if rn = Reg4.pc ∨ rn = rt ∨ rn = rt2 then [] else [.setReg (some rn) value]
    | none => []
  withIT false 4
    ([.guard (if rt = Reg4.pc ∨ rt2 = Reg4.pc ∨ rt = rt2 then .not .tt else .tt),
      .setReg none addr,
      .load (some rt) ⟨4, 4, false⟩ ea,
      .load (some rt2) ⟨4, 1, false⟩ (.bin .add ea (.lit 4#32))] ++ writeback ++ fallthrough 4)

def lower : Instr → Option (List Op)
  | .nop width => some (fallthrough width)
  | .it firstCond mask => some (enterIT firstCond mask)
  | .b imm width => some (branch imm width)
  | .bCond cond imm width => some (conditionalBranch cond imm width)
  | .cbz nz rn imm => some (compareBranch nz rn imm)
  | .movImm rd value sf sup carry width => some (moveImmediate rd value sf sup carry width)
  | .mvnImm rd value sf carry => some (moveImmediate rd (~~~value) sf false carry 4)
  | .adr rd imm width => some (adr rd imm width)
  | .ldrLit size signed rt imm width =>
    if rt = Reg4.pc ∨ rt = Reg4.sp then none else some (loadLiteral size signed rt imm width)
  | .ldr size signed rt rn mode width =>
    if rt = Reg4.pc ∨ rt = Reg4.sp then none else some (loadReg size signed rt rn mode width)
  | .str size rt rn mode width => some (store size rt rn mode width)
  | .strd rt rt2 rn mode => some (storeDual rt rt2 rn mode)
  | .ldrd rt rt2 rn mode => some (loadDual rt rt2 rn mode)
  | _ => none

private theorem nop_run (width : Nat) (s : State) :
    MOp.run sem (fallthrough width) (view s) =
      (.ok (view ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT)), []) := by
  simp [fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, BinOp.eval, seqR,
    MState.setRegs, sem, view, State.setPc, State.advanceIT, State.inITBlock]
  split <;> simp

private theorem nop_exec (prof : Profile) (width : Nat) (s : State) :
    exec prof (.nop width) s = some ((s.setPc (s.pc + BitVec.ofNat 32 width)).advanceIT) := by
  simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

private theorem nop_ok (prof : Profile) (P : Perm32) (width : Nat) (s : State) :
    InstrOk prof P (.nop width) s := by
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch]

private theorem enterIT_run (prof : Profile) (firstCond : Cond) (mask : BitVec 4) (s : State) :
    MOp.run sem (enterIT firstCond mask) (view s) =
      ((exec prof (.it firstCond mask) s).elim .fault (fun s' => .ok (view s')), []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hfc : firstCond = 0xF#4 <;>
  by_cases hmask : mask = 0#4 <;>
  simp [enterIT, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval,
    seqR, MState.setReg, MState.setRegs, sem, view, exec, Instr.feature, Profile.allowsFeature,
    itIllegal, State.inITBlock, spWriteGuard, Instr.width, hzero, hfc, hmask] <;>
  funext r <;> cases r <;> simp

private theorem enterIT_ok (prof : Profile) (P : Perm32) (firstCond : Cond) (mask : BitVec 4)
    (s : State) (hex : exec prof (.it firstCond mask) s ≠ none) :
    InstrOk prof P (.it firstCond mask) s := by
  cases hi : s.inITBlock
  · simp [InstrOk, access, Instr.feature, Profile.allowsFeature, hi]
  · simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, hi] at hex

private theorem lowBit_clear (a : Addr32) : ((a &&& 1#32) == 0#32) = !a.getLsbD 0 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases a.getLsbD 0 <;> rfl

private theorem branch_run (prof : Profile) (imm : Int) (width : Nat) (s : State) :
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

private theorem branch_ok (prof : Profile) (P : Perm32) (imm : Int) (width : Nat) (s : State)
    (hex : exec prof (.b imm width) s ≠ none) : InstrOk prof P (.b imm width) s := by
  by_cases hi : s.inITBlock = true <;>
  by_cases hl : s.lastInITBlock = true <;>
  by_cases hc : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true <;>
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, hi, hl, hc] <;>
  simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, hi, hl] at hex

private theorem conditionalBranch_run (prof : Profile) (cond : Cond) (imm : Int)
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

private theorem compareBranch_run (prof : Profile) (nz : Bool) (rn : Reg4)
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

private theorem conditionalBranch_ok (prof : Profile) (P : Perm32) (cond : Cond) (imm : Int)
    (width : Nat) (s : State) (hex : exec prof (.bCond cond imm width) s ≠ none) :
    InstrOk prof P (.bCond cond imm width) s := by
  cases hi : s.inITBlock
  · simp [InstrOk, access, Instr.feature, Profile.allowsFeature, hi]
  · simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, hi] at hex

private theorem compareBranch_ok (prof : Profile) (P : Perm32) (nz : Bool) (rn : Reg4)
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

private theorem moveImmediate_run (rd : Reg4) (value : Word32) (sf sup : Bool)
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

private theorem movImm_exec (prof : Profile) (rd : Reg4) (value : Word32) (sf sup : Bool)
    (carry : Option Bool) (width : Nat) (s : State) :
    exec prof (.movImm rd value sf sup carry width) s = moveResult rd value sf sup carry width s := by
  simp [exec, moveResult, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

private theorem mvnImm_exec (prof : Profile) (rd : Reg4) (value : Word32) (sf : Bool)
    (carry : Option Bool) (s : State) :
    exec prof (.mvnImm rd value sf carry) s = moveResult rd (~~~value) sf false carry 4 s := by
  simp [exec, moveResult, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch,
    spWriteGuard, Instr.width]

private theorem adr_run (prof : Profile) (rd : Reg4) (imm : Int) (width : Nat) (s : State) :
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

private theorem adr_ok (prof : Profile) (P : Perm32) (rd : Reg4) (imm : Int)
    (width : Nat) (s : State) : InstrOk prof P (.adr rd imm width) s := by
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch]

theorem loadVal_eq (size : MemWidth) (signed : Bool) (m : Addr32 → Byte) (a : Addr32) :
    loadVal m ⟨size.bytes, size.bytes, signed⟩ a = loadMemVal m a size signed := by
  cases size <;> cases signed <;> simp [loadVal, MemWidth.bytes, loadMemVal, read8, read16, read32]

private def literalTrace (size : MemWidth) (imm : Int) (s : State) : List (Ev 32) :=
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then []
  else [.rd (alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm) size.bytes]

private theorem loadLiteral_run (prof : Profile) (size : MemWidth) (signed : Bool)
    (rt : Reg4) (imm : Int) (width : Nat) (s : State) (hpc : rt ≠ Reg4.pc) (hsp : rt ≠ Reg4.sp) :
    MOp.run sem (loadLiteral size signed rt imm width) (view s) =
      ((exec prof (.ldrLit size signed rt imm width) s).elim .fault (fun s' => .ok (view s')),
       if (exec prof (.ldrLit size signed rt imm width) s).isSome then literalTrace size imm s else []) := by
  have hpcVal : rt.val ≠ 15 := fun h => hpc (Fin.ext h)
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hal : (alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm).toNat % size.bytes = 0 <;>
  simp [alignDown4] at hal <;>
  simp [loadLiteral, literalAddress, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg,
    literalTrace, exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, State.currentCond,
    State.inITBlock, State.setPc, State.setReg, State.advanceIT, spWriteGuard, spWriteOk, Instr.width,
    aligned32, alignDown4, loadVal_eq, hzero, hcond, hpc, hpcVal, hsp, hal] <;>
  funext r <;> cases r <;> simp

private theorem loadLiteral_ok (prof : Profile) (P : Perm32) (size : MemWidth) (signed : Bool)
    (rt : Reg4) (imm : Int) (width : Nat) (s : State) (hpc : rt ≠ Reg4.pc) :
    InstrOk prof P (.ldrLit size signed rt imm width) s ↔
      ∀ e ∈ literalTrace size imm s, e.allowedBy P := by
  have hpcVal : rt.val ≠ 15 := fun h => hpc (Fin.ext h)
  by_cases hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch,
    literalTrace, hskip, Ev.allowedBy, hpcVal]

private def storeTrace (size : MemWidth) (rn : Reg4) (mode : AddrMode) (s : State) : List (Ev 32) :=
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then []
  else [.wr (evalAddrMode s rn mode).1 size.bytes]

private theorem shift_clamped (v : Word32) (shift : Nat) :
    v <<< (min shift 32 % 4294967296) = v <<< shift := by
  rw [Nat.mod_eq_of_lt (by have := Nat.min_le_right shift 32; omega)]
  rcases Nat.le_total shift 32 with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, BitVec.shiftLeft_eq_zero (by decide), BitVec.shiftLeft_eq_zero h]

set_option maxHeartbeats 600000 in
private theorem store_run (prof : Profile) (size : MemWidth) (rt rn : Reg4)
    (mode : AddrMode) (width : Nat) (s : State) :
    MOp.run sem (store size rt rn mode width) (view s) =
      ((exec prof (.str size rt rn mode width) s).elim .fault (fun s' => .ok (view s')),
       if (exec prof (.str size rt rn mode width) s).isSome then storeTrace size rn mode s else []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hrt : rt = Reg4.pc <;>
  by_cases hrn : rn = Reg4.pc <;>
  by_cases hal : (evalAddrMode s rn mode).1.toNat % size.bytes = 0 <;>
  by_cases hwb : (evalAddrMode s rn mode).2.all (spWriteOk rn) = true <;>
  cases mode <;>
  simp [evalAddrMode, State.reg, hrn, -BitVec.toNat_shiftLeft, -BitVec.toNat_add,
    -BitVec.shiftLeft_add_distrib] at hal <;>
  simp [evalAddrMode, State.reg, spWriteOk, hrn] at hwb <;>
  simp [store, addresses, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg,
    storeTrace, exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, State.currentCond,
    State.inITBlock, State.reg, State.setMem, State.setPc, State.setReg, State.advanceIT, spWriteGuard,
    spWriteOk, Instr.width, evalAddrMode, aligned32, hzero, hcond, hrt, hrn, hal, shift_clamped,
    -BitVec.toNat_shiftLeft, -BitVec.toNat_add, -BitVec.shiftLeft_add_distrib] <;>
  try (funext r; cases r <;> simp [Option.elim])
  all_goals
    by_cases hsp : rn = Reg4.sp
    <;> simp_all [MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval,
      seqR, MState.setReg, MState.setRegs, Option.elim, shift_clamped,
      -BitVec.toNat_shiftLeft, -BitVec.toNat_add, -BitVec.shiftLeft_add_distrib]
    <;> try (funext r; cases r <;> simp_all)
  all_goals
    rename_i rm shift
    by_cases hrm : rm = Reg4.pc <;>
      simp_all [VExp.eval, BinOp.eval, seqR, shift_clamped, -BitVec.toNat_shiftLeft,
        -BitVec.toNat_add, -BitVec.shiftLeft_add_distrib] <;>
      try (funext r; cases r <;> simp_all)

private theorem store_ok (prof : Profile) (P : Perm32) (size : MemWidth) (rt rn : Reg4)
    (mode : AddrMode) (width : Nat) (s : State) :
    InstrOk prof P (.str size rt rn mode width) s ↔
      ∀ e ∈ storeTrace size rn mode s, e.allowedBy P := by
  by_cases hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch,
    storeTrace, hskip, Ev.allowedBy]

private def loadRegTrace (size : MemWidth) (rn : Reg4) (mode : AddrMode) (s : State) : List (Ev 32) :=
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then []
  else [.rd (evalAddrMode s rn mode).1 size.bytes]

set_option maxHeartbeats 650000 in
private theorem loadReg_run (prof : Profile) (size : MemWidth) (signed : Bool) (rt rn : Reg4)
    (mode : AddrMode) (width : Nat) (s : State) (hpc : rt ≠ Reg4.pc) (hsp : rt ≠ Reg4.sp) :
    MOp.run sem (loadReg size signed rt rn mode width) (view s) =
      ((exec prof (.ldr size signed rt rn mode width) s).elim .fault (fun s' => .ok (view s')),
       if (exec prof (.ldr size signed rt rn mode width) s).isSome then loadRegTrace size rn mode s else []) := by
  have hpcVal : rt.val ≠ 15 := fun he => hpc (Fin.ext he)
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hrn : rn = Reg4.pc <;>
  by_cases hal : (evalAddrMode s rn mode).1.toNat % size.bytes = 0 <;>
  by_cases hwb : (evalAddrMode s rn mode).2.all (spWriteOk rn) = true <;>
  cases mode <;>
  simp [evalAddrMode, State.reg, hrn, -BitVec.toNat_shiftLeft, -BitVec.toNat_add,
    -BitVec.shiftLeft_add_distrib] at hal <;>
  simp [evalAddrMode, State.reg, spWriteOk, hrn] at hwb <;>
  simp [loadReg, addresses, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg,
    loadRegTrace, exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, State.currentCond,
    State.inITBlock, State.reg, State.setPc, State.setReg, State.advanceIT, spWriteGuard,
    spWriteOk, Instr.width, evalAddrMode, aligned32, hzero, hcond, hpc, hpcVal, hsp, hrn, hal, shift_clamped,
    loadVal_eq, -BitVec.toNat_shiftLeft, -BitVec.toNat_add, -BitVec.shiftLeft_add_distrib] <;>
  try (funext r; cases r <;> simp [Option.elim])
  all_goals
    by_cases hbaseSp : rn = Reg4.sp
    <;> simp_all [MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval, BinOp.eval,
      seqR, MState.setReg, MState.setRegs, Option.elim, loadVal_eq,
      -BitVec.toNat_shiftLeft, -BitVec.toNat_add, -BitVec.shiftLeft_add_distrib]
    <;> try (funext r; cases r <;> simp_all)
  all_goals
    rename_i rm shift
    by_cases hrm : rm = Reg4.pc <;>
      simp_all [VExp.eval, BinOp.eval, loadVal_eq, -BitVec.toNat_shiftLeft,
        -BitVec.toNat_add, -BitVec.shiftLeft_add_distrib] <;>
      try (funext r; cases r <;> simp_all)

private theorem loadReg_ok (prof : Profile) (P : Perm32) (size : MemWidth) (signed : Bool)
    (rt rn : Reg4) (mode : AddrMode) (width : Nat) (s : State) (hpc : rt ≠ Reg4.pc) :
    InstrOk prof P (.ldr size signed rt rn mode width) s ↔
      ∀ e ∈ loadRegTrace size rn mode s, e.allowedBy P := by
  have hpcVal : rt.val ≠ 15 := fun he => hpc (Fin.ext he)
  by_cases hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch,
    loadRegTrace, hskip, Ev.allowedBy, hpcVal]

private def dualTrace (rn : Reg4) (mode : DualMode) (s : State) : List (Ev 32) :=
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then []
  else
    let ea := (evalDualMode s rn mode).1
    [.wr ea 4, .wr (ea + 4#32) 4]

set_option maxHeartbeats 500000 in
private theorem storeDual_run (prof : Profile) (rt rt2 rn : Reg4) (mode : DualMode) (s : State) :
    MOp.run sem (storeDual rt rt2 rn mode) (view s) =
      ((exec prof (.strd rt rt2 rn mode) s).elim .fault (fun s' => .ok (view s')),
       if (exec prof (.strd rt rt2 rn mode) s).isSome then dualTrace rn mode s else []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hrt : rt = Reg4.pc <;>
  by_cases hrt2 : rt2 = Reg4.pc <;>
  by_cases hrn : rn = Reg4.pc <;>
  by_cases hal : (evalDualMode s rn mode).1.toNat % 4 = 0 <;>
  cases mode <;>
  simp [evalDualMode, State.reg, hrn] at hal <;>
  simp [storeDual, fromDual, addresses, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg,
    dualTrace, exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, State.currentCond,
    State.inITBlock, State.reg, State.setMem, State.setPc, State.setReg, State.advanceIT, spWriteGuard,
    Instr.width, evalDualMode, aligned32, Nat.mod_one, hzero, hcond, hrt, hrt2, hrn, hal] <;>
  funext r <;> cases r <;> simp [Option.elim]

private theorem storeDual_ok (prof : Profile) (P : Perm32) (rt rt2 rn : Reg4) (mode : DualMode)
    (s : State) : InstrOk prof P (.strd rt rt2 rn mode) s ↔
      ∀ e ∈ dualTrace rn mode s, e.allowedBy P := by
  let a := (evalDualMode s rn mode).1
  have hsplit := Ev.write_append P a 4 4
  by_cases hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, dualTrace, hskip]
  · simpa [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, dualTrace,
      hskip, Ev.allowedBy, a] using hsplit

private def dualReadTrace (rn : Reg4) (mode : DualMode) (s : State) : List (Ev 32) :=
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then []
  else
    let ea := (evalDualMode s rn mode).1
    [.rd ea 4, .rd (ea + 4#32) 4]

set_option maxHeartbeats 600000 in
private theorem loadDual_run (prof : Profile) (rt rt2 rn : Reg4) (mode : DualMode) (s : State) :
    MOp.run sem (loadDual rt rt2 rn mode) (view s) =
      ((exec prof (.ldrd rt rt2 rn mode) s).elim .fault (fun s' => .ok (view s')),
       if (exec prof (.ldrd rt rt2 rn mode) s).isSome then dualReadTrace rn mode s else []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hrt : rt = Reg4.pc <;>
  by_cases hrt2 : rt2 = Reg4.pc <;>
  by_cases heq : rt = rt2 <;>
  by_cases hrn : rn = Reg4.pc <;>
  by_cases hal : (evalDualMode s rn mode).1.toNat % 4 = 0 <;>
  cases mode <;>
  simp [evalDualMode, State.reg, hrn] at hal <;>
  simp [loadDual, fromDual, addresses, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, CExp.eval, BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg,
    dualReadTrace, exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, State.currentCond,
    State.inITBlock, State.reg, State.setPc, State.setReg, State.advanceIT, spWriteGuard,
    Instr.width, evalDualMode, aligned32, Nat.mod_one, loadVal, read32, hzero, hcond, hrt, hrt2, heq, hrn, hal] <;>
  try (funext r; cases r <;> simp [Option.elim])
  all_goals
    by_cases ha : rn = rt <;> by_cases hb : rn = rt2 <;>
    simp_all [MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, BinOp.eval, seqR, MState.setReg,
      MState.setRegs, Option.elim] <;>
    funext r <;> cases r <;> simp_all <;> split <;> simp_all

private theorem loadDual_ok (prof : Profile) (P : Perm32) (rt rt2 rn : Reg4) (mode : DualMode)
    (s : State) : InstrOk prof P (.ldrd rt rt2 rn mode) s ↔
      ∀ e ∈ dualReadTrace rn mode s, e.allowedBy P := by
  let a := (evalDualMode s rn mode).1
  have hsplit := Ev.read_append P a 4 4
  by_cases hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, dualReadTrace, hskip]
  · simpa [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, dualReadTrace,
      hskip, Ev.allowedBy, a] using hsplit

private theorem outcome (prof : Profile) (i : Instr) (ops : List Op) (s : State)
    (hl : lower i = some ops) :
    (MOp.run sem ops (view s)).1 = (exec prof i s).elim .fault (fun s' => .ok (view s')) := by
  cases i <;> simp [lower] at hl
  case nop width => subst ops; rw [nop_run, nop_exec]; rfl
  case it firstCond mask => subst ops; rw [enterIT_run prof]
  case b imm width => subst ops; rw [branch_run prof]
  case bCond cond imm width => subst ops; rw [conditionalBranch_run prof]
  case cbz nz rn imm => subst ops; rw [compareBranch_run prof]
  case movImm rd value sf sup carry width =>
    subst ops
    rw [moveImmediate_run, movImm_exec]
  case mvnImm rd value sf carry =>
    subst ops
    rw [moveImmediate_run, mvnImm_exec]
  case adr rd imm width => subst ops; rw [adr_run prof]
  case ldrLit size signed rt imm width =>
    obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
    rw [loadLiteral_run prof _ _ _ _ _ _ hpc hsp]
  case ldr size signed rt rn mode width =>
    obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
    rw [loadReg_run prof _ _ _ _ _ _ _ hpc hsp]
  case str size rt rn mode width => subst ops; rw [store_run prof]
  case strd rt rt2 rn mode => subst ops; rw [storeDual_run prof]
  case ldrd rt rt2 rn mode => subst ops; rw [loadDual_run prof]

/-- Shared lowering for the opcode classes with an established exact correspondence. -/
def isa (prof : Profile) : IsaLowering 32 where
  State := State
  Instr := Instr
  R := Reg
  X := Opaque
  A := Aux
  I := sem
  view := view
  unview := unview
  unview_view := unview_view
  exec := exec prof
  InstrOk := InstrOk prof
  handoff := fun _ _ => none
  lower := lower
  lower_exact := by
    intro i ops s hl
    rw [outcome prof i ops s hl]
    cases exec prof i s <;> rfl
  lower_access := by
    intro i ops s P hl hnf
    cases i <;> simp [lower] at hl
    case nop width =>
      subst ops
      rw [nop_run]
      simp [nop_ok]
    case b imm width =>
      subst ops
      rw [branch_run prof] at hnf ⊢
      have hex : exec prof (.b imm width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [branch_ok prof P imm width s hex]
    case bCond cond imm width =>
      subst ops
      rw [conditionalBranch_run prof] at hnf ⊢
      have hex : exec prof (.bCond cond imm width) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [conditionalBranch_ok prof P cond imm width s hex]
    case cbz nz rn imm =>
      subst ops
      rw [compareBranch_run prof] at hnf ⊢
      have hex : exec prof (.cbz nz rn imm) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [compareBranch_ok prof P nz rn imm s hex]
    case it firstCond mask =>
      subst ops
      rw [enterIT_run prof] at hnf ⊢
      have hex : exec prof (.it firstCond mask) s ≠ none := by
        intro he
        exact hnf (by rw [he]; rfl)
      simp [enterIT_ok prof P firstCond mask s hex]
    case movImm rd value sf sup carry width =>
      subst ops
      rw [moveImmediate_run]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case mvnImm rd value sf carry =>
      subst ops
      rw [moveImmediate_run]
      simp [InstrOk, access, Instr.feature, Instr.isBranch, Profile.allowsFeature]
    case adr rd imm width =>
      subst ops
      rw [adr_run prof]
      simp [adr_ok]
    case ldrLit size signed rt imm width =>
      obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
      rw [loadLiteral_run prof _ _ _ _ _ _ hpc hsp] at hnf ⊢
      cases hex : exec prof (.ldrLit size signed rt imm width) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using loadLiteral_ok prof P size signed rt imm width s hpc
    case ldr size signed rt rn mode width =>
      obtain ⟨⟨hpc, hsp⟩, rfl⟩ := hl
      rw [loadReg_run prof _ _ _ _ _ _ _ hpc hsp] at hnf ⊢
      cases hex : exec prof (.ldr size signed rt rn mode width) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using loadReg_ok prof P size signed rt rn mode width s hpc
    case str size rt rn mode width =>
      subst ops
      rw [store_run prof] at hnf ⊢
      cases hex : exec prof (.str size rt rn mode width) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using store_ok prof P size rt rn mode width s
    case strd rt rt2 rn mode =>
      subst ops
      rw [storeDual_run prof] at hnf ⊢
      cases hex : exec prof (.strd rt rt2 rn mode) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using storeDual_ok prof P rt rt2 rn mode s
    case ldrd rt rt2 rn mode =>
      subst ops
      rw [loadDual_run prof] at hnf ⊢
      cases hex : exec prof (.ldrd rt rt2 rn mode) s with
      | none => simp [hex] at hnf
      | some _ => simpa [hex] using loadDual_ok prof P rt rt2 rn mode s
  lower_sys := by
    intro i ops s hl
    rw [outcome prof i ops s hl]
    cases exec prof i s <;> rfl

end Lower
end NoCompiler.Armv7em
