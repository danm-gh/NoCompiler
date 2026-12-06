import NoCompiler.Armv7em.Machine
import NoCompiler.Shared.MOp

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

theorem unview_view (s : State) : unview (view s) = s := by cases s; rfl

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

def fallthrough (width : Nat) : List Op :=
  [.setPc (.bin .add .pc (.lit (BitVec.ofNat 32 width))), .opaque .advanceIT [] []]

def enterIT (firstCond : Cond) (mask : BitVec 4) : List Op :=
  [.opaque .itActive [none] [],
   .guard (.eq (.reg none) (.lit 0#32)),
   .guard (if firstCond = 0xF#4 ∨ mask = 0#4 then .not .tt else .tt),
   .setPc (.bin .add .pc (.lit 2#32)),
   .opaque (.setIT (firstCond ++ mask)) [] [],
   .setReg none (.lit 0#32)]

def withIT (isBranch : Bool) (width : Nat) (body : List Op) : List Op :=
  let scratch : VExp 32 Reg := .reg none
  [.opaque (.itDecision isBranch) [none] [],
   .guard (.not (.eq scratch (.lit 2#32))),
   .ite (.eq scratch (.lit 1#32)) (fallthrough width) body,
   .setReg none (.lit 0#32)]

def branch (imm : Int) (width : Nat) : List Op :=
  let target := VExp.bin .add (.bin .add .pc (.lit 4#32)) (.lit (BitVec.ofInt 32 imm))
  withIT true width [.guard (.eq (.bin .and target (.lit 1#32)) (.lit 0#32)), .setPc target,
    .opaque .advanceIT [] []]

def readReg (r : Reg4) : VExp 32 Reg :=
  if r = Reg4.pc then .bin .add .pc (.lit 4#32) else .reg (some r)

def outsideIT : List Op :=
  [.opaque .itActive [none] [], .guard (.eq (.reg none) (.lit 0#32))]

def conditionalJump (cond : CExp 32 Reg) (offset : Word32) (width : Nat) : Op :=
  let target := VExp.bin .add (.bin .add .pc (.lit 4#32)) (.lit offset)
  .ite cond [.guard (.eq (.bin .and target (.lit 1#32)) (.lit 0#32)), .setPc target]
    [.setPc (.bin .add .pc (.lit (BitVec.ofNat 32 width)))]

def conditionalBranch (cond : Cond) (imm : Int) (width : Nat) : List Op :=
  outsideIT ++ [.opaque (.condValue cond) [none] [],
    conditionalJump (.eq (.reg none) (.lit 1#32)) (BitVec.ofInt 32 imm) width, .setReg none (.lit 0#32)]

def compareBranch (nz : Bool) (rn : Reg4) (imm : Nat) : List Op :=
  let zero := CExp.eq (readReg rn) (.lit 0#32)
  outsideIT ++ [conditionalJump (if nz then .not zero else zero) (BitVec.ofNat 32 imm) 2,
    .setReg none (.lit 0#32)]

def flagUpdates (flags : FlagExp 32 Reg) (update suppress : Bool) : List Op :=
  if !update then []
  else if !suppress then [.setFlags flags]
  else [.opaque .itActive [none] [],
    .ite (.eq (.reg none) (.lit 0#32)) [.setFlags flags] []]

def moveImmediate (rd : Reg4) (value : Word32) (setFlags suppress : Bool)
    (carry : Option Bool) (width : Nat) : List Op :=
  let cin := match carry with
    | none => CExp.flag .c
    | some b => if b then .tt else .not .tt
  let flagOps := flagUpdates (.nzc (.lit value) cin) setFlags suppress
  withIT false width
    ([.guard (if rd = Reg4.pc then .not .tt else .tt), .setReg (some rd) (.lit value)] ++
      flagOps ++ fallthrough width)

def arithmeticImmediate (rd : Reg4) (x y : VExp 32 Reg) (carry checkSp flags suppress : Bool)
    (width : Nat) : List Op :=
  let sum := VExp.bin .add (VExp.bin .add x y) (.lit (if carry then 1#32 else 0#32))
  let cin : CExp 32 Reg := if carry then .tt else .not .tt
  let guardSp : List Op :=
    if checkSp && rd == Reg4.sp then [.guard (.eq (.bin .and sum (.lit 3#32)) (.lit 0#32))] else []
  withIT false width
    (guardSp ++ [.guard (if rd = Reg4.pc then .not .tt else .tt)] ++
      flagUpdates (.awc x y cin) flags suppress ++
      [.setReg (some rd) sum] ++ fallthrough width)

def adr (rd : Reg4) (imm : Int) (width : Nat) : List Op :=
  let base := VExp.bin .and (readReg Reg4.pc) (.lit 0xfffffffc#32)
  let value := VExp.bin .add base (.lit (BitVec.ofInt 32 imm))
  withIT false width
    (.guard (if rd = Reg4.pc then .not .tt else .tt) ::
      .setReg (some rd) value :: fallthrough width)

def literalAddress (imm : Int) : VExp 32 Reg :=
  .bin .add (.bin .and (readReg Reg4.pc) (.lit 0xfffffffc#32)) (.lit (BitVec.ofInt 32 imm))

def loadLiteral (size : MemWidth) (signed : Bool) (rt : Reg4) (imm : Int)
    (width : Nat) : List Op :=
  withIT false width
    (.load (some rt) ⟨size.bytes, size.bytes, signed⟩ (literalAddress imm) :: fallthrough width)

def addresses (rn : Reg4) : AddrMode → VExp 32 Reg × Option (VExp 32 Reg)
  | .off imm => (.bin .add (readReg rn) (.lit (BitVec.ofInt 32 imm)), none)
  | .pre imm =>
    let ea := VExp.bin .add (readReg rn) (.lit (BitVec.ofInt 32 imm))
    (ea, some ea)
  | .post imm => (readReg rn, some (.bin .add (readReg rn) (.lit (BitVec.ofInt 32 imm))))
  | .reg rm shift =>
    let index := VExp.bin .shl (readReg rm) (.lit (BitVec.ofNat 32 (min shift 32)))
    (.bin .add (readReg rn) index, none)

def store (size : MemWidth) (rt rn : Reg4) (mode : AddrMode) (width : Nat) : List Op :=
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

def loadReg (size : MemWidth) (signed : Bool) (rt rn : Reg4) (mode : AddrMode)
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

def fromDual : DualMode → AddrMode
  | .off imm => .off imm
  | .pre imm => .pre imm
  | .post imm => .post imm

def storeDual (rt rt2 rn : Reg4) (mode : DualMode) : List Op :=
  let (addr, wb) := addresses rn (fromDual mode)
  let writeback := match wb with
    | some e => if rn = Reg4.pc then [] else [.setReg (some rn) e]
    | none => []
  let second := VExp.bin .add addr (.lit 4#32)
  withIT false 4
    ([.guard (if rt = Reg4.pc ∨ rt2 = Reg4.pc then .not .tt else .tt),
      .store ⟨4, 4, false⟩ addr (readReg rt),
      .store ⟨4, 1, false⟩ second (readReg rt2)] ++ writeback ++ fallthrough 4)

def loadDual (rt rt2 rn : Reg4) (mode : DualMode) : List Op :=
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
  | .addImm rd rn imm sf sup width =>
    some (arithmeticImmediate rd (readReg rn) (.lit imm) false true sf sup width)
  | .subImm rd rn imm sf sup width =>
    some (arithmeticImmediate rd (readReg rn) (.lit (~~~imm)) true true sf sup width)
  | .rsbImm rd rn imm sf sup width =>
    some (arithmeticImmediate rd (.not (readReg rn)) (.lit imm) true false sf sup width)
  | .adr rd imm width => some (adr rd imm width)
  | .ldrLit size signed rt imm width =>
    if rt = Reg4.pc ∨ rt = Reg4.sp then none else some (loadLiteral size signed rt imm width)
  | .ldr size signed rt rn mode width =>
    if rt = Reg4.pc ∨ rt = Reg4.sp then none else some (loadReg size signed rt rn mode width)
  | .str size rt rn mode width => some (store size rt rn mode width)
  | .strd rt rt2 rn mode => some (storeDual rt rt2 rn mode)
  | .ldrd rt rt2 rn mode => some (loadDual rt rt2 rn mode)
  | _ => none

end Lower
end NoCompiler.Armv7em
