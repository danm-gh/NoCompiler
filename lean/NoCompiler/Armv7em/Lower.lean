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

abbrev Op := MOp 32 Reg Opaque

private def fallthrough (width : Nat) : List Op :=
  [.setPc (.bin .add .pc (.lit (BitVec.ofNat 32 width))), .opaque .advanceIT [] []]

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

private def adr (rd : Reg4) (imm : Int) (width : Nat) : List Op :=
  let base := VExp.bin .and (readReg Reg4.pc) (.lit 0xfffffffc#32)
  let value := VExp.bin .add base (.lit (BitVec.ofInt 32 imm))
  withIT false width
    (.guard (if rd = Reg4.pc then .not .tt else .tt) ::
      .setReg (some rd) value :: fallthrough width)

private def storeOff (size : MemWidth) (rt rn : Reg4) (imm : Int) (width : Nat) : List Op :=
  let addr := VExp.bin .add (readReg rn) (.lit (BitVec.ofInt 32 imm))
  withIT false width
    (.guard (if rt = Reg4.pc then .not .tt else .tt) ::
      .store ⟨size.bytes, size.bytes, false⟩ addr (readReg rt) :: fallthrough width)

def lower : Instr → Option (List Op)
  | .nop width => some (fallthrough width)
  | .b imm width => some (branch imm width)
  | .adr rd imm width => some (adr rd imm width)
  | .str size rt rn (.off imm) width => some (storeOff size rt rn imm width)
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

private def storeTrace (size : MemWidth) (rn : Reg4) (imm : Int) (s : State) : List (Ev 32) :=
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then []
  else [.wr (s.reg rn + BitVec.ofInt 32 imm) size.bytes]

private theorem storeOff_run (prof : Profile) (size : MemWidth) (rt rn : Reg4)
    (imm : Int) (width : Nat) (s : State) :
    MOp.run sem (storeOff size rt rn imm width) (view s) =
      ((exec prof (.str size rt rn (.off imm) width) s).elim .fault (fun s' => .ok (view s')),
       if (exec prof (.str size rt rn (.off imm) width) s).isSome then storeTrace size rn imm s else []) := by
  by_cases hzero : s.itState.toNat &&& 15 = 0 <;>
  by_cases hcond : condHolds (BitVec.ofNat 4 (s.itState.toNat >>> 4))
    s.flagN s.flagZ s.flagC s.flagV = true <;>
  by_cases hrt : rt = Reg4.pc <;>
  by_cases hrn : rn = Reg4.pc <;>
  by_cases hal : (s.reg rn + BitVec.ofInt 32 imm).toNat % size.bytes = 0 <;>
  simp [State.reg, hrn] at hal <;>
  simp [storeOff, withIT, fallthrough, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, CExp.eval,
    BinOp.eval, seqR, MState.setReg, MState.setRegs, sem, view, readReg, storeTrace,
    exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, State.currentCond,
    State.inITBlock, State.reg, State.setMem, State.setPc, State.advanceIT, spWriteGuard,
    Instr.width, evalAddrMode, aligned32, hzero, hcond, hrt, hrn, hal] <;>
  funext r <;> cases r <;> simp

private theorem storeOff_ok (prof : Profile) (P : Perm32) (size : MemWidth) (rt rn : Reg4)
    (imm : Int) (width : Nat) (s : State) :
    InstrOk prof P (.str size rt rn (.off imm) width) s ↔
      ∀ e ∈ storeTrace size rn imm s, e.allowedBy P := by
  by_cases hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true <;>
  simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, evalAddrMode,
    storeTrace, hskip, Ev.allowedBy]

private theorem outcome (prof : Profile) (i : Instr) (ops : List Op) (s : State)
    (hl : lower i = some ops) :
    (MOp.run sem ops (view s)).1 = (exec prof i s).elim .fault (fun s' => .ok (view s')) := by
  cases i <;> simp [lower] at hl
  case nop width => subst ops; rw [nop_run, nop_exec]; rfl
  case b imm width => subst ops; rw [branch_run prof]
  case adr rd imm width => subst ops; rw [adr_run prof]
  case str size rt rn mode width =>
    cases mode <;> simp at hl
    case off imm => subst ops; rw [storeOff_run prof]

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
    case adr rd imm width =>
      subst ops
      rw [adr_run prof]
      simp [adr_ok]
    case str size rt rn mode width =>
      cases mode <;> simp at hl
      case off imm =>
        subst ops
        rw [storeOff_run prof] at hnf ⊢
        cases hex : exec prof (.str size rt rn (.off imm) width) s with
        | none => simp [hex] at hnf
        | some _ => simpa [hex] using storeOff_ok prof P size rt rn imm width s
  lower_sys := by
    intro i ops s hl
    rw [outcome prof i ops s hl]
    cases exec prof i s <;> rfl

end Lower
end NoCompiler.Armv7em
