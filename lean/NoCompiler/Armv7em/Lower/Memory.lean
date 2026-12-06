import NoCompiler.Armv7em.Lower.Base
import NoCompiler.Shared.AccessTrace

namespace NoCompiler.Armv7em

open Shared

namespace Lower

theorem loadVal_eq (size : MemWidth) (signed : Bool) (m : Addr32 → Byte) (a : Addr32) :
    loadVal m ⟨size.bytes, size.bytes, signed⟩ a = loadMemVal m a size signed := by
  cases size <;> cases signed <;> simp [loadVal, MemWidth.bytes, loadMemVal, read8, read16, read32]

private def literalTrace (size : MemWidth) (imm : Int) (s : State) : List (Ev 32) :=
  if s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV then []
  else [.rd (alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm) size.bytes]

theorem loadLiteral_run (prof : Profile) (size : MemWidth) (signed : Bool)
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

theorem loadLiteral_ok (prof : Profile) (P : Perm32) (size : MemWidth) (signed : Bool)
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
theorem store_run (prof : Profile) (size : MemWidth) (rt rn : Reg4)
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

theorem store_ok (prof : Profile) (P : Perm32) (size : MemWidth) (rt rn : Reg4)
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
theorem loadReg_run (prof : Profile) (size : MemWidth) (signed : Bool) (rt rn : Reg4)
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

theorem loadReg_ok (prof : Profile) (P : Perm32) (size : MemWidth) (signed : Bool)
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
theorem storeDual_run (prof : Profile) (rt rt2 rn : Reg4) (mode : DualMode) (s : State) :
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

theorem storeDual_ok (prof : Profile) (P : Perm32) (rt rt2 rn : Reg4) (mode : DualMode)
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
theorem loadDual_run (prof : Profile) (rt rt2 rn : Reg4) (mode : DualMode) (s : State) :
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

theorem loadDual_ok (prof : Profile) (P : Perm32) (rt rt2 rn : Reg4) (mode : DualMode)
    (s : State) : InstrOk prof P (.ldrd rt rt2 rn mode) s ↔
      ∀ e ∈ dualReadTrace rn mode s, e.allowedBy P := by
  let a := (evalDualMode s rn mode).1
  have hsplit := Ev.read_append P a 4 4
  by_cases hskip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, dualReadTrace, hskip]
  · simpa [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, dualReadTrace,
      hskip, Ev.allowedBy, a] using hsplit

end Lower
end NoCompiler.Armv7em
