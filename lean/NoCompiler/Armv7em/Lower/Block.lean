import NoCompiler.Armv7em.Lower.Memory
import NoCompiler.Armv7em.Lower.Control

namespace NoCompiler.Armv7em.Lower
open NoCompiler.Shared

private def scratchAddress : VExp 32 Reg := .reg none

def storeMany : List Reg4 → List Op
  | [] => []
  | r :: rs =>
    .store ⟨4, 1, false⟩ scratchAddress (readReg r) ::
    .setReg none (.bin .add scratchAddress (.lit 4#32)) :: storeMany rs

def writeWords (a : Addr32) : Nat → List (Ev 32)
  | 0 => []
  | n + 1 => .wr a 4 :: writeWords (a + 4#32) n

theorem writeWords_allowed (P : Perm32) (a : Addr32) (n : Nat) :
    (∀ e ∈ writeWords a n, e.allowedBy P) ↔ (Ev.wr a (4 * n)).allowedBy P := by
  induction n generalizing a with
  | zero => simp [writeWords, Ev.allowedBy, Perm.canWrite]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n from by omega, Ev.write_append]
    simp [writeWords, ih]

private theorem effectiveRead (s : State) (r : Reg4) (a : Addr32) :
    (readReg r).eval ((view s).setReg none a) = s.reg r := by
  by_cases h : r = Reg4.pc <;> simp [readReg, VExp.eval, BinOp.eval, view, State.reg, MState.setReg, h]

private theorem storeRegs_congr (s t : State) (h : ∀ r, s.reg r = t.reg r)
    (rs : List Reg4) (mem : Addr32 → Byte) (a : Addr32) :
    storeRegs mem a s rs = storeRegs mem a t rs := by
  induction rs generalizing mem a with
  | nil => rfl
  | cons r rs ih => simp only [storeRegs, h, ih]

theorem storeMany_run (s : State) (a : Addr32) (rs : List Reg4) :
    MOp.run sem (storeMany rs) ((view s).setReg none a) =
      (.ok ((view {s with mem := storeRegs s.mem a s rs}).setReg none
        (a + BitVec.ofNat 32 (4 * rs.length))), writeWords a rs.length) := by
  induction rs generalizing s a with
  | nil => simp [storeMany, writeWords, storeRegs]
  | cons r rs ih =>
    let m' := writeLE s.mem a (s.reg r).toNat 4
    let s' : State := { s with mem := m' }
    have hstore : MOp.exec1 sem ((view s).setReg none a) (.store ⟨4, 1, false⟩ scratchAddress (readReg r)) =
        (.ok ((view s').setReg none a), [.wr a 4]) := by
      by_cases hr : r = Reg4.pc <;>
      simp [MOp.exec1, MOp.step, scratchAddress, readReg, State.reg, BinOp.eval, VExp.eval, m', s',
        MState.setReg, view, Nat.mod_one, hr]
    have hnext : MOp.exec1 sem ((view s').setReg none a)
        (.setReg none (.bin .add scratchAddress (.lit 4#32))) = (.ok ((view s').setReg none (a + 4#32)), []) := by
      simp [MOp.exec1, MOp.step, scratchAddress, VExp.eval, BinOp.eval, MState.setReg]
      funext r
      by_cases hr : r = none <;> simp [hr]
    simp only [storeMany, MOp.run_cons, hstore, hnext, seqR, ih, List.nil_append, List.cons_append,
      List.length_cons, writeWords, storeRegs]
    have hreg : ∀ r, s'.reg r = s.reg r := fun r => by simp [s', State.reg]
    have hm : storeRegs s'.mem (a + 4#32) s' rs = storeRegs m' (a + 4#32) s rs :=
      storeRegs_congr _ _ hreg _ _ _
    rw [hm]
    congr 3
    rw [show 4 * (rs.length + 1) = 4 + 4 * rs.length from by omega,
      ← Shared.add_ofNat_add a 4 (4 * rs.length)]

private def alignedWord (addr : VExp 32 Reg) : CExp 32 Reg :=
  .eq (.bin .and addr (.lit 3#32)) (.lit 0#32)

private theorem alignedWord_sound (m : MState 32 Reg Aux) (addr : VExp 32 Reg) :
    (alignedWord addr).eval m = decide (aligned32 (addr.eval m) 4) := by
  apply Bool.eq_iff_iff.mpr
  simp only [alignedWord, CExp.eval, VExp.eval, BinOp.eval, beq_iff_eq, decide_eq_true_eq]
  have he : ((addr.eval m) &&& 3#32).toNat = (addr.eval m).toNat % 4 := by
    rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  change ((addr.eval m) &&& 3#32) = 0#32 ↔ (addr.eval m).toNat % 4 = 0
  rw [← he]
  exact ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq h⟩

def storeBlock (bad : Bool) (base : VExp 32 Reg) (rs : List Reg4) : List Op :=
  [.guard (if bad then .not .tt else .tt), .setReg none base, .guard (alignedWord scratchAddress)] ++
    storeMany rs

private theorem storeBlock_run (s : State) (bad : Bool) (base : VExp 32 Reg)
    (rs : List Reg4) (tail : List Op) :
    let a := base.eval (view s)
    MOp.run sem (storeBlock bad base rs ++ tail) (view s) =
      if bad ∨ ¬aligned32 a 4 then (.fault, [])
      else
        let m := (view {s with mem := storeRegs s.mem a s rs}).setReg none
          (a + BitVec.ofNat 32 (4 * rs.length))
        seqR (.ok m, writeWords a rs.length) (MOp.run sem tail) := by
  have hbase : scratchAddress.eval ((view s).setReg none (base.eval (view s))) = base.eval (view s) := by
    simp [scratchAddress, VExp.eval, MState.setReg]
  cases bad <;> by_cases ha : aligned32 (base.eval (view s)) 4 <;>
    simp [storeBlock, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR, alignedWord_sound,
      MOp.run_append, hbase, ha, storeMany_run]

private def pushBase (rl : BitVec 16) : VExp 32 Reg :=
  .bin .sub (readReg Reg4.sp) (.lit (BitVec.ofNat 32 (4 * popcount16 rl)))

def push (rl : BitVec 16) (width : Nat) : List Op :=
  let base := pushBase rl
  withIT false width (storeBlock (rl.getLsbD 13 || rl.getLsbD 15) base (regListIndices rl) ++
    [.setReg (some Reg4.sp) base] ++ fallthrough width)

def pushTrace (rl : BitVec 16) (s : State) : List (Ev 32) :=
  let a := s.reg Reg4.sp - BitVec.ofNat 32 (4 * popcount16 rl)
  if (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) ||
      rl.getLsbD 13 || rl.getLsbD 15 || !decide (aligned32 a 4) then []
  else writeWords a (regListIndices rl).length

theorem push_run (prof : Profile) (rl : BitVec 16) (width : Nat) (s : State) :
    MOp.run sem (push rl width) (view s) =
      ((exec prof (.push rl width) s).elim .fault (fun s' => .ok (view s')), pushTrace rl s) := by
  let a := s.reg Reg4.sp - BitVec.ofNat 32 (4 * popcount16 rl)
  have hbase : (pushBase rl).eval (view s) = a := rfl
  have hbase' (mem : Addr32 → Byte) (x : Addr32) :
      (pushBase rl).eval ((view {s with mem := mem}).setReg none x) = a := by
    simp [pushBase, VExp.eval, BinOp.eval, effectiveRead, a, State.reg]
  rw [push, withIT_linear_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [exec, Instr.feature, Profile.allowsFeature, Instr.isBranch, itIllegal, spWriteGuard,
      Instr.width, pushTrace, hs]
  rw [if_neg hs]
  simp [State.inITBlock] at hs
  have hskip : ¬(¬s.itState.toNat &&& 15 = 0 ∧
      condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = false) := by
    rintro ⟨hn, hc⟩
    have h := hs hn
    simp [hc] at h
  simp [view, MState.setReg, a] at hbase'
  rw [List.append_assoc, storeBlock_run]
  simp only [hbase]
  by_cases hi : rl.getLsbD 13 = true <;>
  by_cases hp : rl.getLsbD 15 = true <;>
  by_cases ha : aligned32 a 4 <;>
  by_cases hz : s.itState.toNat &&& 15 = 0 <;>
  simp at hi hp <;>
  simp [hi, hp, ha, hz, a, exec, Instr.feature, Profile.allowsFeature, Instr.isBranch, itIllegal,
    spWriteGuard, Instr.width, pushTrace, hs, hskip, seqR, hbase', fallthrough, MOp.run_cons, MOp.exec1, MOp.step,
    VExp.eval, BinOp.eval, sem, view, State.setPc, State.setMem, State.setReg, State.advanceIT, State.inITBlock,
    MState.setReg, MState.setRegs] <;>
  funext r <;> cases r <;> simp

theorem push_access (prof : Profile) (P : Perm32) (rl : BitVec 16) (width : Nat) (s : State)
    (hnf : exec prof (.push rl width) s ≠ none) :
    InstrOk prof P (.push rl width) s ↔ ∀ e ∈ pushTrace rl s, e.allowedBy P := by
  let a := s.reg Reg4.sp - BitVec.ofNat 32 (4 * popcount16 rl)
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, pushTrace, hs]
  by_cases h13 : rl.getLsbD 13 = true <;>
  by_cases h15 : rl.getLsbD 15 = true <;>
  by_cases ha : aligned32 a 4 <;>
  simp at h13 h15 <;>
  simp [exec, Instr.feature, Profile.allowsFeature, itIllegal, Instr.isBranch, spWriteGuard, hs,
    h13, h15, ha, a] at hnf
  simpa [InstrOk, access, Instr.feature, Profile.allowsFeature, pushTrace, hs, h13, h15,
    ha, a, ← popcount16_eq_length rl, Ev.allowedBy] using
    (writeWords_allowed P a (regListIndices rl).length).symm

private def blockWriteback (rn : Reg4) (rl : BitVec 16) (wb : Bool) : List Op :=
  if wb then [.setReg (some rn) (.bin .add (readReg rn) (.lit (BitVec.ofNat 32 (4 * popcount16 rl))))]
  else []

def stm (rn : Reg4) (rl : BitVec 16) (wb : Bool) (width : Nat) : List Op :=
  withIT false width (storeBlock (rn == Reg4.pc || rl.getLsbD 15) (readReg rn) (regListIndices rl) ++
    blockWriteback rn rl wb ++ fallthrough width)

def stmTrace (rn : Reg4) (rl : BitVec 16) (s : State) : List (Ev 32) :=
  if (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) ||
      rn == Reg4.pc || rl.getLsbD 15 || !decide (aligned32 (s.reg rn) 4) then []
  else writeWords (s.reg rn) (regListIndices rl).length

theorem stm_run (prof : Profile) (rn : Reg4) (rl : BitVec 16) (wb : Bool)
    (width : Nat) (s : State) :
    MOp.run sem (stm rn rl wb width) (view s) =
      ((exec prof (.stm rn rl wb width) s).elim .fault (fun s' => .ok (view s')), stmTrace rn rl s) := by
  have hbase (mem : Addr32 → Byte) (x : Addr32) :
      (readReg rn).eval ((view {s with mem := mem}).setReg none x) = s.reg rn := by
    rw [effectiveRead]
    rfl
  rw [stm, withIT_linear_run]
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [exec, Instr.feature, Profile.allowsFeature, Instr.isBranch, itIllegal, spWriteGuard,
      Instr.width, stmTrace, hs]
  rw [if_neg hs]
  simp [State.inITBlock] at hs
  have hskip : ¬(¬s.itState.toNat &&& 15 = 0 ∧
      condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = false) := by
    rintro ⟨hn, hc⟩
    have h := hs hn
    simp [hc] at h
  simp [view, MState.setReg] at hbase
  rw [List.append_assoc, storeBlock_run]
  simp only [evalReadReg]
  by_cases hn : rn = Reg4.pc <;>
  by_cases hp : rl.getLsbD 15 = true <;>
  by_cases ha : aligned32 (s.reg rn) 4 <;>
  by_cases hz : s.itState.toNat &&& 15 = 0 <;>
  simp at hp <;>
  cases wb <;>
  simp [hn, hp, ha, hz, exec, Instr.feature, Profile.allowsFeature, Instr.isBranch, itIllegal,
    spWriteGuard, Instr.width, stmTrace, hs, hskip, seqR, hbase, blockWriteback, fallthrough,
    MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, BinOp.eval, sem, view, State.setPc, State.setMem,
    State.setReg, State.advanceIT, State.inITBlock, MState.setReg, MState.setRegs] <;>
  funext r <;> cases r <;> simp

theorem stm_access (prof : Profile) (P : Perm32) (rn : Reg4) (rl : BitVec 16)
    (wb : Bool) (width : Nat) (s : State) (hnf : exec prof (.stm rn rl wb width) s ≠ none) :
    InstrOk prof P (.stm rn rl wb width) s ↔ ∀ e ∈ stmTrace rn rl s, e.allowedBy P := by
  by_cases hs : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = true
  · simp [InstrOk, access, Instr.feature, Profile.allowsFeature, Instr.isBranch, stmTrace, hs]
  by_cases hn : rn = Reg4.pc <;>
  by_cases hp : rl.getLsbD 15 = true <;>
  by_cases ha : aligned32 (s.reg rn) 4 <;>
  simp at hp <;>
  simp [exec, Instr.feature, Profile.allowsFeature, Instr.isBranch, itIllegal, spWriteGuard, hs,
    hn, hp, ha] at hnf
  simpa [InstrOk, access, Instr.feature, Profile.allowsFeature, stmTrace, hs, hn, hp, ha,
    ← popcount16_eq_length rl, Ev.allowedBy] using
    (writeWords_allowed P (s.reg rn) (regListIndices rl).length).symm

end NoCompiler.Armv7em.Lower
