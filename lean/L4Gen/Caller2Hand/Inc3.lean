import L4Gen.Caller2R1.Elf
import NoCompiler.Rel.Composition.RegionHand

/-!
**A hand-proved region equivalence** for the multi-region example (docs/specification/replacement.md,
"Hand-proved regions"): `inc3` of `examples/l4gen/caller2.elf` (`addi a0,a0,1; addi a0,a0,2; ret`)
against `examples/l4gen/inc3_fast.s` (`addi a0,a0,3; nop; ret`), proved without the checkers:
both straight-line runs (`RegionHand.straight`) end in the same state. The multi-region generator
uses this theorem in place of the checker's `regionEq_typed` for the region.
-/
namespace L4Gen.Caller2Hand.Inc3
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixedMulti NoCompiler.Rel.RegionHand
open NoCompiler.Rel.ReplaceCtxRV64 (regionDL)
open L4Gen.Caller2R1.R

theorem eq (T : Typed.TokEnv) :
    RegionEq codeL codeR (regionDL fnL []) fnL.entry (sigPre fnL T) := by
  rw [L4Gen.Caller2R1.Elf.region_eq]
  refine regionEq_straight 3 3 fun Z l he _ => ?_
  obtain ⟨hpc, hlive, hret, hral, _⟩ := he
  have hpc' : l.pc = 0x10009c := hpc.trans (by decide)
  have i0 : codeL.instr 0x10009c = some (.iop .addi 10 10 1) := by decide
  have i1 : codeL.instr 0x1000a0 = some (.iop .addi 10 10 2) := by decide
  have i2 : codeL.instr 0x1000a4 = some (.jalr 0 1 0) := by decide
  have j0 : codeR.instr 0x10009c = some (.iop .addi 10 10 3) := by decide
  have j1 : codeR.instr 0x1000a0 = some (.iop .addi 0 0 0) := by decide
  have j2 : codeR.instr 0x1000a4 = some (.jalr 0 1 0) := by decide
  have hra : (l.reg Reg.ra + (0 : BitVec 12).signExtend 64) &&& ~~~1 = l.reg Reg.ra := by
    have h0 : l.reg Reg.ra + (0 : BitVec 12).signExtend 64 = l.reg Reg.ra := by
      simp
    rw [h0]; exact NoCompiler.Typed.and_not_one_of_aligned _ hral
  have hin : ∀ (s : State) (p : Word), s.exit = none → s.pc = p → Shared.Dom.mem ([(0x10009c, 12)] : Dom) p →
      inDom ([(0x10009c, 12)] : Dom) s := fun s p hx hp hm => ⟨hp ▸ hm, hx⟩
  have hout : ¬ inDom ([(0x10009c, 12)] : Dom) ((l.setReg 10 (l.reg 10 + 3)).setPc (l.reg 1)) :=
    fun h => hret h.1
  refine ⟨(l.setReg 10 (l.reg 10 + 3)).setPc (l.reg 1), ?_, ?_⟩
  · rw [straight_bind (hin l _ hlive hpc' (by decide)) (hpc' ▸ i0) rfl]
    simp only [exec, Option.bind_some]
    rw [straight_bind (hin _ 0x1000a0 (by simp [State.setPc, hlive]) (by simp [State.setPc, hpc']) (by decide))
        (by simp [State.setPc, hpc']; exact i1) rfl]
    simp only [exec, Option.bind_some]
    rw [straight_bind (hin _ 0x1000a4 (by simp [State.setPc, hlive]) (by simp [State.setPc, hpc']) (by decide))
        (by simp [State.setPc, hpc']; exact i2) rfl]
    simp only [exec, jumpTo, setReg_zero, setReg_setPc, setPc_setPc, setPc_reg,
      setReg_setReg, setReg_reg_self _ _ _ (by decide : (10 : Reg) ≠ 0),
      setReg_reg_ne _ _ _ _ (by decide : (1 : Reg) ≠ 10)]
    have hra1 : (l.reg 1 + BitVec.signExtend 64 (0 : BitVec 12)) &&& ~~~1 = l.reg 1 := hra
    have hal1 : aligned (l.reg 1) 4 := hral
    have hsum : evalI IOp.addi (evalI IOp.addi (l.reg 10) (BitVec.signExtend 64 (1 : BitVec 12)))
        (BitVec.signExtend 64 (2 : BitVec 12)) = l.reg 10 + 3 := by
      simp only [evalI, BitVec.add_assoc]; rfl
    rw [hra1, ite_eq_left_of_eq_true _ _ (eq_true hal1), Option.bind_some, hsum, straight_stop hout]
  · rw [straight_bind (hin l _ hlive hpc' (by decide)) (hpc' ▸ j0) rfl]
    simp only [exec, Option.bind_some]
    rw [straight_bind (hin _ 0x1000a0 (by simp [State.setPc, hlive]) (by simp [State.setPc, hpc'])
        (by decide)) (by simp [State.setPc, hpc']; exact j1) rfl]
    simp only [exec, Option.bind_some]
    rw [straight_bind (hin _ 0x1000a4 (by simp [State.setPc, hlive]) (by simp [State.setPc, hpc'])
        (by decide)) (by simp [State.setPc, hpc']; exact j2) rfl]
    simp only [exec, jumpTo, setReg_zero, setPc_setPc, setPc_reg,
      setReg_reg_ne _ _ _ _ (by decide : (1 : Reg) ≠ 10)]
    have hra1 : (l.reg 1 + BitVec.signExtend 64 (0 : BitVec 12)) &&& ~~~1 = l.reg 1 := hra
    have hal1 : aligned (l.reg 1) 4 := hral
    have h3 : evalI IOp.addi (l.reg 10) (BitVec.signExtend 64 (3 : BitVec 12)) = l.reg 10 + 3 := rfl
    rw [hra1, ite_eq_left_of_eq_true _ _ (eq_true hal1), Option.bind_some, h3, straight_stop hout]

end L4Gen.Caller2Hand.Inc3
