import NoCompiler.Rel.Composition.ImageStep
import NoCompiler.Rel.Composition

/-! Exact RV64 call, leaf, return and continuation composed under two permissions. -/
namespace RelTests.ImageCall
open NoCompiler

set_option maxRecDepth 4096

private def image : Code := ⟨0x1000, #[0x008000ef, 0x00000013, 0x00150513, 0x00008067]⟩
private def callee : Dom := [(0x1008, 8)]
private def caller : Dom := [(0x1000, 4), (0x1008, 8)]

private def atLeaf (s : State) : State := (s.setReg Reg.ra 0x1004).setPc 0x1008
private def atReturn (s : State) : State := ((atLeaf s).setReg Reg.a0 (s.reg Reg.a0 + 1)).setPc 0x100c
private def result (s : State) : State := (atReturn s).setPc 0x1004

theorem imageCall (P PC : Perm) (delegated : PC.le P) (s : State)
    (pc : s.pc = 0x1000) (live : s.exit = none) :
    Reach image P caller (· = result s) s := by
  refine Rel.reach_of_call (callee := callee) (entry := (· = atLeaf s))
    (returned := (· = result s)) ?_ (Shared.Dom.sub_of_ranges (by decide)) delegated ?_ ?_
  · refine (Rel.ImageStep.rv64 (c := image) (P := P) (D := caller) (t := atLeaf s)
        (word := 0x008000ef) (i := .jal Reg.ra 8)
        rfl rfl pc (by decide) live trivial ?_).1
    simp [exec, jumpTo, aligned, pc, atLeaf]
  · rintro _ rfl
    have hq : Final callee (result s) := Or.inl (by change ¬callee.mem 0x1004; decide)
    have add : Reach image PC callee (· = atReturn s) (atLeaf s) :=
      (Rel.ImageStep.rv64 (c := image) (P := PC) (D := callee) (t := atReturn s)
        (pc := 0x1008) (word := 0x00150513) (i := .iop .addi Reg.a0 Reg.a0 1)
        rfl rfl rfl (by change callee.mem 0x1008; decide) (by simpa [atLeaf] using live) trivial (by
          simp [exec, evalI, atReturn, atLeaf]; rfl)).1
    have ra : (atReturn s).reg Reg.ra = 0x1004 := by
      have h : Reg.ra ≠ Reg.a0 := by decide
      have hr : Reg.ra ≠ 0 := by decide
      simp [atReturn, atLeaf, h, hr]
    have ret : Reach image PC callee (· = result s) (atReturn s) :=
      (Rel.ImageStep.rv64 (c := image) (P := PC) (D := callee) (t := result s)
        (pc := 0x100c) (word := 0x00008067) (i := .jalr 0 Reg.ra 0)
        rfl rfl rfl (by change callee.mem 0x100c; decide) (by simpa [atReturn, atLeaf] using live) trivial (by
          simp [exec, ra, jumpTo, aligned, result, State.setReg])).1
    exact (add.trans (fun _ h => h.symm ▸ ret)).mono (fun v (h : v = result s) => ⟨h.symm ▸ hq, h⟩)
  · rintro _ _ rfl
    exact .done rfl

end RelTests.ImageCall
