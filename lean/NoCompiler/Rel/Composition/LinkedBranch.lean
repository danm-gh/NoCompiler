import NoCompiler.Rel.Composition.ImageStep
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Rules

/-! Reuse of linked RV64 direct conditional branches. The correspondence
comes from a caller's address map. The checker must establish both actual
successors, including fallthrough, from the decoded instructions. -/

namespace NoCompiler.Rel.LinkedBranch

structure Corresponds (maps : Word → Word → Prop) (L R : Code)
    (l r : Word) (op : BrOp) (rs1 rs2 : Reg)
    (lo ro : BitVec 13) : Prop where
  leftDecode : L.instr l = some (.branch op rs1 rs2 lo)
  rightDecode : R.instr r = some (.branch op rs1 rs2 ro)
  fallthrough : maps (l + 4) (r + 4)
  taken : maps (l + lo.signExtend 64) (r + ro.signExtend 64)
  leftAligned : aligned (l + lo.signExtend 64) 4
  rightAligned : aligned (r + ro.signExtend 64) 4

/-- Bind branch evidence to exact words from the two linked images. -/
theorem Corresponds.ofWords {maps : Word → Word → Prop} {L R : Code} {l r : Word}
    {lw rw : BitVec 32} {op : BrOp} {rs1 rs2 : Reg} {lo ro : BitVec 13}
    (lf : L.fetch l = some lw) (rf : R.fetch r = some rw)
    (ld : decode lw = some (.branch op rs1 rs2 lo))
    (rd : decode rw = some (.branch op rs1 rs2 ro))
    (fallthrough : maps (l + 4) (r + 4))
    (taken : maps (l + lo.signExtend 64) (r + ro.signExtend 64))
    (leftAligned : aligned (l + lo.signExtend 64) 4)
    (rightAligned : aligned (r + ro.signExtend 64) 4) :
    Corresponds maps L R l r op rs1 rs2 lo ro :=
  ⟨by simp [Code.instr, lf, ld], by simp [Code.instr, rf, rd],
    fallthrough, taken, leftAligned, rightAligned⟩

/-- The same register inputs select corresponding successors. A branch
preserves all other state on each side and accesses no data memory. -/
theorem Corresponds.step {maps : Word → Word → Prop} {L R : Code}
    {PL PR : Perm} {l r : State} {op : BrOp} {rs1 rs2 : Reg} {lo ro : BitVec 13}
    (h : Corresponds maps L R l.pc r.pc op rs1 rs2 lo ro)
    (liveL : l.exit = none) (liveR : r.exit = none)
    (registers : l.regs = r.regs) :
    ∃ lp rp, maps lp rp ∧ Step L PL l (l.setPc lp) ∧ Step R PR r (r.setPc rp) := by
  have same (reg : Reg) : l.reg reg = r.reg reg := by unfold State.reg; rw [registers]
  have tests : evalBr op (l.reg rs1) (l.reg rs2) = evalBr op (r.reg rs1) (r.reg rs2) := by
    rw [same rs1, same rs2]
  cases test : evalBr op (l.reg rs1) (l.reg rs2) with
  | false =>
    have testR := tests.symm.trans test
    exact ⟨_, _, h.fallthrough,
      .exec liveL h.leftDecode trivial (by simp only [exec, test, Bool.false_eq_true, ite_false]),
      .exec liveR h.rightDecode trivial (by simp only [exec, testR, Bool.false_eq_true, ite_false])⟩
  | true =>
    have testR := tests.symm.trans test
    exact ⟨_, _, h.taken,
      .exec liveL h.leftDecode trivial (by simp only [exec, test, ite_true, jumpTo, ite_eq_left h.leftAligned]),
      .exec liveR h.rightDecode trivial (by simp only [exec, testR, ite_true, jumpTo, ite_eq_left h.rightAligned])⟩

end NoCompiler.Rel.LinkedBranch

namespace NoCompiler.A64.Rel.LinkedBranch

open Arm64

structure Corresponds (maps : Word → Word → Prop) (L R : Code)
    (l r : Word) (cond : CondCode) (lo ro : Word) : Prop where
  leftDecode : instrAt L l = some (.bCond cond lo)
  rightDecode : instrAt R r = some (.bCond cond ro)
  fallthrough : maps (l + 4#64) (r + 4#64)
  taken : maps (l + lo) (r + ro)

theorem Corresponds.ofWords {maps : Word → Word → Prop} {L R : Code} {l r : Word}
    {lw rw : BitVec 32} {cond : CondCode} {lo ro : Word}
    (lf : L.fetch l = some lw) (rf : R.fetch r = some rw)
    (ld : Arm64.decode lw = some (.bCond cond lo))
    (rd : Arm64.decode rw = some (.bCond cond ro))
    (fallthrough : maps (l + 4#64) (r + 4#64)) (taken : maps (l + lo) (r + ro)) :
    Corresponds maps L R l r cond lo ro :=
  ⟨by rw [instrAt, lf]; exact ld, by rw [instrAt, rf]; exact rd, fallthrough, taken⟩

/-- A conditional branch in the shared AArch64 model uses only flags to pick
an edge. The pair's checked edge map is independent of other register values. -/
theorem Corresponds.step {maps : Word → Word → Prop} {L R : Code}
    {PL PR : Perm} {l r : Arm64.State} {cond : CondCode} {lo ro : Word}
    (h : Corresponds maps L R l.pc r.pc cond lo ro)
    (liveL : l.status = .Running) (liveR : r.status = .Running) (flags : l.pstate = r.pstate) :
    ∃ lp rp, maps lp rp ∧ Step L PL l (l.setPC lp) ∧ Step R PR r (r.setPC rp) := by
  have stepL : Step L PL l (exec (.bCond cond lo) l) := .exec liveL h.leftDecode trivial (by
    rw [exec_bCond]; split <;> exact liveL)
  have stepR : Step R PR r (exec (.bCond cond ro) r) := .exec liveR h.rightDecode trivial (by
    rw [exec_bCond]; split <;> exact liveR)
  cases test : ConditionHolds cond l.pstate with
  | false =>
    have testR : ConditionHolds cond r.pstate = false := flags ▸ test
    simp only [exec_bCond, test, Bool.false_eq_true, ite_false] at stepL
    simp only [exec_bCond, testR, Bool.false_eq_true, ite_false] at stepR
    exact ⟨_, _, h.fallthrough, stepL, stepR⟩
  | true =>
    have testR : ConditionHolds cond r.pstate = true := flags ▸ test
    simp only [exec_bCond, test, ite_true] at stepL
    simp only [exec_bCond, testR, ite_true] at stepR
    exact ⟨_, _, h.taken, stepL, stepR⟩

end NoCompiler.A64.Rel.LinkedBranch
