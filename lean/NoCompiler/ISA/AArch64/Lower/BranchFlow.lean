import NoCompiler.ISA.AArch64.Lower.Flow

namespace NoCompiler.A64.Lower

open Shared Generic

structure BranchFlow where
  flow : Flow
  taken : Option Bool := none

def branchTransfer (test : Cond) : Transfer 64 Slot Opaque BranchFlow where
  step q op := (flowTransfer.step q.flow op).map (fun flow => { q with flow })
  assume q c taken := some (if c = test then { q with taken := some taken } else q)

def branchHolds (s : Arm64.State) (test : Cond) (q : BranchFlow)
    (m : MState 64 Slot Arm64.State) : Prop :=
  m = flowView s q.flow ∧ ∀ b, q.taken = some b → test.eval (view s) = b

theorem branchTransfer_sound (s : Arm64.State) (hs : s.status = .Running) (P : Perm)
    (test : Cond) (stable : ∀ q, test.eval (flowView s q) = test.eval (view s)) :
    Transfer.Sound (branchTransfer test) sem P (branchHolds s test) := by
  constructor
  · intro q q' op m he hm
    obtain ⟨flow', hf, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨m', es, hr, hv, hp⟩ := (flowTransfer_sound s hs P).step hf hm.1
    exact ⟨m', es, hr, ⟨hv, hm.2⟩, hp⟩
  · intro q c m hm
    by_cases he : c = test
    · subst c
      refine ⟨{ q with taken := some (test.eval m) }, by simp [branchTransfer], hm.1, ?_⟩
      intro b hb
      have hb' : test.eval m = b := Option.some.inj hb
      rwa [hm.1, stable] at hb'
    · exact ⟨q, by simp [branchTransfer, he], hm⟩

def checkBranch (i : Arm64.Instr) (test : Cond) (pc yes no : Word) : Bool :=
  isa.checkTransfer i (fun ops => (branchTransfer test).check ops ⟨⟨pc, 0⟩, none⟩ fun q =>
    q.taken.any (fun b => q.flow.pc == if b then yes else no))

theorem checkBranch_sound {s : Arm64.State} (hs : s.status = .Running) (P : Perm)
    {i : Arm64.Instr} {test : Cond}
    (stable : ∀ q, test.eval (flowView s q) = test.eval (view s)) {yes no : Word}
    (hc : checkBranch i test s.pc yes no = true) :
    InstrOk P i s ∧ A64.exec i s =
      (if test.eval (view s) then s.setPC yes else s.setPC no) := by
  have hi : branchHolds s test ⟨⟨s.pc, 0⟩, none⟩ (view s) :=
    ⟨(flowStart s).symm, by simp⟩
  obtain ⟨t, q, hp, he, ⟨hv, ht⟩, hpost⟩ :=
    Transfer.checkInstruction_sound isa (branchTransfer test)
      (branchTransfer_sound s hs P test stable) hi hc
  change q.taken.any (fun b => q.flow.pc == if b then yes else no) = true at hpost
  cases hq : q.taken with
  | none => simp [hq] at hpost
  | some b =>
    simp only [hq, Option.any_some] at hpost
    have hpc := beq_iff_eq.mp hpost
    change view t = flowView s q.flow at hv
    have heq : t = s.setPC (if test.eval (view s) then yes else no) := by
      rw [← unview_view t, hv, unview_flowView, hpc, ht _ hq]
    change execute i s = some t at he
    unfold execute at he
    split at he
    · refine ⟨hp, (Option.some.inj he).trans (heq.trans ?_)⟩
      split <;> rfl
    · contradiction

private theorem checkBranch_code (i : Arm64.Instr) (c : Cond) (pc off yes no : Word)
    (hl : lower i = some (running ++ jumpIf c off)) :
    checkBranch i c pc yes no = ((pc + off == yes) && (pc + 4#64 == no)) := by
  unfold checkBranch IsaLowering.checkTransfer
  change (lower i).any _ = _
  rw [hl]
  let q : BranchFlow := ⟨⟨pc, 0⟩, none⟩
  let post : BranchFlow → Bool := fun x => x.taken.any (fun b => x.flow.pc == if b then yes else no)
  change (((branchTransfer c).assume q c true).any
        (fun x => ((branchTransfer c).step x (.setPc (target off))).any post) &&
      ((branchTransfer c).assume q c false).any
        (fun x => ((branchTransfer c).step x (.setPc nextPc)).any post)) = _
  simp [branchTransfer, flowTransfer, Known.eval, Flow.known, target, nextPc, BinOp.eval, q, post]

theorem checkBranch_cbz (w : Arm64.RegWidth) (nz : Bool) (r : Arm64.Reg)
    (pc off yes no : Word) :
    checkBranch (.cbz w nz r off) (testZero w nz r) pc yes no =
      ((pc + off == yes) && (pc + 4#64 == no)) :=
  checkBranch_code _ _ _ _ _ _ rfl

theorem checkBranch_tbz (w : Arm64.RegWidth) (nz : Bool) (r : Arm64.Reg) (bit : Nat)
    (pc off yes no : Word) :
    checkBranch (.tbz w nz r bit off) (testBit nz r bit) pc yes no =
      ((pc + off == yes) && (pc + 4#64 == no)) :=
  checkBranch_code _ _ _ _ _ _ rfl

theorem checkBranch_bCond (c : Arm64.CondCode) (pc off yes no : Word) :
    checkBranch (.bCond c off) (condition c) pc yes no =
      ((pc + off == yes) && (pc + 4#64 == no)) :=
  checkBranch_code _ _ _ _ _ _ rfl

private theorem flow_read (s : Arm64.State) (q : Flow) (r : Arm64.Reg) :
    (read r).eval (flowView s q) = (read r).eval (view s) := by
  cases r with
  | gpr idx =>
    by_cases hi : idx = 31#5 <;> simp [flowView, VExp.eval, MState.setReg, read, hi]
  | sp => rfl
  | xzr => rfl

theorem flow_testZero (s : Arm64.State) (q : Flow) (w : Arm64.RegWidth) (nz : Bool) (r : Arm64.Reg) :
    (testZero w nz r).eval (flowView s q) = (testZero w nz r).eval (view s) := by
  cases nz <;> simp only [testZero, Bool.false_eq_true, ↓reduceIte, CExp.eval, VExp.eval,
    eval_width, flow_read]

theorem flow_testBit (s : Arm64.State) (q : Flow) (nz : Bool) (r : Arm64.Reg) (bit : Nat) :
    (testBit nz r bit).eval (flowView s q) = (testBit nz r bit).eval (view s) := by
  by_cases hb : bit < 64
  · simp only [testBit, hb, ↓reduceIte, CExp.eval, VExp.eval, flow_read]
  · cases nz <;> simp [testBit, hb, CExp.eval]

theorem flow_condition (s : Arm64.State) (q : Flow) (c : Arm64.CondCode) :
    (condition c).eval (flowView s q) = (condition c).eval (view s) := by
  cases c <;> rfl

theorem checked_cbz (s : Arm64.State) (hs : s.status = .Running) (P : Perm)
    (w : Arm64.RegWidth) (nz : Bool) (r : Arm64.Reg) (off : Word) :
    InstrOk P (.cbz w nz r off) s ∧
      A64.exec (.cbz w nz r off) s =
        if (if nz then (s.readReg w r == 0#64) != true else s.readReg w r == 0#64) then
          s.setPC (s.pc + off) else s.advancePC := by
  have hc : checkBranch (.cbz w nz r off) (testZero w nz r) s.pc (s.pc + off) (s.pc + 4#64) = true := by
    rw [checkBranch_cbz]
    simp
  simpa only [eval_testZero, Arm64.State.setPC, Arm64.State.advancePC] using checkBranch_sound hs P (fun q => flow_testZero s q w nz r) hc

theorem checked_tbz (s : Arm64.State) (hs : s.status = .Running) (P : Perm)
    (w : Arm64.RegWidth) (nz : Bool) (r : Arm64.Reg) (bit : Nat) (off : Word) :
    InstrOk P (.tbz w nz r bit off) s ∧
      A64.exec (.tbz w nz r bit off) s =
        if ((s.readReg64 r).getLsbD bit == nz) then s.setPC (s.pc + off) else s.advancePC := by
  have hc : checkBranch (.tbz w nz r bit off) (testBit nz r bit) s.pc (s.pc + off) (s.pc + 4#64) = true := by
    rw [checkBranch_tbz]
    simp
  simpa only [eval_testBit, Arm64.State.setPC, Arm64.State.advancePC] using checkBranch_sound hs P (fun q => flow_testBit s q nz r bit) hc

theorem checked_bCond (s : Arm64.State) (hs : s.status = .Running) (P : Perm)
    (c : Arm64.CondCode) (off : Word) :
    InstrOk P (.bCond c off) s ∧ A64.exec (.bCond c off) s =
      if Arm64.ConditionHolds c s.pstate then s.setPC (s.pc + off) else s.advancePC := by
  have hc : checkBranch (.bCond c off) (condition c) s.pc (s.pc + off) (s.pc + 4#64) = true := by
    rw [checkBranch_bCond]
    simp
  simpa only [eval_condition, Arm64.State.setPC, Arm64.State.advancePC] using checkBranch_sound hs P (fun q => flow_condition s q c) hc

end NoCompiler.A64.Lower
