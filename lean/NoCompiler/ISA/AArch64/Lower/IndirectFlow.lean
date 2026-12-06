import NoCompiler.ISA.AArch64.Lower.Flow

namespace NoCompiler.A64.Lower

open Shared Generic

structure IndirectFlow where
  flow : Flow
  jumped : Bool := false

def indirectTransfer (r : Arm64.Reg) : Transfer 64 Slot Opaque IndirectFlow where
  step q op :=
    if q.jumped then none else
    match op with
    | .setPc e => if e = read r then some { q with jumped := true } else none
    | op => (flowTransfer.step q.flow op).map (fun flow => { q with flow })
  assume q _ _ := some q

def indirectView (s : Arm64.State) (r : Arm64.Reg) (q : IndirectFlow) : MState 64 Slot Arm64.State :=
  flowView s { q.flow with pc := if q.jumped then s.readReg64 r else q.flow.pc }

private theorem indirectRead (s : Arm64.State) (q : Flow) (r : Arm64.Reg) :
    (read r).eval (flowView s q) = s.readReg64 r := by
  change (read r).eval ((view (s.setPC q.pc)).setReg .scratch q.scratch) = _
  rw [eval_read_scratch]
  cases r <;> rfl

theorem indirectTransfer_sound (s : Arm64.State) (hs : s.status = .Running) (P : Perm)
    (r : Arm64.Reg) :
    Transfer.Sound (indirectTransfer r) sem P (fun q m => m = indirectView s r q) := by
  constructor
  · intro q q' op m he hm
    subst m
    cases hq : q.jumped
    · have hm : indirectView s r q = flowView s q.flow := by
        simp [indirectView, hq]
      rw [hm]
      have keep {op : Op} {flow' : Flow}
          (hf : flowTransfer.step q.flow op = some flow') :
          ∃ m es, MOp.step sem (flowView s q.flow) op = (.ok m, es) ∧
            m = indirectView s r ⟨flow', false⟩ ∧ ∀ e ∈ es, e.allowedBy P := by
        obtain ⟨m, es, hr, hv, hp⟩ := (flowTransfer_sound s hs P).step hf rfl
        exact ⟨m, es, hr, by simpa [indirectView] using hv, hp⟩
      cases op
      case setPc e =>
        simp only [indirectTransfer, hq, Bool.false_eq_true, ↓reduceIte] at he
        split at he
        · rename_i hex
          subst e
          cases he
          refine ⟨_, [], ?_, rfl, by simp⟩
          simp only [MOp.step, indirectRead, indirectView, ↓reduceIte]
          rfl
        · contradiction
      all_goals
        simp only [indirectTransfer, hq, Bool.false_eq_true, ↓reduceIte] at he
        obtain ⟨flow', hf, rfl⟩ := Option.map_eq_some_iff.mp he
        exact keep hf
    · simp [indirectTransfer, hq] at he
  · intro q c m hm
    exact ⟨q, rfl, hm⟩

def checkIndirect (i : Arm64.Instr) (r : Arm64.Reg) (pc : Word) : Bool :=
  isa.checkTransfer i (fun ops => (indirectTransfer r).check ops ⟨⟨pc, 0⟩, false⟩ (·.jumped))

theorem checkIndirect_ret (r : Arm64.Reg) (pc : Word) : checkIndirect (.ret r) r pc = true := by
  change ((indirectTransfer r).step ⟨⟨pc, 0⟩, false⟩ (.setPc (read r))).any (·.jumped) = true
  simp [indirectTransfer]

theorem checkIndirect_sound {s : Arm64.State} (hs : s.status = .Running) (P : Perm)
    {i : Arm64.Instr} {r : Arm64.Reg} (h : checkIndirect i r s.pc = true) :
    InstrOk P i s ∧ A64.exec i s = s.setPC (s.readReg64 r) := by
  have hi : view s = indirectView s r ⟨⟨s.pc, 0⟩, false⟩ := (flowStart s).symm
  obtain ⟨t, q, hok, he, hview, hpost⟩ := Transfer.checkInstruction_sound isa (indirectTransfer r)
    (indirectTransfer_sound s hs P r) hi h
  change view t = indirectView s r q at hview
  change q.jumped = true at hpost
  have ht : t = s.setPC (s.readReg64 r) := by
    rw [← unview_view t, hview, indirectView, hpost, unview_flowView]
    rfl
  change execute i s = some t at he
  unfold execute at he
  split at he
  · exact ⟨hok, (Option.some.inj he).trans ht⟩
  · contradiction

end NoCompiler.A64.Lower
