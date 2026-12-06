import NoCompiler.ISA.AArch64.Lower
import NoCompiler.Generic.Transfer

namespace NoCompiler.A64.Lower

open Shared Generic

/-- The control-only transfer keeps the whole native frame and tracks changes to
PC and the scratch register used by the running-state guard. -/
structure Flow where
  pc : Word
  scratch : Word := 0

def Flow.known (q : Flow) : Slot → Option Word
  | .scratch => some q.scratch
  | _ => none

def flowTransfer : Transfer 64 Slot Opaque Flow where
  step q
    | .opaque .running dst args =>
      if dst = [.scratch] ∧ args = [] then some { q with scratch := 1 } else none
    | .setReg .scratch e => (Known.eval q.known q.pc (fun _ => none) e).map
        (fun x => { q with scratch := x })
    | .guard c => if Known.cond q.known q.pc (fun _ => none) c = some true then some q else none
    | .setPc e => (Known.eval q.known q.pc (fun _ => none) e).map
        (fun x => { q with pc := x })
    | _ => none
  assume q _ _ := some q

def flowView (s : Arm64.State) (q : Flow) : MState 64 Slot Arm64.State :=
  ({ view s with pc := q.pc } : MState 64 Slot Arm64.State).setReg .scratch q.scratch

theorem flowStart (s : Arm64.State) : flowView s ⟨s.pc, 0⟩ = view s := by
  change ((view s).setReg .scratch 0) = view s
  simp only [view, MState.setReg, MState.mk.injEq, and_true]
  funext r
  cases r <;> rfl

theorem unview_flowView (s : Arm64.State) (q : Flow) : unview (flowView s q) = s.setPC q.pc := by
  rw [← unview_view (s.setPC q.pc)]
  rfl

private theorem flowEval (s : Arm64.State) (q : Flow) (e : Exp) (v : Word)
    (h : Known.eval q.known q.pc (fun _ => none) e = some v) : e.eval (flowView s q) = v :=
  Known.eval_sound (fun r x hx => by cases r <;> simp_all [Flow.known, flowView, MState.setReg])
    rfl (by simp) h

private theorem flowCond (s : Arm64.State) (q : Flow) (c : Cond) (b : Bool)
    (h : Known.cond q.known q.pc (fun _ => none) c = some b) : c.eval (flowView s q) = b :=
  Known.cond_sound (fun r x hx => by cases r <;> simp_all [Flow.known, flowView, MState.setReg])
    rfl (by simp) h

private theorem flowScratch (s : Arm64.State) (q : Flow) (v : Word) :
    (flowView s q).setReg .scratch v = flowView s { q with scratch := v } := by
  simp only [flowView, MState.setReg, MState.mk.injEq, and_true]
  funext r
  cases r <;> rfl

theorem flowTransfer_sound (s : Arm64.State) (hs : s.status = .Running) (P : Perm) :
    Transfer.Sound flowTransfer sem P (fun q m => m = flowView s q) := by
  constructor
  · intro q q' op m he hm
    subst m
    cases op with
    | setReg r expr =>
      cases r <;> simp only [flowTransfer] at he <;> try contradiction
      cases hx : Known.eval q.known q.pc (fun _ => none) expr with
      | none => simp [hx] at he
      | some v =>
        simp only [hx, Option.map_some, Option.some.injEq] at he
        subst q'
        refine ⟨_, [], ?_, rfl, by simp⟩
        simp only [MOp.step, flowEval s q expr v hx, flowScratch]
    | guard c =>
      simp only [flowTransfer] at he
      split at he
      · rename_i h
        injection he with he'
        subst q'
        exact ⟨_, [], by simp only [MOp.step, flowCond s q c true h, ↓reduceIte], rfl, by simp⟩
      · contradiction
    | setPc e =>
      simp only [flowTransfer] at he
      cases hx : Known.eval q.known q.pc (fun _ => none) e with
      | none => simp [hx] at he
      | some v =>
        simp only [hx, Option.map_some, Option.some.injEq] at he
        subst q'
        exact ⟨_, [], by simp only [MOp.step, flowEval s q e v hx]; rfl, rfl, by simp⟩
    | «opaque» cmd dst args =>
      cases cmd <;> simp only [flowTransfer] at he <;> try contradiction
      split at he
      · rename_i hshape
        injection he with h
        subst q'
        rcases hshape with ⟨rfl, rfl⟩
        refine ⟨_, [], ?_, rfl, by simp⟩
        have hr : (flowView s q).aux.status = .Running := hs
        simp only [MOp.step, List.map_nil, sem_running, hr, ↓reduceIte, MState.setRegs]
        rw [flowScratch]
        rfl
      · contradiction
    | _ => contradiction
  · intro q c m hm
    exact ⟨q, rfl, hm⟩

def checkFlow (i : Arm64.Instr) (pc target : Word) : Bool :=
  isa.checkTransfer i (fun ops => flowTransfer.check ops ⟨pc, 0⟩ (fun q => q.pc == target))

theorem checkFlow_nop (pc target : Word) :
    checkFlow .nop pc target = (pc + 4#64 == target) := rfl

theorem checkFlow_b (pc off target : Word) :
    checkFlow (.b off) pc target = (pc + off == target) := rfl

theorem checkFlow_sound {s : Arm64.State} (hs : s.status = .Running)
    (P : Perm) {i : Arm64.Instr} {target : Word} (h : checkFlow i s.pc target = true) :
    InstrOk P i s ∧ A64.exec i s = s.setPC target := by
  obtain ⟨t, q, hok, hr, hview, htarget⟩ := Transfer.checkInstruction_sound isa flowTransfer
    (flowTransfer_sound s hs P) (flowStart s).symm h
  change (q.pc == target) = true at htarget
  have hpc := beq_iff_eq.mp htarget
  have ht : t = s.setPC target := by
    change view t = flowView s q at hview
    rw [← unview_view t, hview, unview_flowView, hpc]
  change execute i s = some t at hr
  unfold execute at hr
  split at hr
  · exact ⟨hok, (Option.some.inj hr).trans ht⟩
  · contradiction

end NoCompiler.A64.Lower
