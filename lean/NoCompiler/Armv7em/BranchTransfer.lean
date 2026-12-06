import NoCompiler.Armv7em.Lower
import NoCompiler.Generic.Transfer

namespace NoCompiler.Armv7em
open Shared Generic

namespace Lower

structure Flow where
  pc : Addr32
  it : BitVec 8

namespace Flow

def advance (it : BitVec 8) : BitVec 8 :=
  if (it.toNat &&& 0xF) != 0 then State.itAdvance it else it

/-- The typed policy treats an inactive IT block as canonical zero. -/
def entry (pc : Addr32) (it : BitVec 8) : Flow :=
  ⟨pc, if (it.toNat &&& 0xF) != 0 then it else 0#8⟩

end Flow

structure BranchFlow extends Flow where
  scratch : Word32 := 0

namespace BranchFlow

private def knownReg (q : BranchFlow) : Reg → Option Word32
  | none => some q.scratch
  | some _ => none

private def knownFlag : FlagBit → Option Bool := fun _ => none

private def image (s : State) (q : BranchFlow) : MState 32 Reg Aux :=
  (view { s with pc := q.pc, itState := q.it }).setReg none q.scratch

def holds (s : State) (q : BranchFlow) (m : MState 32 Reg Aux) : Prop := m = image s q

private theorem reg_sound (s : State) (q : BranchFlow) :
    ∀ r x, knownReg q r = some x → (image s q).reg r = x := by
  intro r x hx
  cases r
  · simpa [knownReg, image, MState.setReg] using hx
  · simp [knownReg] at hx

private def test (q : BranchFlow) : CExp 32 Reg → Option Bool :=
  Known.cond (knownReg q) q.pc knownFlag

private theorem test_sound (s : State) (q : BranchFlow) {c : CExp 32 Reg} {b : Bool}
    (h : test q c = some b) : c.eval (image s q) = b :=
  Known.cond_sound (reg_sound s q) rfl (by simp [knownFlag]) h

private def decideIT (entryIT : BitVec 8) (isBranch : Bool) (it : BitVec 8) : Option Word32 :=
  let mask := it.toNat &&& 0xF
  if mask = 0 then some 0
  else if isBranch && mask != 8 then some 2
  else if it = entryIT then some 0 else none

private def step (entryIT : BitVec 8) (q : BranchFlow) : Op → Option BranchFlow
  | .setPc e => (Known.eval (knownReg q) q.pc knownFlag e).map fun pc => { q with pc }
  | .setReg none e =>
    (Known.eval (knownReg q) q.pc knownFlag e).map fun scratch => { q with scratch }
  | .guard c => if test q c = some true then some q else none
  | .opaque .advanceIT [] [] => some { q with it := Flow.advance q.it }
  | .opaque (.setIT bits) [] [] => some { q with it := bits }
  | .opaque .itActive [none] [] =>
    some { q with scratch := if q.it.toNat &&& 0xF = 0 then 0 else 1 }
  | .opaque (.itDecision branch) [none] [] =>
    (decideIT entryIT branch q.it).map fun scratch => { q with scratch }
  | _ => none

def transfer (entryIT : BitVec 8) : Transfer 32 Reg Opaque BranchFlow where
  step := step entryIT
  assume q c taken := if test q c = some (!taken) then none else some q

private theorem decision_sound {entryIT it : BitVec 8} {flags : Flags} {halted : Bool}
    (htaken : it = entryIT → (it.toNat &&& 0xF) != 0 →
      condHolds (BitVec.ofNat 4 (it.toNat >>> 4)) flags.n flags.z flags.c flags.v = true)
    {branch : Bool} {v : Word32} (h : decideIT entryIT branch it = some v) :
    (sem.opSem (.itDecision branch) [] flags (it, halted)).1 = [v] := by
  by_cases hz : it.toNat &&& 15 = 0
  · simpa [decideIT, sem, hz] using h
  by_cases hb : branch = true ∧ it.toNat &&& 15 ≠ 8
  · simpa [decideIT, sem, hz, hb] using h
  by_cases he : it = entryIT
  · subst entryIT
    simpa [decideIT, sem, hz, hb, htaken rfl (by simp [hz])] using h
  · simp [decideIT, hz, hb, he] at h

theorem sound (P : Perm32) (s : State) (entryIT : BitVec 8) (hit : s.itState = entryIT)
    (htaken : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true) :
    Transfer.Sound (transfer entryIT) sem P (holds s) := by
  constructor
  · intro q q' op m hc hm
    unfold holds at hm
    subst m
    cases op <;> try simp [transfer, step] at hc
    case setPc e =>
      cases hv : Known.eval (knownReg q) q.pc knownFlag e <;> simp [transfer, step, hv] at hc
      subst q'
      have he := Known.eval_sound (s := image s q) (reg_sound s q) rfl (by simp [knownFlag]) hv
      refine ⟨_, [], ?_, rfl, by simp⟩
      change (Out.ok { image s q with pc := e.eval (image s q) }, []) = _
      rw [he]
      rfl
    case setReg r e =>
      cases r <;> simp [transfer, step] at hc
      cases hv : Known.eval (knownReg q) q.pc knownFlag e <;> simp [hv] at hc
      subst q'
      have he := Known.eval_sound (s := image s q) (reg_sound s q) rfl (by simp [knownFlag]) hv
      refine ⟨image s _, [], ?_, rfl, by simp⟩
      change (Out.ok ((image s q).setReg none (e.eval (image s q))), []) = _
      rw [he]
      simp [image, MState.setReg]
      funext r
      cases r <;> simp
    case guard c =>
      obtain ⟨hb, rfl⟩ := hc
      exact ⟨image s q, [], by simp [MOp.step, test_sound s q hb], rfl, by simp⟩
    case «opaque» x ds srcs =>
      cases x
      case condValue cond => simp [transfer, step] at hc
      case itActive =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rest =>
          cases r <;> cases rest <;> cases srcs <;> simp [transfer, step] at hc
          subst q'
          refine ⟨_, [], ?_, rfl, by simp⟩
          simp [MOp.step, sem, image, view, MState.setRegs, MState.setReg]
          funext r
          cases r <;> simp
      case setIT bits =>
        cases ds <;> cases srcs <;> simp [transfer, step] at hc
        subst q'
        exact ⟨_, [], rfl, rfl, by simp⟩
      case advanceIT =>
        cases ds <;> cases srcs <;> simp [transfer, step] at hc
        subst q'
        exact ⟨_, [], rfl, rfl, by simp⟩
      case itDecision branch =>
        cases ds with
        | nil => simp [transfer, step] at hc
        | cons r rest =>
          cases r <;> cases rest <;> cases srcs <;> simp [transfer, step] at hc
          cases hv : decideIT entryIT branch q.it <;> simp [hv] at hc
          subst q'
          have hcond : q.it = entryIT → (q.it.toNat &&& 0xF) != 0 →
              condHolds (BitVec.ofNat 4 (q.it.toNat >>> 4)) s.flagN s.flagZ s.flagC s.flagV = true := by
            intro he hn
            rw [← hit] at he
            rw [he] at hn ⊢
            have hh := htaken hn
            simpa [State.currentCond, show s.inITBlock = true from hn] using hh
          have hd : (sem.opSem (.itDecision branch) [] (image s q).flags (image s q).aux).1 = [_] :=
            decision_sound hcond hv
          refine ⟨image s _, [], ?_, rfl, by simp⟩
          simp only [MOp.step, List.map_nil, hd, MState.setRegs]
          simp [image, MState.setReg, sem]
          funext r
          cases r <;> simp
  · intro q c m h
    unfold holds at h
    subst m
    by_cases hc : test q c = some (!c.eval (image s q))
    · have he := test_sound s q hc
      cases hb : c.eval (image s q) <;> simp [hb] at he
    · exact ⟨q, by simp [transfer, hc], rfl⟩

end BranchFlow

def checkTaken (i : Instr) (pc : Addr32) (it : BitVec 8)
    (post : Flow → Bool) : Bool :=
  let initial := Flow.entry pc it
  (isa .base).checkTransfer i fun ops =>
    (BranchFlow.transfer initial.it).check ops ⟨initial, 0⟩ (fun q => post q.toFlow)

theorem checkTaken_sound (prof : Profile) (P : Perm32) {s : State} {pc : Addr32} {it : BitVec 8}
    {i : Instr} {post : Flow → Bool} (hpc : s.pc = pc) (hit : s.itState = it)
    (hwf : !s.inITBlock → s.itState = 0#8)
    (htaken : s.inITBlock = true → condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    (hc : checkTaken i pc it post = true) :
    ∃ q, InstrOk prof P i s ∧
      exec prof i s = some { s with pc := q.pc, itState := q.it } ∧ post q = true := by
  let initial := Flow.entry pc it
  have hsi : s.itState = initial.it := by
    simp only [initial, Flow.entry]
    split
    · exact hit
    · rename_i hn
      apply hwf
      simp [State.inITBlock, hit] at hn ⊢
      exact hn
  have hsp : s.pc = initial.pc := hpc
  have hs : BranchFlow.holds s ⟨initial, 0⟩ (view s) := by
    unfold BranchFlow.holds BranchFlow.image
    change view s = (view { s with pc := initial.pc, itState := initial.it }).setReg none 0
    rw [← hsi, ← hsp]
    simp [view, MState.setReg]
    funext r
    cases r <;> simp
  obtain ⟨s', q, hp, he, hs', hpost⟩ := Transfer.checkInstruction_sound (isa prof)
    (BranchFlow.transfer initial.it) (BranchFlow.sound P s initial.it hsi htaken) hs hc
  have heq := congrArg unview hs'
  have heq' : s' = { s with pc := q.pc, itState := q.it } := heq
  exact ⟨q.toFlow, hp, heq' ▸ he, hpost⟩

abbrev checkBranch (imm : Int) (width : Nat) :=
  checkTaken (.b imm width)

namespace Flow

abbrev checkNop (width : Nat) := checkTaken (.nop width)

theorem checkNop_eq (width : Nat) (pc : Addr32) (it : BitVec 8) (post : Flow → Bool) :
    checkNop width pc it post =
      post ⟨pc + BitVec.ofNat 32 width, if (it.toNat &&& 0xF) != 0 then State.itAdvance it else 0#8⟩ := by
  change post ⟨pc + BitVec.ofNat 32 width, advance (entry pc it).it⟩ = _
  simp [entry, advance]
  split <;> simp_all

end Flow
end Lower
end NoCompiler.Armv7em
