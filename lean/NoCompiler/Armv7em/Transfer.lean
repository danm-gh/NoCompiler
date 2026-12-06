import NoCompiler.Armv7em.Lower
import NoCompiler.Generic.Transfer

namespace NoCompiler.Armv7em
open Shared Generic

namespace Lower

structure Flow where
  pc : Addr32
  it : BitVec 8

namespace Flow

def holds (entry : State) (q : Flow) (s : MState 32 Reg Aux) : Prop :=
  s = view { entry with pc := q.pc, itState := q.it }

def advance (it : BitVec 8) : BitVec 8 :=
  if (it.toNat &&& 0xF) != 0 then State.itAdvance it else it

private def step (q : Flow) : Op → Option Flow
  | .setPc e => (Known.eval (fun _ => none) q.pc (fun _ => none) e).map fun pc => { q with pc }
  | .opaque .advanceIT [] [] => some { q with it := advance q.it }
  | _ => none

def transfer : Transfer 32 Reg Opaque Flow where
  step := step
  assume := fun q _ _ => some q

theorem sound (P : Perm32) (entry : State) : Transfer.Sound transfer sem P (holds entry) := by
  constructor
  · intro q q' op s hc hs
    unfold holds at hs
    subst s
    cases op <;> simp [transfer, step] at hc
    case setPc e =>
      cases hv : Known.eval (fun _ => none) q.pc (fun _ => none) e <;> simp [hv] at hc
      subst q'
      rename_i pc
      let initial := view { entry with pc := q.pc, itState := q.it }
      have he := Known.eval_sound (s := initial) (by simp) rfl (by simp) hv
      refine ⟨view { entry with pc := pc, itState := q.it }, [], ?_, rfl, by simp⟩
      change (Out.ok { initial with pc := e.eval initial }, []) = _
      rw [he]
      rfl
    case «opaque» x ds srcs =>
      cases x <;> cases ds <;> cases srcs <;> simp at hc
      subst q'
      exact ⟨_, [], rfl, rfl, by simp⟩
  · intro q c s h
    exact ⟨q, rfl, h⟩

/-- The checker treats an inactive IT block as canonical zero. -/
def entry (pc : Addr32) (it : BitVec 8) : Flow :=
  ⟨pc, if (it.toNat &&& 0xF) != 0 then it else 0#8⟩

def checkNop (width : Nat) (pc : Addr32) (it : BitVec 8) (post : Flow → Bool) : Bool :=
  (isa .base).checkTransfer (.nop width) fun ops => transfer.check ops (entry pc it) post

theorem checkNop_eq (width : Nat) (pc : Addr32) (it : BitVec 8) (post : Flow → Bool) :
    checkNop width pc it post =
      post ⟨pc + BitVec.ofNat 32 width, if (it.toNat &&& 0xF) != 0 then State.itAdvance it else 0#8⟩ := by
  change post ⟨pc + BitVec.ofNat 32 width, advance (entry pc it).it⟩ = _
  simp [entry, advance]
  split <;> simp_all

theorem checkNop_sound (prof : Profile) (P : Perm32) {s : State} {pc : Addr32} {it : BitVec 8}
    {width : Nat} {post : Flow → Bool} (hpc : s.pc = pc) (hit : s.itState = it)
    (hwf : !s.inITBlock → s.itState = 0#8) (hc : checkNop width pc it post = true) :
    ∃ q, InstrOk prof P (.nop width) s ∧
      exec prof (.nop width) s = some { s with pc := q.pc, itState := q.it } ∧ post q = true := by
  have hi : s.itState = (entry pc it).it := by
    simp only [entry]
    split
    · exact hit
    · rename_i hn
      apply hwf
      simp [State.inITBlock, hit] at hn ⊢
      exact hn
  have hs : holds s (entry pc it) (view s) := by
    unfold holds
    have hp : s.pc = (entry pc it).pc := hpc
    rw [← hi, ← hp]
  obtain ⟨s', q, hp, he, hs', hpost⟩ :=
    Transfer.checkInstruction_sound (isa prof) transfer (sound P s) hs hc
  have heq : s' = { s with pc := q.pc, itState := q.it } :=
    (isa prof).unview_view s' ▸
      ((isa prof).unview_view { s with pc := q.pc, itState := q.it } ▸ congrArg unview hs')
  exact ⟨q, hp, heq ▸ he, hpost⟩

end Flow
end Lower
end NoCompiler.Armv7em
