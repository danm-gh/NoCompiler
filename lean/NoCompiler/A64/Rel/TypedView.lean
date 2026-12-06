import NoCompiler.Rel.TypeView
import NoCompiler.A64.Sound.Entry
import NoCompiler.A64.Rel.SoundStep

/-!
# The AArch64 typed checker's point type as a `TyView`

docs/rel/type-guided.md §2. The relational checker reads from an AArch64 point type `Ty` what
`Rel.TyView` describes: the registers that hold `int(e)` (in the relational numbering: x0–x30 are
0–30, sp is 31, as `regN`), the facts, and the entry registers' variables. `tyView_holds`: the
typed invariant `Holds` at a state gives the view's `Holds` over the entry and current registers,
so `TyView.entails_sound` turns an entailed fact into a fact about the state.

Capabilities are not in this view yet (milestone 3 of type-guided checking).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel NoCompiler.Typed Arm64

/-- What the relational checker reads from the point type `S` of `f`. -/
def tyView (f : Fn) (S : Ty) : TyView where
  regs := S.regs.map fun p => (p.1.val, p.2)
  facts := S.facts
  ent := f.regVar.map fun p => (p.1.val, p.2)

theorem regN_val (s : Arm64.State) (r : Reg) : regN s r.val = A64.reg s r := by
  simp [regN, r.isLt]

/-- The typed invariant at a state gives the view's content over the entry registers (`s0`) and
    the registers of the state. -/
theorem tyView_holds {f : Fn} {T : TokEnv} {ιp : Val} {F : TokFp} {s0 s : Arm64.State} {S : Ty}
    {ι : Val} (hn : f.protectedVars.Nodup) (h : Holds f (f.env T ιp F s0) S s ι) :
    (tyView f S).Holds (regN s0) (regN s) ι where
  facts c hc := h.facts c hc
  regs p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rw [regN_val]; exact h.regs q hq
  ent p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hprot : q.2 ∈ f.protectedVars := by
      unfold Fn.protectedVars
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))
    rw [h.prot q.2 hprot, regN_val]
    exact entryVal_reg hn ιp s0 hq
  caps c hc := by simp [tyView] at hc
  sep c hc := by simp [tyView] at hc

end NoCompiler.A64.Rel
