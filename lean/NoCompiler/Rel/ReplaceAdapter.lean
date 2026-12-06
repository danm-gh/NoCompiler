import NoCompiler.Core.RelComposition
import NoCompiler.Rel.Point
import NoCompiler.Rel.CallProof

/-!
The RV64 relational and typed checkers' theorems as `Core.RegionRefines`
(docs/rel/replacement.md §7): the adapter through which a checked region pair enters the
composition. It is a lemma about the *statement* of `equiv_of_typed_leftZ` (relational checker +
typed checker of both functions) and `Fn.check_sound_leaf`; no checker-internal format appears.

The domain of a side is `inDom D`: the pc in `D` and the process running, so that leaving it is
`Final D` (`not_inD_iff_final`). Steps are `Step c Perm.top`.

Kept minimal on purpose (leaf regions: `callees = []`, `¬ isPartial`, `memFree`): it is the RV64
instance only. AArch64 and Thumb-2 enter through one ISA-generic adapter on the `Rel.Gen`
soundness theorems (`Rel/ReplaceGen.lean`), not through copies of this file.
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

/-- Running inside the code domain `D`. -/
def inDom (D : Dom) (s : State) : Prop := D.mem s.pc ∧ s.exit = none

/-- RV64's finished runs are `Core.Run` of the permission-free step inside `inDom`. -/
theorem run_iff_core {c : Code} {D : Dom} {s s' : State} :
    Run c D s s' ↔ Core.Run (Step c Perm.top) (inDom D) s s' := by
  constructor
  · intro h
    induction h with
    | done hf => exact .done (not_inD_iff_final.mpr hf)
    | step hd hs _ ih =>
      obtain ⟨_, _, _, hlive⟩ := hs.instrOk
      exact .step ⟨hd, hlive⟩ hs ih
  · intro h
    induction h with
    | done hf => exact .done (not_inD_iff_final.mp hf)
    | step hd hs _ ih => exact .step hd.1 hs ih

/-- A typed `Exec` under a permission is an `Exec` of the permission-free step: where the
    permitted step exists, every step is a permitted one (`Step.restrict`). -/
theorem exec_top {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State}
    (h : Exec c P D Q s) : Core.Exec (Step c Perm.top) (inDom D) Q s :=
  (exec_iff_core_live.mp h).lift (fun _ h => h) (fun _ _ h => h.mono (Shared.Perm.le_top P))
    (fun _ _ _ ⟨_, h1⟩ h' => h1.restrict h')

/-- The relational contract of a region checked by `equiv_of_typed_leftZ`: entries of both
    functions, the left signature's precondition, the right entry equal to the left one outside
    the entry zone; at the exits, `ObsFrom` (pc, exit, trace, outputs, memory outside the zone
    wherever the entry memories agree). -/
def typedZContract (fL fR : Fn) (X : Cert) (T : TokEnv) : Core.RegionContract State where
  Rin s t := Entry [(fL.entry, 4 * fL.size)] fL.entry s ∧
    (∃ a : Val × TokFp, fL.sig.Pre T a.1 a.2 s) ∧
    Entry [(fR.entry, 4 * fR.size)] fR.entry t ∧ ZoneEntry X.entryZone fR.entry s t
  Rout s t l r := ObsFrom X.obs s l r t.mem

/-- **Adapter.** The certificates of `equiv_of_typed_leftZ` give `RegionRefines`: every pair of
    finished runs from contract entries meets `ObsFrom`, and the right side is total (from its
    typed check), whether or not the left one is. -/
theorem regionRefines_of_typedZ {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv}
    (hcL : fL.check cL = true) (hcR : fR.check cR = true) (hnL : fL.callees = [])
    (hnR : fR.callees = []) (hpL' : fL.sig.isPartial = false) (hpR' : fR.sig.isPartial = false)
    (hck : checkV cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry X = true)
    (ht : TableOk X.table)
    (hpre : sigPreOk2 fL.sig fR.sig X.pre = true) (hu : X.uniOkWith fL fR = true)
    (hw : sigWeaker fL.sig fR.sig = true) (hmf : fR.sig.memFree = true) :
    Core.RegionRefines (Step cL Perm.top) (Step cR Perm.top)
      (inDom [(fL.entry, 4 * fL.size)]) (inDom [(fR.entry, 4 * fR.size)])
      (typedZContract fL fR X T) := by
  rintro s t ⟨heL, ⟨a, hpL⟩, heR, zt⟩
  have eq := equiv_of_typed_leftZ hcL hcR hnL hnR hpL' hpR' hck ht hpre hu hw hmf s t a heL hpL heR zt
  refine ⟨fun _ l r _ hl hr => eq.2.2.2 l r (run_iff_core.mpr hl) (run_iff_core.mpr hr), fun _ => ?_⟩
  have hpR : fR.sig.Pre T a.1 a.2 t :=
    Typed.Sig.pre_of_regs hmf (sigWeaker_sound hw hpL fR.entry) (fun r => zt.regs r)
  exact (exec_top (Fn.check_sound_leaf fR cR T hcR hnR hpR' a t heR hpR)).mono (fun _ _ => trivial)

end NoCompiler.Rel
