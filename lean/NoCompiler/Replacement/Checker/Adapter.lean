import NoCompiler.Core.RelComposition
import NoCompiler.Rel.Composition.Point
import NoCompiler.Rel.Composition.CallProof

/-!
The RV64 relational and typed checkers' theorems as `Core.RegionRefines`
(docs/implementation/replacement-notes.md §7): the adapter through which a checked region pair enters the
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

/-- **Region refinement from semantic evidence.** Both functions meet their signatures on their
    own code (`Meets`, by a checker or by hand), the pair meets `ZoneEquiv`, and every contract
    entry gives the right precondition and the certificate's entry and unary facts (`hin`).
    The right side is total from its `Meets`. -/
theorem regionRefines_of_meetsZ {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv}
    (mL : Meets cL [(fL.entry, 4 * fL.size)] fL.entry T fL.sig)
    (mR : Meets cR [(fR.entry, 4 * fR.size)] fR.entry T fR.sig)
    (hrel : ZoneEquiv cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry X)
    (hin : ∀ s t (a : Val × TokFp), Entry [(fL.entry, 4 * fL.size)] fL.entry s →
      fL.sig.Pre T a.1 a.2 s → Entry [(fR.entry, 4 * fR.size)] fR.entry t →
      ZoneEntry X.entryZone fR.entry s t →
      fR.sig.Pre T a.1 a.2 t ∧ X.Pre s ∧
        X.UniFrom cL [(fL.entry, 4 * fL.size)] cR [(fR.entry, 4 * fR.size)] s t) :
    Core.RegionRefines (Step cL Perm.top) (Step cR Perm.top)
      (inDom [(fL.entry, 4 * fL.size)]) (inDom [(fR.entry, 4 * fR.size)])
      (typedZContract fL fR X T) := by
  rintro s t ⟨heL, ⟨a, hpL⟩, heR, zt⟩
  obtain ⟨hpR, hXpre, huni⟩ := hin s t a heL hpL heR zt
  have eq := equiv_of_meets_leftZ mL mR hrel s t a a heL hpL heR hpR hXpre huni zt
  refine ⟨fun _ l r _ hl hr => eq.2.2.2 l r (run_iff_core.mpr hl) (run_iff_core.mpr hr), fun _ => ?_⟩
  exact (exec_top (mR a t heR hpR)).mono (fun _ _ => trivial)

/-- **Adapter.** The certificates of `equiv_of_typed_leftZ` give `RegionRefines`: every pair of
    finished runs from contract entries meets `ObsFrom`, and the right side is total (from its
    typed check), whether or not the left one is. The checker results enter only here, through
    `Fn.check_sound_leaf`, `zoneEquiv_of_checkV` and `uni_soundZ`. -/
theorem regionRefines_of_typedZ {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv}
    (hcL : fL.check cL = true) (hcR : fR.check cR = true) (hnL : fL.callees = [])
    (hnR : fR.callees = []) (hpL' : fL.sig.isPartial = false) (hpR' : fR.sig.isPartial = false)
    (hck : checkV cL [(fL.entry, 4 * fL.size)] fL.entry cR [(fR.entry, 4 * fR.size)] fR.entry X = true)
    (ht : TableOk X.table)
    (hpre : sigPreOk2 fL.sig fR.sig X.pre = true) (hu : X.uniOkWith fL fR = true)
    (hw : sigWeaker fL.sig fR.sig = true) (hmf : fR.sig.memFree = true) :
    Core.RegionRefines (Step cL Perm.top) (Step cR Perm.top)
      (inDom [(fL.entry, 4 * fL.size)]) (inDom [(fR.entry, 4 * fR.size)])
      (typedZContract fL fR X T) :=
  regionRefines_of_meetsZ (Fn.check_sound_leaf fL cL T hcL hnL hpL')
    (Fn.check_sound_leaf fR cR T hcR hnR hpR') (zoneEquiv_of_checkV hck ht)
    fun s t a heL hpL heR zt =>
      have hpR0 := sigWeaker_sound hw hpL fR.entry
      have hpR : fR.sig.Pre T a.1 a.2 t := Typed.Sig.pre_of_regs hmf hpR0 (fun r => zt.regs r)
      ⟨hpR, sigPre2_sound hpre hpL hpR0,
        uni_soundZ hcL hcR hnL hnR hpL' hpR' hu heL hpL heR hpR zt.regs⟩

/-! ## Regions with added helpers (right side calls new functions)

The right function may call **added helpers**: functions of the candidate only, placed in free
space and typed on the candidate image. Its domain is then `DR` (its own code and the helpers'
domains, e.g. `fR.domIn E` of the helpers' environment), its totality comes from its `Meets` on
`DR` (Theorem D over the helpers), and the relational certificate is checked on `DR` (the
symbolic executor follows the calls into the helpers). Unary cut facts are left-only. -/

/-- Unary cut facts only on the left (the right side's points are not one function's). -/
def Cert.uniOkL (fL : Fn) (X : Cert) : Bool :=
  X.cuts.all fun C => (C.retL || uniCheck false fL C.pcL C.uniL) && C.uniR.isEmpty

/-- The left part of `uni_soundZ` (the right side has no unary facts). -/
theorem uniFrom_leftOnly {cL cR : Code} {fL : Fn} {X : Cert} {T : TokEnv} {DR : Dom}
    (hcL : fL.check cL = true) (hnL : fL.callees = []) (hpL' : fL.sig.isPartial = false)
    (hu : X.uniOkL fL = true) {s t : State} {a : Val × TokFp}
    (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s) (hpL : fL.sig.Pre T a.1 a.2 s) :
    X.UniFrom cL [(fL.entry, 4 * fL.size)] cR DR s t := by
  have hsL := check_struct hcL
  intro C hC
  have h := List.all_eq_true.1 hu C hC
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hret u hs hpc hx f hf _ => ?_, fun _ _ _ _ f hf _ => ?_⟩
  · rw [hret] at h1
    exact uniCheck_sound (by simpa using h1) hsL
      (reach_inv hcL hpL' hnL (fun k hk => fL.pcOf_mem hsL hk) heL hpL u hs) hpc hx f hf
  · rw [h2] at hf; cases hf

/-- `equiv_of_typed_leftZ` with the right side on a domain `DR` given by its `Meets`. -/
theorem equiv_of_typed_leftZH {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv} {DR : Dom}
    (hcL : fL.check cL = true) (hnL : fL.callees = []) (hpL' : fL.sig.isPartial = false)
    (hMR : Meets cR DR fR.entry T fR.sig)
    (hck : checkV cL [(fL.entry, 4 * fL.size)] fL.entry cR DR fR.entry X = true)
    (ht : TableOk X.table) (hpre : sigPreOk2 fL.sig fR.sig X.pre = true)
    (hu : X.uniOkL fL = true ∨ (fR.check cR = true ∧ fR.callees = [] ∧
      fR.sig.isPartial = false ∧ DR = [(fR.entry, 4 * fR.size)] ∧ X.uniOkWith fL fR = true))
    (hw : sigWeaker fL.sig fR.sig = true) (hmf : fR.sig.memFree = true)
    (s t : State) (a : Val × TokFp) (heL : Entry [(fL.entry, 4 * fL.size)] fL.entry s)
    (hpL : fL.sig.Pre T a.1 a.2 s) (heR : Entry DR fR.entry t)
    (zt : ZoneEntry X.entryZone fR.entry s t) :
    (∀ sL, Run cL [(fL.entry, 4 * fL.size)] s sL → (fL.sig.spec T).Done a s sL) ∧
    Exec cR ((fR.sig.spec T).perm a t) DR ((fR.sig.spec T).Done a t) t ∧
    (∀ sL sR, Run cL [(fL.entry, 4 * fL.size)] s sL → Run cR DR t sR →
      ObsFrom X.obs s sL sR t.mem) := by
  have hpR0 := sigWeaker_sound hw hpL fR.entry
  have hpR : fR.sig.Pre T a.1 a.2 t := Typed.Sig.pre_of_regs hmf hpR0 (fun r => zt.regs r)
  have eL := Fn.check_sound_leaf fL cL T hcL hnL hpL' a s heL hpL
  have hent : RelEntry [(fL.entry, 4 * fL.size)] DR s :=
    ⟨heL.live, heL.ret, by rw [← zt.regs]; exact heR.ret, heL.retAligned⟩
  refine ⟨Exec.run_all eL, hMR a t heR hpR, fun l r rl rr => ?_⟩
  have uni : X.UniFrom cL [(fL.entry, 4 * fL.size)] cR DR s t := by
    rcases hu with hu | ⟨hcR, hnR, hpR', rfl, hu⟩
    · exact uniFrom_leftOnly hcL hnL hpL' hu heL hpL
    · exact uni_soundZ hcL hcR hnL hnR hpL' hpR' hu heL hpL heR hpR zt.regs
  exact checkV_soundZ hck ht heL.pc hent (sigPre2_sound hpre hpL hpR0) uni zt rl rr

/-- The contract of `regionRefines_of_typedZH`: `typedZContract` with the right entry on `DR`. -/
def typedZContractH (fL fR : Fn) (DR : Dom) (X : Cert) (T : TokEnv) :
    Core.RegionContract State where
  Rin s t := Entry [(fL.entry, 4 * fL.size)] fL.entry s ∧
    (∃ a : Val × TokFp, fL.sig.Pre T a.1 a.2 s) ∧
    Entry DR fR.entry t ∧ ZoneEntry X.entryZone fR.entry s t
  Rout s t l r := ObsFrom X.obs s l r t.mem

/-- **Adapter with added helpers.** -/
theorem regionRefines_of_typedZH {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv} {DR : Dom}
    (hcL : fL.check cL = true) (hnL : fL.callees = []) (hpL' : fL.sig.isPartial = false)
    (hMR : Meets cR DR fR.entry T fR.sig)
    (hck : checkV cL [(fL.entry, 4 * fL.size)] fL.entry cR DR fR.entry X = true)
    (ht : TableOk X.table) (hpre : sigPreOk2 fL.sig fR.sig X.pre = true)
    (hu : X.uniOkL fL = true ∨ (fR.check cR = true ∧ fR.callees = [] ∧
      fR.sig.isPartial = false ∧ DR = [(fR.entry, 4 * fR.size)] ∧ X.uniOkWith fL fR = true))
    (hw : sigWeaker fL.sig fR.sig = true) (hmf : fR.sig.memFree = true) :
    Core.RegionRefines (Step cL Perm.top) (Step cR Perm.top)
      (inDom [(fL.entry, 4 * fL.size)]) (inDom DR) (typedZContractH fL fR DR X T) := by
  rintro s t ⟨heL, ⟨a, hpL⟩, heR, zt⟩
  have eq := equiv_of_typed_leftZH hcL hnL hpL' hMR hck ht hpre hu hw hmf s t a heL hpL heR zt
  exact ⟨fun _ l r _ hl hr => eq.2.2 l r (run_iff_core.mpr hl) (run_iff_core.mpr hr),
    fun _ => (exec_top eq.2.1).mono (fun _ _ => trivial)⟩

/-! ## Regions whose functions call other functions (both sides on domains given by `Meets`)

The left function may call functions too (e.g. **unchanged functions** of the original, typed on
its image): its domain is then `DL` (its code and its callees' domains), its totality comes from
its `Meets` on `DL` (Theorem D over its callees; used by the caller, `RegionRefines` does not
need it), and the relational certificate is checked on `DL` and `DR` (the symbolic executor
follows the calls on both sides). No unary cut facts. -/

/-- With no unary facts, `UniFrom` holds of any two entries. -/
theorem uniFrom_of_noUni {X : Cert} (h : X.noUni = true) (cL : Code) (DL : Dom) (cR : Code)
    (DR : Dom) (s t : State) : X.UniFrom cL DL cR DR s t := by
  intro C hC
  have := List.all_eq_true.1 h C hC
  simp only [Bool.and_eq_true, List.isEmpty_iff] at this
  refine ⟨fun _ _ _ _ _ f hf => ?_, fun _ _ _ _ f hf => ?_⟩
  · rw [this.1] at hf; cases hf
  · rw [this.2] at hf; cases hf

/-- The contract of `regionRefines_of_typedC`: both entries on their domains `DL`, `DR`. -/
def typedZContractC (fL fR : Fn) (DL DR : Dom) (X : Cert) (T : TokEnv) :
    Core.RegionContract State where
  Rin s t := Entry DL fL.entry s ∧ (∃ a : Val × TokFp, fL.sig.Pre T a.1 a.2 s) ∧
    Entry DR fR.entry t ∧ ZoneEntry X.entryZone fR.entry s t
  Rout s t l r := ObsFrom X.obs s l r t.mem

/-- **Adapter with calls on both sides.** -/
theorem regionRefines_of_typedC {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv}
    {DL DR : Dom} (hMR : Meets cR DR fR.entry T fR.sig)
    (hck : checkV cL DL fL.entry cR DR fR.entry X = true)
    (ht : TableOk X.table) (hpre : sigPreOk2 fL.sig fR.sig X.pre = true)
    (hu : X.noUni = true) (hw : sigWeaker fL.sig fR.sig = true)
    (hmf : fR.sig.memFree = true) :
    Core.RegionRefines (Step cL Perm.top) (Step cR Perm.top)
      (inDom DL) (inDom DR) (typedZContractC fL fR DL DR X T) := by
  rintro s t ⟨heL, ⟨a, hpL⟩, heR, zt⟩
  have hpR0 := sigWeaker_sound hw hpL fR.entry
  have hpR : fR.sig.Pre T a.1 a.2 t := Typed.Sig.pre_of_regs hmf hpR0 (fun r => zt.regs r)
  have hent : RelEntry DL DR s :=
    ⟨heL.live, heL.ret, by rw [← zt.regs]; exact heR.ret, heL.retAligned⟩
  refine ⟨fun _ l r _ hl hr => ?_, fun _ => (exec_top (hMR a t heR hpR)).mono (fun _ _ => trivial)⟩
  exact checkV_soundZ hck ht heL.pc hent (sigPre2_sound hpre hpL hpR0)
    (uniFrom_of_noUni hu cL DL cR DR s t) zt (run_iff_core.mpr hl) (run_iff_core.mpr hr)

end NoCompiler.Rel
