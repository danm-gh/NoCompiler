import NoCompiler.Rel.Replacement.Mixed.Dead

/-!
# A typed region whose path check uses goals proved by hand

`regionEqV_typed` gives a region's `RegionEqV` from `regionChecks`, whose path check is `checkV`
(the table only). A region whose path checker meets conditions it cannot decide is checked by
`checkVH` (the table and goals proved by hand, `HandOk`; docs/implementation/relational-checker.md,
"Hand-supplied lemmas and goals"). The lemmas here are `regionChecks`'s chain for a leaf left function with
`checkVH` in place of `checkV`, each check a hypothesis of its own (so that `checkVH`, which may
need `nocompiler.split`, is its own theorem):

- `checkVH_soundZ`: `checkV_soundZ` with the goals;
- `equiv_of_typed_leftZHH`: `equiv_of_typed_leftZH`;
- `regionRefines_of_typedZHH`: `regionRefines_of_typedZH`;
- `regionEqV_typedH`: `regionEqV_typed` (through `regionSegV`'s argument).

New lemmas only: no checker changes.
-/

namespace NoCompiler.Rel
open NoCompiler.Typed

/-- `checkV_soundZ` with goals proved by hand. -/
theorem checkVH_soundZ {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert} {hs : HandRefs}
    (h : checkVH cL DL eL cR DR eR X hs = true) (ht : TableOk X.table) (hh : HandOk hs)
    {s t l r : State} (hpc : s.pc = eL) (hent : RelEntry DL DR s) (hpre : X.Pre s)
    (uni : X.UniFrom cL DL cR DR s t) (zt : ZoneEntry X.entryZone eR s t) (runL : Run cL DL s l)
    (runR : Run cR DR t r) : ObsFrom X.obs s l r t.mem :=
  checkWith_soundZ (decH_sound hh (refutesV_sound ht)) h hpc hent hpre uni zt runL runR

/-- `equiv_of_typed_leftZH` with goals proved by hand. -/
theorem equiv_of_typed_leftZHH {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv} {DR : Dom}
    {hs : HandRefs} (hh : HandOk hs)
    (hcL : fL.check cL = true) (hnL : fL.callees = []) (hpL' : fL.sig.isPartial = false)
    (hMR : Meets cR DR fR.entry T fR.sig)
    (hck : checkVH cL [(fL.entry, 4 * fL.size)] fL.entry cR DR fR.entry X hs = true)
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
  exact checkVH_soundZ hck ht hh heL.pc hent (sigPre2_sound hpre hpL hpR0) uni zt rl rr

/-- `regionRefines_of_typedZH` with goals proved by hand. -/
theorem regionRefines_of_typedZHH {cL cR : Code} {fL fR : Fn} {X : Cert} {T : TokEnv} {DR : Dom}
    {hs : HandRefs} (hh : HandOk hs)
    (hcL : fL.check cL = true) (hnL : fL.callees = []) (hpL' : fL.sig.isPartial = false)
    (hMR : Meets cR DR fR.entry T fR.sig)
    (hck : checkVH cL [(fL.entry, 4 * fL.size)] fL.entry cR DR fR.entry X hs = true)
    (ht : TableOk X.table) (hpre : sigPreOk2 fL.sig fR.sig X.pre = true)
    (hu : X.uniOkL fL = true ∨ (fR.check cR = true ∧ fR.callees = [] ∧
      fR.sig.isPartial = false ∧ DR = [(fR.entry, 4 * fR.size)] ∧ X.uniOkWith fL fR = true))
    (hw : sigWeaker fL.sig fR.sig = true) (hmf : fR.sig.memFree = true) :
    Core.RegionRefines (Step cL Perm.top) (Step cR Perm.top)
      (inDom [(fL.entry, 4 * fL.size)]) (inDom DR) (typedZContractH fL fR DR X T) := by
  rintro s t ⟨heL, ⟨a, hpL⟩, heR, zt⟩
  have eq := equiv_of_typed_leftZHH hh hcL hnL hpL' hMR hck ht hpre hu hw hmf s t a heL hpL heR zt
  exact ⟨fun _ l r _ hl hr => eq.2.2 l r (run_iff_core.mpr hl) (run_iff_core.mpr hr),
    fun _ => (exec_top eq.2.1).mono (fun _ _ => trivial)⟩

end NoCompiler.Rel

namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.ReplaceCtxRV64 (stepOf regionDL regionDR)

/-- **A typed region checked with goals proved by hand gives its region equivalence**, observing
    the certificate's registers: `regionEqV_typed` with `checkVH` (`hh : HandOk hs`), a leaf left
    function, the right function's program check and the path check as hypotheses of their own. -/
theorem regionEqV_typedH {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {hs : HandRefs}
    (T : Typed.TokEnv) (hh : HandOk hs)
    (hcL : fL.check cL = true) (hnL : fL.callees = []) (hpL' : fL.sig.isPartial = false)
    (hu : X.uniOkL fL = true ∨ (fR.callees = [] ∧ X.uniOkWith fL fR = true))
    (hPR : Typed.Prog.check cR [] [fR] = true)
    (hck : checkVH cL (regionDL fL []) fL.entry cR (regionDR fR []) fR.entry X hs = true)
    (ht : TableOk X.table) (hpre : sigPreOk2 fL.sig fR.sig X.pre = true)
    (hw : sigWeaker fL.sig fR.sig = true) (hmf : fR.sig.memFree = true) (hz : X.zone = 0)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) :
    RegionEqV cL cR (regionDL fL []) fL.entry (sigPreRdV fL fR T) (outsV X) := by
  intro Z l r heL hpr ag
  have hDL : regionDL fL [] = [(fL.entry, 4 * fL.size)] := ReplaceCtxRV64.regionDR_leaf [] hnL
  have hMR : Typed.Meets cR (regionDR fR []) fR.entry T fR.sig := by
    have hm : (fR.entry, fR.sig, regionDR fR []) ∈ Typed.Prog.env [] ([] ++ [fR]) := by
      rw [ReplaceCtxRV64.env_append]; exact List.mem_cons_self ..
    exact Typed.Prog.check_sound_closed (T := T) hPR _ hm
  have hu' : X.uniOkL fL = true ∨ (fR.check cR = true ∧ fR.callees = [] ∧
      fR.sig.isPartial = false ∧ regionDR fR [] = [(fR.entry, 4 * fR.size)] ∧
      X.uniOkWith fL fR = true) := by
    rcases hu with hu | ⟨hn, hu⟩
    · exact .inl hu
    · obtain ⟨h1, h2⟩ := ReplaceCtxRV64.check_last [] hPR
      exact .inr ⟨h1, hn, h2, ReplaceCtxRV64.regionDR_leaf [] hn, hu⟩
  have hck' := hck
  rw [hDL] at hck'
  have hRR := regionRefines_of_typedZHH (T := T) hh hcL hnL hpL' hMR hck' ht hpre hu' hw hmf
  have hML : Typed.Meets cL (regionDL fL []) fL.entry T fL.sig := by
    rw [hDL]; exact Typed.Fn.check_sound_leaf fL cL T hcL hnL hpL'
  have heR : Entry (regionDR fR []) fR.entry l := hdom ▸ hent ▸ heL
  obtain ⟨a, hpa, hrda⟩ := hpr
  have totL : Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l :=
    Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩) (exec_top (hML a l heL hpa))
  refine ⟨totL, fun l' run => ?_⟩
  have zt : ZoneEntry X.entryZone fR.entry l l := ⟨heR.pc, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩
  rw [hDL] at heL run totL
  obtain ⟨r1, hr1, hob⟩ := hRR.matchRun ⟨heL, ⟨a, hpa⟩, heR, zt⟩ totL l' run
  have h1 : MAgree (outsV X) (fun _ => true) (fun x => (Spec.stackRegion l X.zone).mem x)
      (RV64.Lower.view l') (RV64.Lower.view r1) :=
    agree_of_obsV (V := fun _ => true) (F := fun _ => true) rfl (fun _ => Iff.rfl)
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      rfl (ReplaceCtxRV64.run_regs0 run) (ReplaceCtxRV64.run_regs0 hr1) hob
  have h1' : MAgree (outsV X) (fun _ => true) (fun _ => False)
      (RV64.Lower.view l') (RV64.Lower.view r1) :=
    ⟨h1.reg, h1.flag, fun x _ => h1.mem x (by simp [hz, Spec.stackRegion, Shared.Region.mem]),
      h1.pc, h1.aux⟩
  have hpR : fR.sig.Pre T a.1 a.2 l :=
    Typed.Sig.pre_of_regs hmf (sigWeaker_sound hw hpa l.pc) fun _ => rfl
  have hexR := exec_iff_core_live.mp (hMR a l heR hpR)
  obtain ⟨r', hr', ag'⟩ := ReplaceCongrRV64.run_congrZ (fun y hy => hrda y hy) hne hr1 hexR ag
  rw [hdom] at hr'
  exact ⟨r', hr', ReplaceCongrRV64.MAgree.trans_agz h1' ag'⟩

end NoCompiler.Rel.ReplaceMixed
