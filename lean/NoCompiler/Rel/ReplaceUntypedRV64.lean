import NoCompiler.Rel.ReplaceCtxRV64

/-!
Whole-program replacement on RV64 with **untyped shared code** (docs/rel/replacement.md §5): the
original's code outside the replaced regions has no typed certificate (a static binary: libc,
runtime, application code). The shared code is compared row by row by the shared context check
(`Ctx.ctxOk`), the regions by their typed and rel certificates (`regionChecks`, `regionFitsC`),
exactly as in `ReplaceCtxRV64`; what the typed `main` gave there is now a named hypothesis about
the original's reachable states:

* **H-total** (`htot`): the original's run from `s0` terminates (leaves its domain).
* **H-entry** (`hentry`): at each region entry reached, `sp` is 16-aligned and the region's
  signature precondition holds for some arguments (e.g. sign-extended arguments, a shift range).
* **H-jt** (`hjt`): each dynamic jump of the shared code at a pc with a declared target set
  (`CtxCertU.jt`) lands in it (returns, indirect calls and jumps of the shared code).

The left invariant is reachability from `s0` (`Core.Steps` of the original inside its domain),
so the hypotheses speak only of states the original reaches. There is no dead zone: the two
memories agree everywhere (`Z = ∅`), so every region runs with stack zone `0`.

`wholeRefineU`: `TotalRefine` of the two RV64 programs (any machine `Mach M`: the hardware step
or a fixed environment `stepE E`) from the Bool checks `ctxOkU`, `mainOkU` and the three
hypotheses.
-/
namespace NoCompiler.Rel.ReplaceUntypedRV64
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64

/-- The RV64 context table for untyped shared code: `CtxCert` with the declared targets of the
    shared code's dynamic jumps. -/
structure CtxCertU extends CtxCert where
  /-- The targets of a dynamic jump (`jalr`) at a covered pc. Empty: none declared. -/
  jt : Word → List Word := fun _ => []

namespace CtxCertU
variable (C : CtxCertU)

/-- The shared certificate: no declared `ret` (the program ends by a system call or by leaving
    its domain), the dynamic jumps' targets `jt`. -/
def toCtxU : Replace.Ctx.Cert L := { C.toCtxCert.toCtx [] with jt := C.jt }

theorem cov_iff (s : State) : C.toCtxU.cov (Replace.Ctx.pcOf L s) = true ↔ s.pc ∈ C.pcs := by
  simp [toCtxU, CtxCert.toCtx]

end CtxCertU

/-- RV64 facts of the covered code: an `ecall` (handed to the environment) where every register
    agrees, before a valid point with no known `ra`. -/
def codeOkU (C : CtxCert) (cL : Code) : Bool :=
  C.pcs.all fun p => match cL.instr p with
    | some .ecall => allAgr (C.agr p) && C.okPt (p + 4) && C.noRa (p + 4)
    | _ => true

/-- **The context check** of untyped shared code: the shared rows (`Ctx.ctxOk`, dynamic jumps
    to their declared targets) and `codeOkU`. -/
def ctxOkU (C : CtxCertU) (cL cR : Code) : Bool :=
  Replace.Ctx.ctxOk C.toCtxU C.pcs cL.instr cR.instr regsAll && codeOkU C.toCtxCert cL

/-- The relation at compared points: the shared `Ctx.Inv` with left invariant `G` and no zone. -/
abbrev InvU (C : CtxCertU) (G : State → Prop) : State → State → Prop :=
  Replace.Ctx.Inv C.toCtxU live G (fun _ => False)

section Facts
variable {C : CtxCertU} {cL cR : Code}

structure CtxFactsU (C : CtxCertU) (cL cR : Code) : Prop where
  rows : Replace.Ctx.RowsOk C.toCtxU cL.instr cR.instr regsAll
  sys : ∀ p ∈ C.pcs, cL.instr p = some .ecall →
    allAgr (C.agr p) = true ∧ C.toCtxCert.okPt (p + 4) = true ∧ C.toCtxCert.noRa (p + 4) = true

theorem ctxFactsU (h : ctxOkU C cL cR = true) : CtxFactsU C cL cR := by
  simp only [ctxOkU, codeOkU, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hrows, hc⟩ := h
  refine ⟨Replace.Ctx.rowsOk_of_ctxOk _ hrows fun q hq => by
    simpa [CtxCertU.toCtxU, CtxCert.toCtx] using hq, fun p hp e => ?_⟩
  have := hc p hp
  rw [e] at this
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- The covered pcs are in both domains, with the same instruction. -/
theorem CtxFactsU.row (f : CtxFactsU C cL cR) {p : Word} (hp : p ∈ C.pcs) :
    C.domL.mem p ∧ C.domR.mem p ∧ cR.instr p = cL.instr p := by
  obtain ⟨h1, h2, i, hi, hj, _⟩ :=
    Replace.Ctx.rowOk_code _ (f.rows p (by simpa [CtxCertU.toCtxU, CtxCert.toCtx] using hp))
  refine ⟨by simpa [CtxCertU.toCtxU, CtxCert.toCtx, dom] using h1,
    by simpa [CtxCertU.toCtxU, CtxCert.toCtx, dom] using h2, ?_⟩
  rw [hi, hj]

end Facts

/-- A finished run inside a smaller domain is a sequence of steps inside the larger one. -/
theorem steps_of_run {σ : Type} {step : σ → σ → Prop} {D D' : σ → Prop}
    (hsub : ∀ u, D u → D' u) {s t : σ} (h : Core.Run step D s t) : Core.Steps step D' s t := by
  induction h with
  | done _ => exact .refl _
  | step hin st _ ih => exact .step (hsub _ hin) st ih

section Untyped
variable {C : CtxCertU} {cL cR : Code} {rs : List (Typed.Fn × Typed.Fn × Cert)}
  {sh add : List Typed.Fn}

/-- **The Bool check of the regions in untyped shared code**: no covered pc a region entry; each
    region's checks and fit with stack zone `0` (`regionChecks`, `regionFitsC`), no `ecall` in
    its right domain; the start pc `e0` a valid point with no known `ra`. -/
def mainOkU (C : CtxCertU) (cL cR : Code) (rs : List (Typed.Fn × Typed.Fn × Cert))
    (sh add : List Typed.Fn) (e0 : Word) : Bool :=
  C.pcs.all (fun p => !C.entry p) &&
  rs.all (fun x => regionChecks cL cR x.1 x.2.1 x.2.2 add sh &&
    regionFitsC C.toCtxCert 0 x.1 x.2.1 x.2.2 add sh && noEcallDomB cR (regionDR x.2.1 add)) &&
  C.toCtxCert.okPt e0 && C.toCtxCert.noRa e0

structure MainFactsU (C : CtxCertU) (cL cR : Code) (rs : List (Typed.Fn × Typed.Fn × Cert))
    (sh add : List Typed.Fn) (e0 : Word) : Prop where
  noEnt : ∀ p ∈ C.pcs, C.entry p = false
  regs : ∀ x ∈ rs, (regionChecks cL cR x.1 x.2.1 x.2.2 add sh = true ∧
    regionFitsC C.toCtxCert 0 x.1 x.2.1 x.2.2 add sh = true) ∧
    noEcallDomB cR (regionDR x.2.1 add) = true
  okE : C.toCtxCert.okPt e0 = true
  raE : C.toCtxCert.noRa e0 = true

theorem mainFactsU {e0 : Word} (h : mainOkU C cL cR rs sh add e0 = true) :
    MainFactsU C cL cR rs sh add e0 := by
  simp only [mainOkU, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨hne, hregs⟩, hok⟩, hra⟩ := h
  exact ⟨hne, hregs, hok, hra⟩

variable {M : Code → State → State → Prop}

theorem stepsLU (hM : Mach M) (cf : CtxFactsU C cL cR) :
    ∀ s t, C.toCtxU.cov (Replace.Ctx.pcOf L s) = true →
      Replace.Ctx.inX C.toCtxU.domL live s → handPc cL (Replace.Ctx.pcOf L s) = false →
      (M cL s t ↔ Replace.Ctx.step L cL.instr Perm.top s t) := by
  intro s t _ hin hh
  have hne : cL.instr s.pc ≠ some .ecall := fun h => by simp [handPc] at hh; exact hh h
  rw [show C.toCtxU.domL = dom C.domL from rfl, inX_eq] at hin
  exact ⟨fun h => (step_iff hin.2 hne).mp (hM.sub h),
    fun h => hM.exact hne ((step_iff hin.2 hne).mpr h)⟩

theorem stepsRU (hM : Mach M) (cf : CtxFactsU C cL cR) :
    ∀ s t, C.toCtxU.cov (Replace.Ctx.pcOf L s) = true →
      Replace.Ctx.inX C.toCtxU.domR live s → handPc cL (Replace.Ctx.pcOf L s) = false →
      (M cR s t ↔ Replace.Ctx.step L cR.instr Perm.top s t) := by
  intro s t hc hin hh
  have hp : s.pc ∈ C.pcs := (C.cov_iff s).mp hc
  have hne : cR.instr s.pc ≠ some .ecall := by
    rw [(cf.row hp).2.2]; exact fun h => by simp [handPc] at hh; exact hh h
  rw [show C.toCtxU.domR = dom C.domR from rfl, inX_eq] at hin
  exact ⟨fun h => (step_iff hin.2 hne).mp (hM.sub h),
    fun h => hM.exact hne ((step_iff hin.2 hne).mpr h)⟩

/-- The left invariant: reached by the original from `s0` inside its domain. -/
abbrev Reached (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code) (s0 : State) :
    State → Prop :=
  Core.Steps (M cL) (inDom C.domL) s0

/-- **H-entry**: at each region entry the original reaches, `sp` is 16-aligned and the region's
    signature precondition holds. -/
def EntryHyp (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code)
    (rs : List (Typed.Fn × Typed.Fn × Cert)) (T : Typed.TokEnv) (s0 : State) : Prop :=
  ∀ l, Reached M C cL s0 l → l.exit = none → ∀ x ∈ rs, l.pc = x.1.entry →
    aligned (l.reg 2) 16 ∧ ∃ a : Typed.Val × Typed.TokFp, x.1.sig.Pre T a.1 a.2 l

/-- **H-jt**: each step the original takes from a reached covered pc with declared targets lands
    on one of them. -/
def JtHyp (M : Code → State → State → Prop) (C : CtxCertU) (cL : Code) (s0 : State) : Prop :=
  ∀ l l', Reached M C cL s0 l → l.pc ∈ C.pcs → inDom C.domL l → C.jt l.pc ≠ [] →
    M cL l l' → l'.pc ∈ C.jt l.pc

/-- **Untyped shared code and replaced regions, as a `Core.RelSim`**: memories agree everywhere. -/
theorem wholeSimU (hM : Mach M) (hok : ctxOkU C cL cR = true) {e0 : Word}
    (hm : mainOkU C cL cR rs sh add e0 = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hent : ∀ q, C.entry q = true → ∃ x ∈ rs, x.1.entry = q)
    (T : Typed.TokEnv) {s0 : State} (hentry : EntryHyp M C cL rs T s0) (hjt : JtHyp M C cL s0) :
    Core.RelSim (M cL) (M cR) (inDom C.domL) (inDom C.domR)
      (InvU C (Reached M C cL s0)) (InvU C (Reached M C cL s0)) := by
  have cf := ctxFactsU hok
  have mf := mainFactsU hm
  have sim := Replace.Ctx.relSimOn C.toCtxU (live := live) (G := Reached M C cL s0)
    (Z := fun _ => False) (stepL := M cL) (stepR := M cR) (hand := handPc cL) cf.rows regsAll_mem
    (stepsLU hM cf) (stepsRU hM cf) ?miss ?hG ?hret ?hjt ?hreg ?hsys
  · rw [show C.toCtxU.domL = dom C.domL from rfl,
      show C.toCtxU.domR = dom C.domR from rfl, inX_eq, inX_eq] at sim
    exact sim
  case miss =>
    intro _ _ _ _ _ _ _ _ e _
    cases e <;> simp [Replace.MissesRd]
  case hG =>
    intro (l : State) (l' : State) j _ hin st
    exact j.trans (.step ((inX_iff C.domL l).mp hin) st (.refl _))
  case hret =>
    intro _ _ _ _ _ h _
    simp [CtxCertU.toCtxU, CtxCert.toCtx] at h
  case hjt =>
    intro (l : State) (l' : State) j hc hin hne st
    have hp : l.pc ∈ C.pcs := (C.cov_iff l).mp hc
    replace hin : inDom C.domL l := (inX_iff C.domL l).mp hin
    have hne' : C.jt l.pc ≠ [] := by
      simpa [CtxCertU.toCtxU, List.isEmpty_iff] using hne
    simpa [CtxCertU.toCtxU] using hjt l l' j hp hin hne' st
  case hreg =>
    -- a region entry: `regionSegC`, its precondition from H-entry; the left run is reached
    rintro (l : State) (r : State) ⟨j, ag, ptl⟩ hc hen hin
    replace hin : inDom C.domL l := (inX_iff C.domL l).mp hin
    have kv := (ptl ((live_iff l).mpr hin.2)).2
      (by simpa [CtxCertU.toCtxU, CtxCert.toCtx, dom, pcOf_eq] using hin.1)
    obtain ⟨x, hx, hxe⟩ := hent l.pc (by simpa [CtxCertU.toCtxU, CtxCert.toCtx] using hen)
    have hpc : l.pc = x.1.entry := hxe.symm
    obtain ⟨⟨hc', hf⟩, hne⟩ := mf.regs x hx
    obtain ⟨hsp, hpa⟩ := hentry l j hin.2 x hx hpc
    have hW : ∀ y, (fun _ : Word => False) y ↔ (Spec.stackRegion l 0).mem y := by
      intro y
      simp [Spec.stackRegion, Shared.Region.mem]
    obtain ⟨hl, hsubL, hsubR, hrun⟩ :=
      regionSegC (C := C.toCtxCert) (rets := []) T hc' (ht x hx) hf hW hpa hsp ag kv hpc hin
    refine ⟨_, _, hl, fun u hu => (inX_iff C.domL u).mpr (hsubL u hu),
      fun u hu => (inX_iff C.domR u).mpr (hsubR u hu), fun l' run => ?_⟩
    obtain ⟨r', hr', ag', ok'⟩ := hrun l' (hM.run_sub run)
    exact ⟨r', hM.run_of (noEcallDom_sound hne) hr', j.trans (steps_of_run hsubL run), ag',
      C.toCtxCert.pt_of_ra (rets := []) ok'⟩
  case hsys =>
    -- a shared `ecall`: every register agrees and there is no zone, so the states are equal
    rintro (l : State) (r : State) (l' : State) ⟨_, ag, _⟩ hc hh _ st
    have hp : l.pc ∈ C.pcs := (C.cov_iff l).mp hc
    have hi : cL.instr l.pc = some .ecall := by simpa [handPc, pcOf_eq] using hh
    obtain ⟨hall, hok4, hra4⟩ := cf.sys _ hp hi
    have hlr : l = r := eq_of_agree (V := (C.toCtxU.agr l.pc).1)
      (fun x => by
        simp only [CtxCertU.toCtxU, CtxCert.toCtx, Option.elim]; exact allAgr_sound hall x) ag
    subst hlr
    have hiR : cR.instr l.pc = some .ecall := by rw [(cf.row hp).2.2]; exact hi
    refine ⟨l', hM.sysc hi hiR st, fun h => sys_ne (step_sys hiR (hM.sub h)).2 rfl, MAgree.rfl',
      C.toCtxCert.pt_of_ra (rets := []) fun hx => ?_⟩
    have e : (l'.pc : Word) = l.pc + 4 := sys_pc (step_sys hi (hM.sub st)).2 hx
    show C.toCtxCert.okPt l'.pc = true ∧ C.toCtxCert.noRa l'.pc = true
    rw [e]
    exact ⟨hok4, hra4⟩

/-- **Whole-program total refinement with untyped shared code**: from the Bool checks
    (`ctxOkU`, `mainOkU`) and the hypotheses H-total, H-entry, H-jt about the original's
    reachable states, every run of the original from `s0` is matched by the candidate's run from
    `s0`, the results agreeing everywhere (registers, memory, pc). -/
theorem wholeRefineUM (hM : Mach M) (hok : ctxOkU C cL cR = true) {e0 : Word}
    (hm : mainOkU C cL cR rs sh add e0 = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hent : ∀ q, C.entry q = true → ∃ x ∈ rs, x.1.entry = q)
    (hdet : Core.Det (M cR) (inDom C.domR))
    (T : Typed.TokEnv) {s0 : State} (hs0 : s0.pc = e0)
    (htot : Core.Exec (M cL) (inDom C.domL) (fun _ => True) s0)
    (hentry : EntryHyp M C cL rs T s0) (hjt : JtHyp M C cL s0) :
    Core.TotalRefine (M cL) (M cR) (inDom C.domL) (inDom C.domR)
      (InvU C (Reached M C cL s0)) s0 s0 := by
  have mf := mainFactsU hm
  exact (wholeSimU hM hok hm ht hent T hentry hjt).totalRefine hdet
    ⟨.refl _, MAgree.rfl', C.toCtxCert.pt_of_ra (rets := []) fun _ => hs0 ▸ ⟨mf.okE, mf.raE⟩⟩
    htot

/-- **Whole-program total refinement with untyped shared code in every fixed environment**:
    both programs answered by the same kernel `E`; the hypotheses are about the original's runs
    in `E`. -/
theorem wholeRefineUE (E : SysEnv) (hok : ctxOkU C cL cR = true) {e0 : Word}
    (hm : mainOkU C cL cR rs sh add e0 = true) (ht : ∀ x ∈ rs, TableOk x.2.2.table)
    (hent : ∀ q, C.entry q = true → ∃ x ∈ rs, x.1.entry = q)
    (T : Typed.TokEnv) {s0 : State} (hs0 : s0.pc = e0)
    (htot : Core.Exec (stepE E cL) (inDom C.domL) (fun _ => True) s0)
    (hentry : EntryHyp (stepE E) C cL rs T s0) (hjt : JtHyp (stepE E) C cL s0) :
    Core.TotalRefine (stepE E cL) (stepE E cR) (inDom C.domL) (inDom C.domR)
      (InvU C (Reached (stepE E) C cL s0)) s0 s0 :=
  wholeRefineUM (machE E) hok hm ht hent (stepE_det E cR _) T hs0 htot hentry hjt

end Untyped

end NoCompiler.Rel.ReplaceUntypedRV64
