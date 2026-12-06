import NoCompiler.Rel.Replacement.Mixed

/-!
Whole-program replacement in place on the mixed-width RV64 machine with **several replaced
regions** (docs/implementation/multi-region.md). This generalizes `Rel/ReplaceMixed` (one region, `refineM`)
to regions `g₁ … gₙ` with domains `D₁ … Dₙ`, the zone `Z` covering all replaced code bytes
(`Z = Z₁ ∪ … ∪ Zₙ` in the ELF instance).

Each region is given as a **segment certificate** (`Seg`): its domain, its entry, an entry
condition, and the segment property:
- from an entry state satisfying the condition, the original's run in the region exists;
- each finished run of the original is matched by the candidate's run from a state equal but for
  memory in `Z`, the two ends again equal but for memory in `Z`.

`typedSeg` makes the segment certificate of a typed region from its checks (`regionChecks`, through
A's `regionSeg`/`regionSegM`). The simulation does not look inside a certificate, so another kind of
region (for example one whose candidate reads memory outside `Z`) needs only its own `Seg`.

The simulation: outside every region one step at a time (`step_congrM`, or the environment at an
`ecall`), in region `gᵢ` the region as one segment (`Seg.matchR`). The relation at segment
boundaries carries `AtEntry` for **every** region. A region's run may end directly in another
region; the end state is then at that region's entry by H-cfi of the other region, which constrains
every step from outside it, including steps from inside the region just run (`atEntry_end`).
The domains must be disjoint (or equal: a region listed twice is harmless).
-/
namespace NoCompiler.Rel.ReplaceMixedMulti
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace NoCompiler.Rel.ReplaceMixed
open NoCompiler.Rel.RV64Mixed (Image)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv stepOf regionChecks regionDL regionDR outsAll)
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS exec_iff_safe_term)

/-! ## Segment certificates -/

section
variable (E : SysEnv) (imgL imgR : Image) (Z : Word → Prop)

/-- **A segment certificate** for one replaced region: domain `D` (the same on both sides), entry
    `e`, entry condition `Pre`, and the segment property from an entry state satisfying `Pre`.
    The original's run in the region need not exist: the total refinement gets it from H-safe and
    H-term. Only the prefix refinement, which has no H-term, needs it (`Seg.Total`). A hand-proved
    region therefore only has to show the candidate's match. -/
structure Seg where
  D : Dom
  e : Word
  Pre : RV64Mixed.State → Prop
  /-- Each finished run of the original is matched by the candidate's, modulo `Z`. -/
  matchR : ∀ l r, live l → l.integer.pc = e → Pre l → AgM Z l r →
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom D u.integer) r r' ∧ AgM Z l' r'

/-- The original's run in the region exists from every entry state satisfying `Pre` (what the
    prefix refinement needs in place of H-term). -/
def Seg.Total (g : Seg E imgL imgR Z) : Prop :=
  ∀ l, live l → l.integer.pc = g.e → g.Pre l →
    ∃ l', Core.Run (stepM E imgL) (fun u => inDom g.D u.integer) l l'

/-- The entry condition of a typed region: `sp` 16-aligned, `ra` 4-aligned and outside the region,
    and the original's precondition (the conclusion of `EntryHypM`). -/
def typedPre (fL : Typed.Fn) (T : Typed.TokEnv) (l : RV64Mixed.State) : Prop :=
  aligned (l.integer.reg Reg.sp) 16 ∧ aligned (l.integer.reg Reg.ra) 4 ∧
    ¬ (regionDL fL []).mem (l.integer.reg Reg.ra) ∧
    ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l.integer

variable {E imgL imgR Z}

/-- **The segment certificate of a typed region**, from the region's checks (both sides typed,
    the rel certificate observing every register with no stack zone, the candidate reading no
    memory) and the region words bound in both images: `regionSeg` and `regionSegM`. -/
def typedSeg {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) : Seg E imgL imgR Z where
  D := regionDL fL []
  e := fL.entry
  Pre := typedPre fL T
  matchR l r hl hpc hpre ag l' run := by
    obtain ⟨hsp, hral, hrout, hpa⟩ := hpre
    have heL : Entry (regionDL fL []) fL.entry l.integer := ⟨hpc, hl, hrout, hral, hsp⟩
    have heR : Entry (regionDR fR []) fR.entry l.integer :=
      ⟨hent ▸ hpc, hl, hdom ▸ hrout, hral, hsp⟩
    have := regionSegM T hc ht ho hz hfp hbL hbR heL heR hpa ag l' run
    rw [hdom] at this
    exact this

/-- A typed region's original run exists (the left function's totality from its typed check). -/
theorem typedSeg_total {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) :
    (typedSeg (E := E) (Z := Z) T hc ht ho hz hfp hbL hbR hdom hent).Total := by
  unfold Seg.Total
  intro l hl hpc hpre
  obtain ⟨hsp, hral, hrout, hpa⟩ := hpre
  have heL : Entry (regionDL fL []) fL.entry l.integer := ⟨hpc, hl, hrout, hral, hsp⟩
  have heR : Entry (regionDR fR []) fR.entry l.integer :=
    ⟨hent ▸ hpc, hl, hdom ▸ hrout, hral, hsp⟩
  have hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall := by
    intro u _ hi
    obtain ⟨_, _, _, h⟩ := bind_sound hbR hi
    exact h rfl
  obtain ⟨totL, _⟩ := regionSeg (Z := Z) T hc ht ho hz hfp hne heL heR hpa
    (agm_iff.mp (agm_refl Z l)).1
  obtain ⟨a', runF, _⟩ := totL.run
  exact ⟨_, run_lift (E := E) hbL l runF⟩

@[simp] theorem typedSeg_D {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) :
    (typedSeg (E := E) (Z := Z) T hc ht ho hz hfp hbL hbR hdom hent).D = regionDL fL [] := rfl

@[simp] theorem typedSeg_e {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) :
    (typedSeg (E := E) (Z := Z) T hc ht ho hz hfp hbL hbR hdom hent).e = fL.entry := rfl

end

/-! ## Typed regions whose candidate reads memory

`regionSeg` needs the candidate to read no memory (`noFpR`) only to move the candidate's run from
the left entry state `l` to the related state `r` (`run_congrZ`), whose memories differ in `Z`. It
is enough that every byte the candidate's typed permission lets it read lies outside `Z`. That
condition depends on the entry state (the capabilities are register-relative), so it becomes part
of the region's entry condition (`typedPreRd`) and hence of its H-entry: at a reached entry, the
candidate's readable bytes miss the replaced code. A candidate with byte capabilities on its
tensors, as ConvPerChannel's would have, fits. -/

/-- **The region segment, fixed width, the candidate reading memory outside `Z`**: `regionSeg`
    with `noFpR` replaced by `hrd`, the candidate's permission at the entry reading no byte of
    `Z`. -/
theorem regionSegRd {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop}
    (T : Typed.TokEnv) (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall)
    {l r : NoCompiler.State} (heL : Entry (regionDL fL []) fL.entry l)
    (heR : Entry (regionDR fR []) fR.entry l) {a : Typed.Val × Typed.TokFp}
    (hpa : fL.sig.Pre T a.1 a.2 l)
    (hrd : ∀ y, ((fR.sig.spec T).perm a l).readable y → ¬ Z y)
    (ag : ReplaceCongrRV64.AgZ Z l r) :
    Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l ∧
      ∀ l', Core.Run (stepOf cL) (inDom (regionDL fL [])) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom (regionDR fR [])) r r' ∧ ReplaceCongrRV64.AgZ Z l' r' := by
  obtain ⟨hML, hRR⟩ := ReplaceCtxRV64.regionChecks_sound hc ht T
  have totL : Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l :=
    Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩) (exec_top (hML a l heL hpa))
  refine ⟨totL, fun l' run => ?_⟩
  have zt : ZoneEntry X.entryZone fR.entry l l := ⟨heR.pc, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨r1, hr1, hob⟩ := hRR.matchRun ⟨heL, ⟨a, hpa⟩, heR, zt⟩ totL l' run
  have h1 : MAgree (fun _ => true) (fun _ => true) (fun x => (Spec.stackRegion l X.zone).mem x)
      (RV64.Lower.view l') (RV64.Lower.view r1) :=
    ReplaceCtxRV64.agree_of_obs (V := fun _ => true) (F := fun _ => true) ho rfl (fun _ => Iff.rfl)
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      rfl (ReplaceCtxRV64.run_regs0 run) (ReplaceCtxRV64.run_regs0 hr1) hob
  have h1' : MAgree (fun _ => true) (fun _ => true) (fun _ => False)
      (RV64.Lower.view l') (RV64.Lower.view r1) :=
    ⟨h1.reg, h1.flag, fun x _ => h1.mem x (by simp [hz, Spec.stackRegion, Shared.Region.mem]),
      h1.pc, h1.aux⟩
  have hpR := ReplaceCongrRV64.regionChecks_preR hc hpa
  have hexR := exec_iff_core_live.mp (ReplaceCongrRV64.regionChecks_meetsR hc T a l heR hpR)
  obtain ⟨r', hr', ag'⟩ := ReplaceCongrRV64.run_congrZ hrd hne hr1 hexR ag
  exact ⟨r', hr', ReplaceCongrRV64.MAgree.trans_agz h1' ag'⟩

section
variable {E : SysEnv} {imgL imgR : Image} {Z : Word → Prop}

/-- The entry condition of a typed region whose candidate reads memory: `typedPre`, with the
    candidate's readable bytes for the same signature argument missing `Z`. -/
def typedPreRd (fL fR : Typed.Fn) (T : Typed.TokEnv) (Z : Word → Prop) (l : RV64Mixed.State) :
    Prop :=
  aligned (l.integer.reg Reg.sp) 16 ∧ aligned (l.integer.reg Reg.ra) 4 ∧
    ¬ (regionDL fL []).mem (l.integer.reg Reg.ra) ∧
    ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 l.integer ∧
      ∀ y, ((fR.sig.spec T).perm a l.integer).readable y → ¬ Z y

/-- **The segment certificate of a typed region whose candidate reads memory outside `Z`**: as
    `typedSeg` without `noFpR`; the entry condition `typedPreRd` carries the read condition. -/
def typedSegRd {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) : Seg E imgL imgR Z where
  D := regionDL fL []
  e := fL.entry
  Pre := typedPreRd fL fR T Z
  matchR l r hl hpc hpre ag l' run := by
    obtain ⟨hsp, hral, hrout, a, hpa, hrd⟩ := hpre
    have heL : Entry (regionDL fL []) fL.entry l.integer := ⟨hpc, hl, hrout, hral, hsp⟩
    have heR : Entry (regionDR fR []) fR.entry l.integer :=
      ⟨hent ▸ hpc, hl, hdom ▸ hrout, hral, hsp⟩
    have hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall := by
      intro u _ hi
      obtain ⟨_, _, _, h⟩ := bind_sound hbR hi
      exact h rfl
    obtain ⟨agz, hfr⟩ := agm_iff.mp ag
    obtain ⟨totL, seg⟩ := regionSegRd T hc ht ho hz hne heL heR hpa hrd agz
    obtain ⟨frun, hfl⟩ := run_lower hbL run totL
    obtain ⟨r2, hr2, ag2⟩ := seg _ frun
    rw [hdom] at hr2
    exact ⟨{ r with integer := r2 }, run_lift hbR r hr2, agm_iff.mpr ⟨ag2, hfl.trans hfr⟩⟩

/-- A typed region's original run exists (reading candidate). -/
theorem typedSegRd_total {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) :
    (typedSegRd (E := E) (Z := Z) T hc ht ho hz hbL hbR hdom hent).Total := by
  unfold Seg.Total
  intro l hl hpc hpre
  obtain ⟨hsp, hral, hrout, a, hpa, hrd⟩ := hpre
  have heL : Entry (regionDL fL []) fL.entry l.integer := ⟨hpc, hl, hrout, hral, hsp⟩
  have heR : Entry (regionDR fR []) fR.entry l.integer :=
    ⟨hent ▸ hpc, hl, hdom ▸ hrout, hral, hsp⟩
  have hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall := by
    intro u _ hi
    obtain ⟨_, _, _, h⟩ := bind_sound hbR hi
    exact h rfl
  obtain ⟨totL, _⟩ := regionSegRd (Z := Z) T hc ht ho hz hne heL heR hpa hrd
    (agm_iff.mp (agm_refl Z l)).1
  obtain ⟨a', runF, _⟩ := totL.run
  exact ⟨_, run_lift (E := E) hbL l runF⟩

/-- A memory-free candidate (`noFpR`) satisfies the read condition for every `Z`: `typedPre`
    gives `typedPreRd`, so `typedSegRd` covers every region `typedSeg` covers. -/
theorem typedPreRd_of_noFp {fL fR : Typed.Fn} {T : Typed.TokEnv} (hfp : noFpR fR = true)
    {l : RV64Mixed.State} (h : typedPre fL T l) : typedPreRd fL fR T Z l := by
  obtain ⟨h1, h2, h3, a, ha⟩ := h
  exact ⟨h1, h2, h3, a, ha, fun y hy => absurd hy (readable_noFp hfp T a l.integer y)⟩

end

/-! ## Region certificates from a region equivalence (checker or hand proof)

`RegionEq cL cR D e P` is the region's equivalence on the fixed-width machine, the statement
`regionSeg` proves from the checks: from an entry state satisfying `P Z`, the original's run in
`D` exists, and each of its finished runs is matched by the candidate's from a state equal but for
memory in `Z`. It mentions only the two codes, not the images, so a region can supply it from the
checker (`regionEq_typed`, `regionEq_typedRd`) or from a hand-written Lean proof; `Seg.ofEq` makes
the segment certificate in any pair of images that bind the two codes. `P` may depend on `Z` (a
candidate that reads memory needs its readable bytes outside `Z`). -/

/-- **The region equivalence** of codes `cL`, `cR` on domain `D` with entry `e` and entry
    condition `P`, for every zone `Z`. -/
def RegionEq (cL cR : Code) (D : Dom) (e : Word)
    (P : (Word → Prop) → NoCompiler.State → Prop) : Prop :=
  ∀ (Z : Word → Prop) (l r : NoCompiler.State), Entry D e l → P Z l → ReplaceCongrRV64.AgZ Z l r →
    Core.Exec (stepOf cL) (inDom D) (fun _ => True) l ∧
      ∀ l', Core.Run (stepOf cL) (inDom D) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom D) r r' ∧ ReplaceCongrRV64.AgZ Z l' r'

/-- The typed signature precondition as an entry condition (independent of `Z`). -/
def sigPre (fL : Typed.Fn) (T : Typed.TokEnv) (_ : Word → Prop) (s : NoCompiler.State) : Prop :=
  ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 s

/-- The typed precondition with the candidate's readable bytes outside `Z`. -/
def sigPreRd (fL fR : Typed.Fn) (T : Typed.TokEnv) (Z : Word → Prop) (s : NoCompiler.State) :
    Prop :=
  ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 s ∧
    ∀ y, ((fR.sig.spec T).perm a s).readable y → ¬ Z y

/-- A typed region's checks give its region equivalence (memory-free candidate). -/
theorem regionEq_typed {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) :
    RegionEq cL cR (regionDL fL []) fL.entry (sigPre fL T) := by
  intro Z l r heL hpa ag
  have heR : Entry (regionDR fR []) fR.entry l := hdom ▸ hent ▸ heL
  have := regionSeg T hc ht ho hz hfp hne heL heR hpa ag
  rw [hdom] at this
  exact this

/-- A typed region's checks give its region equivalence (candidate reading outside `Z`). -/
theorem regionEq_typedRd {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) :
    RegionEq cL cR (regionDL fL []) fL.entry (sigPreRd fL fR T) := by
  intro Z l r heL ⟨a, hpa, hrd⟩ ag
  have heR : Entry (regionDR fR []) fR.entry l := hdom ▸ hent ▸ heL
  have := regionSegRd T hc ht ho hz hne heL heR hpa hrd ag
  rw [hdom] at this
  exact this

/-- No `ecall` in a bound candidate's region (from the binding). -/
theorem noEcall_of_bind {img : Image} {cR : Code} (hb : bindB img cR = true) (D : Dom) :
    ∀ u, inDom D u → cR.instr u.pc ≠ some .ecall := by
  intro u _ hi
  obtain ⟨_, _, _, h⟩ := bind_sound hb hi
  exact h rfl

section
variable {E : SysEnv} {imgL imgR : Image} {Z : Word → Prop}

/-- The entry condition of a region certificate on the mixed machine: `sp` 16-aligned, `ra`
    4-aligned and outside the region, and `P Z` of the integer state. -/
def eqPre (D : Dom) (P : (Word → Prop) → NoCompiler.State → Prop) (Z : Word → Prop)
    (l : RV64Mixed.State) : Prop :=
  aligned (l.integer.reg Reg.sp) 16 ∧ aligned (l.integer.reg Reg.ra) 4 ∧
    ¬ D.mem (l.integer.reg Reg.ra) ∧ P Z l.integer

/-- **The segment certificate of a region equivalence** in images binding the two codes. -/
def Seg.ofEq {cL cR : Code} {D : Dom} {e : Word} {P : (Word → Prop) → NoCompiler.State → Prop}
    (h : RegionEq cL cR D e P) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true) :
    Seg E imgL imgR Z where
  D := D
  e := e
  Pre := eqPre D P Z
  matchR l r hl hpc hpre ag l' run := by
    obtain ⟨hsp, hral, hrout, hp⟩ := hpre
    obtain ⟨agz, hfr⟩ := agm_iff.mp ag
    obtain ⟨totL, seg⟩ := h Z l.integer r.integer ⟨hpc, hl, hrout, hral, hsp⟩ hp agz
    obtain ⟨frun, hfl⟩ := run_lower hbL run totL
    obtain ⟨r2, hr2, ag2⟩ := seg _ frun
    exact ⟨{ r with integer := r2 }, run_lift hbR r hr2, agm_iff.mpr ⟨ag2, hfl.trans hfr⟩⟩

/-- A region certificate's original run exists. -/
theorem Seg.ofEq_total {cL cR : Code} {D : Dom} {e : Word}
    {P : (Word → Prop) → NoCompiler.State → Prop}
    (h : RegionEq cL cR D e P) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true) :
    (Seg.ofEq (E := E) (Z := Z) h hbL hbR).Total := by
  unfold Seg.Total
  intro l hl hpc hpre
  obtain ⟨hsp, hral, hrout, hp⟩ := hpre
  obtain ⟨totL, _⟩ := h Z l.integer l.integer ⟨hpc, hl, hrout, hral, hsp⟩ hp
    (agm_iff.mp (agm_refl Z l)).1
  obtain ⟨a', runF, _⟩ := totL.run
  exact ⟨_, run_lift (E := E) hbL l runF⟩

@[simp] theorem Seg.ofEq_D {cL cR : Code} {D : Dom} {e : Word}
    {P : (Word → Prop) → NoCompiler.State → Prop}
    (h : RegionEq cL cR D e P) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true) :
    (Seg.ofEq (E := E) (Z := Z) h hbL hbR).D = D := rfl

@[simp] theorem Seg.ofEq_e {cL cR : Code} {D : Dom} {e : Word}
    {P : (Word → Prop) → NoCompiler.State → Prop}
    (h : RegionEq cL cR D e P) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true) :
    (Seg.ofEq (E := E) (Z := Z) h hbL hbR).e = e := rfl

/-- `typedPre` is `eqPre` of the signature precondition. -/
theorem eqPre_sigPre {fL : Typed.Fn} {T : Typed.TokEnv} {l : RV64Mixed.State} :
    eqPre (regionDL fL []) (sigPre fL T) Z l ↔ typedPre fL T l := Iff.rfl

end

/-! ## The union of the regions -/

/-- The union of the regions' domains. -/
def unionD {E : SysEnv} {imgL imgR : Image} {Z : Word → Prop} (gs : List (Seg E imgL imgR Z)) :
    Dom :=
  gs.flatMap (·.D)

theorem mem_unionD {E : SysEnv} {imgL imgR : Image} {Z : Word → Prop}
    {gs : List (Seg E imgL imgR Z)} {pc : Word} :
    (unionD gs).mem pc ↔ ∃ g ∈ gs, g.D.mem pc := by
  simp [unionD, Shared.Dom.mem, List.any_flatMap]

/-! ## Hypotheses and the relation -/

section
variable (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : RV64Mixed.State) (Z : Word → Prop)
  (gs : List (Seg E imgL imgR Z))

/-- Pairwise the regions' domains are disjoint (or the same region listed twice). -/
def Disjoint : Prop :=
  ∀ g ∈ gs, ∀ h ∈ gs, h.D = g.D ∨ ∀ pc, g.D.mem pc → ¬ h.D.mem pc

/-- **H-entry** for every region: at a reached entry, the region's entry condition holds. -/
def EntryHyps : Prop :=
  ∀ g ∈ gs, ∀ l, ReachedM E imgL P s0 l → inP P l → l.integer.pc = g.e → g.Pre l

/-- **H-cfi** for every region (A's `CfiHyp`, per region): from a reached running state outside a
    region, including one inside another region, a step enters that region only at its entry. -/
def CfiHyps : Prop := ∀ g ∈ gs, CfiHyp E imgL P s0 g.D g.e

/-- The relation at segment boundaries: the left state reached, every region entered only at its
    entry, the two states equal but for memory in `Z`. -/
abbrev InvMM (l r : RV64Mixed.State) : Prop :=
  ReachedM E imgL P s0 l ∧ AgM Z l r ∧ ∀ g ∈ gs, AtEntry g.D g.e l

end

variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : RV64Mixed.State} {Z : Word → Prop}
  {gs : List (Seg E imgL imgR Z)}

/-- **The end of a region's run is at every other region's entry**: along the run of region `g`
    every step starts inside `g`; for a region `h` with a disjoint domain such a step starts
    outside `h`, so H-cfi of `h` puts the next state at `h`'s entry if it is in `h`. For `h` with
    the same domain, the end state is outside it. -/
theorem atEntry_end (g h : Seg E imgL imgR Z) (hgh : h.D = g.D ∨ ∀ pc, g.D.mem pc → ¬ h.D.mem pc)
    (hcfi : CfiHyp E imgL P s0 h.D h.e) (hsub : ∀ pc, g.D.mem pc → P.mem pc) {u v : RV64Mixed.State}
    (run : Core.Run (stepM E imgL) (fun w => inDom g.D w.integer) u v) :
    ReachedM E imgL P s0 u → (inDom g.D u.integer ∨ AtEntry h.D h.e u) → AtEntry h.D h.e v := by
  induction run with
  | done hn =>
    intro _ h0
    rcases h0 with h0 | h0
    · exact absurd h0 hn
    · exact h0
  | @step u u1 _ hin st _ ih =>
    intro reach _
    have hu : inP P u := ⟨hsub _ hin.1, hin.2⟩
    refine ih (reach.trans (.step hu st (.refl _))) ?_
    by_cases h1 : inDom g.D u1.integer
    · exact .inl h1
    · refine .inr ?_
      rcases hgh with he | hd
      · intro hl hD
        exact absurd ⟨he ▸ hD, hl⟩ h1
      · exact hcfi.2 u u1 reach hu (hd _ hin.1) st

/-- **The relational simulation with several regions**: outside every region one step at a time
    (step congruence modulo `Z`, or the environment at an `ecall`), each region as one segment
    (`Seg.matchR`). -/
theorem simMM (hdisj : Disjoint E imgL imgR Z gs)
    (hfetch : ∀ pc, ¬ (unionD gs).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    (hcfi : CfiHyps E imgL imgR P s0 Z gs) (hentry : EntryHyps E imgL imgR P s0 Z gs)
    (hmiss : MissHypM E imgL P s0 (unionD gs) Z) (hsys : SysHypM E imgL imgR P s0 Z) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvMM E imgL imgR P s0 Z gs) (InvMM E imgL imgR P s0 Z gs) where
  dom l r h := by unfold inP inDom; rw [agm_exit h.2.1, agm_pc h.2.1]
  final _ _ h _ := h
  seg l r h hl := by
    obtain ⟨reach, ag, hat⟩ := h
    by_cases hU : (unionD gs).mem l.integer.pc
    · obtain ⟨g, hg, hD⟩ := mem_unionD.mp hU
      have hpc := hat g hg hl.2 hD
      have hpre := hentry g hg l reach hl hpc
      have hsubL : ∀ u, inDom g.D u.integer → inP P u := fun _ h => ⟨hsub g hg _ h.1, h.2⟩
      refine ⟨fun u => inDom g.D u.integer, fun u => inDom g.D u.integer, ⟨hD, hl.2⟩, hsubL,
        hsubL, fun l' run => ?_⟩
      obtain ⟨r', hr', ag'⟩ := g.matchR l r hl.2 hpc hpre ag l' run
      exact ⟨r', hr', reach.trans (run_steps hsubL run), ag',
        fun h hh => atEntry_end g h (hdisj g hg h hh) (hcfi h hh) (hsub g hg) run reach
          (.inl ⟨hD, hl.2⟩)⟩
    · have hD : ∀ h ∈ gs, ¬ h.D.mem l.integer.pc := fun h hh hm =>
        hU (mem_unionD.mpr ⟨h, hh, hm⟩)
      refine ⟨(· = l), fun u => u = r ∧ ¬ stepM E imgR r r, rfl, fun _ h => h ▸ hl,
        fun _ h => ?_, fun l' run => ?_⟩
      · rw [h.1]; unfold inP inDom; rw [← agm_exit ag, ← agm_pc ag]; exact hl
      obtain ⟨st, _⟩ := ReplaceUntypedRV64.run_eq_single run rfl
      have reach' : ReachedM E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', stepM E imgR r r' ∧ AgM Z l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · obtain ⟨r', sr, ag'⟩ := step_congrM sm (hfetch _ hU) (hmiss l reach hl hU) ag
            exact ⟨r', stepM_of_step sr, ag'⟩
          · exact absurd f hs
      obtain ⟨r', sr, ag'⟩ := hr
      exact ⟨r', single_right (stepM_det E imgR _) sr, reach', ag',
        fun h hh => (hcfi h hh).2 l l' reach hl (hD h hh) st⟩

/-- From a related pair whose candidate state runs, a non-empty candidate segment to a related
    pair (as `segM`, with several regions). -/
theorem segMM (hdisj : Disjoint E imgL imgR Z gs)
    (hfetch : ∀ pc, ¬ (unionD gs).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (htot : ∀ g ∈ gs, g.Total)
    (hcfi : CfiHyps E imgL imgR P s0 Z gs) (hentry : EntryHyps E imgL imgR P s0 Z gs)
    (hmiss : MissHypM E imgL P s0 (unionD gs) Z) (hsys : SysHypM E imgL imgR P s0 Z)
    (l r : RV64Mixed.State) (inv : InvMM E imgL imgR P s0 Z gs l r) (hr : inP P r) :
    ∃ l' r' r1, stepM E imgR r r1 ∧ Core.Steps (stepM E imgR) (inP P) r1 r' ∧
      InvMM E imgL imgR P s0 Z gs l' r' := by
  obtain ⟨reach, ag, hat⟩ := inv
  have hl : inP P l := by unfold inP inDom; rw [agm_exit ag, agm_pc ag]; exact hr
  by_cases hU : (unionD gs).mem l.integer.pc
  · obtain ⟨g, hg, hD⟩ := mem_unionD.mp hU
    have hpc := hat g hg hl.2 hD
    have hpre := hentry g hg l reach hl hpc
    have hsubL : ∀ u, inDom g.D u.integer → inP P u := fun _ h => ⟨hsub g hg _ h.1, h.2⟩
    obtain ⟨l', run⟩ := htot g hg l hl.2 hpc hpre
    obtain ⟨r', hr', ag'⟩ := g.matchR l r hl.2 hpc hpre ag l' run
    have inv' : InvMM E imgL imgR P s0 Z gs l' r' :=
      ⟨reach.trans (run_steps hsubL run), ag',
        fun h hh => atEntry_end g h (hdisj g hg h hh) (hcfi h hh) (hsub g hg) run reach
          (.inl ⟨hD, hl.2⟩)⟩
    have hrD : inDom g.D r.integer := by
      unfold inDom; rw [← agm_exit ag, ← agm_pc ag]; exact ⟨hD, hl.2⟩
    cases hr' with
    | done h => exact absurd hrD h
    | step _ st rest => exact ⟨_, r', _, st, run_steps hsubL rest, inv'⟩
  · have hD : ∀ h ∈ gs, ¬ h.D.mem l.integer.pc := fun h hh hm =>
      hU (mem_unionD.mpr ⟨h, hh, hm⟩)
    obtain ⟨l1, st⟩ := hsafe l reach hl
    have reach' : ReachedM E imgL P s0 l1 := reach.trans (.step hl st (.refl _))
    have hr1 : ∃ r1, stepM E imgR r r1 ∧ AgM Z l1 r1 := by
      by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
      · exact hsys l r l1 reach hs ag st
      · rcases st with sm | ⟨f, _, _⟩
        · obtain ⟨r1, sr, ag'⟩ := step_congrM sm (hfetch _ hU) (hmiss l reach hl hU) ag
          exact ⟨r1, stepM_of_step sr, ag'⟩
        · exact absurd f hs
    obtain ⟨r1, sr, ag1⟩ := hr1
    exact ⟨l1, r1, r1, sr, .refl _, reach', ag1,
      fun h hh => (hcfi h hh).2 l l1 reach hl (hD h hh) st⟩

/-- The start relation: `s0` in no region strictly inside (H-cfi's start clause). -/
theorem inv_start (hcfi : CfiHyps E imgL imgR P s0 Z gs) {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0) :
    InvMM E imgL imgR P s0 Z gs s0 r0 :=
  ⟨.refl _, ag0, fun g hg => (hcfi g hg).1⟩

/-- **Prefix refinement in place with several regions, no termination needed** (as `prefixM`):
    in place of H-term, each region's original run exists (`Seg.Total`). -/
theorem prefixMM (hdisj : Disjoint E imgL imgR Z gs)
    (hfetch : ∀ pc, ¬ (unionD gs).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (htot : ∀ g ∈ gs, g.Total)
    (hcfi : CfiHyps E imgL imgR P s0 Z gs) (hentry : EntryHyps E imgL imgR P s0 Z gs)
    (hmiss : MissHypM E imgL P s0 (unionD gs) Z) (hsys : SysHypM E imgL imgR P s0 Z)
    {x : RV64Mixed.State} (hx : Core.Steps (stepM E imgR) (inP P) r0 x) :
    ∃ l r, ReachedM E imgL P s0 l ∧ Core.Steps (stepM E imgR) (inP P) x r ∧ AgM Z l r := by
  obtain ⟨l, r, ⟨reach, ag, _⟩, hxr⟩ := Core.prefix_of_segs' (stepM_det E imgR _)
    (segMM hdisj hfetch hsub hsafe htot hcfi hentry hmiss hsys) (inv_start hcfi ag0) hx
  exact ⟨l, r, reach, hxr, ag⟩

/-- **Whole-program refinement in place with several regions** (as `refineM`): two mixed images
    fetching the same outside every replaced region, a segment certificate per region (`typedSeg`
    for a typed region), the domains disjoint, from start states equal but for memory in `Z`:
    every run of the original from `s0` is matched by the candidate's from `r0`, the results
    equal but for memory in `Z`, under H-safe, H-term, H-cfi and H-entry per region, H-miss
    outside every region, and H-sys. -/
theorem refineMM (hdisj : Disjoint E imgL imgR Z gs)
    (hfetch : ∀ pc, ¬ (unionD gs).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.D.mem pc → P.mem pc)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyps E imgL imgR P s0 Z gs) (hentry : EntryHyps E imgL imgR P s0 Z gs)
    (hmiss : MissHypM E imgL P s0 (unionD gs) Z) (hsys : SysHypM E imgL imgR P s0 Z) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvMM E imgL imgR P s0 Z gs) s0 r0 :=
  (simMM hdisj hfetch hsub hcfi hentry hmiss hsys).totalRefine
    (stepM_det E imgR _) (inv_start hcfi ag0) (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

/-! ## Typed regions -/

/-- H-entry of a typed region is A's `EntryHypM`. -/
theorem entryHyp_typed {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry)
    (h : EntryHypM E imgL P s0 fL T) :
    ∀ l, ReachedM E imgL P s0 l → inP P l →
      l.integer.pc = (typedSeg (E := E) (Z := Z) T hc ht ho hz hfp hbL hbR hdom hent).e →
      (typedSeg (E := E) (Z := Z) T hc ht ho hz hfp hbL hbR hdom hent).Pre l :=
  h

/-- One region: `refineMM` on the single typed region gives `refineM`'s conclusion for the
    relation with one region (a check that the generalization specializes back). -/
theorem refineMM_one {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (ho : outsAll X = true) (hz : X.zone = 0) (hfp : noFpR fR = true)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry)
    (hfetch : ∀ pc, ¬ (regionDL fL []).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, (regionDL fL []).mem pc → P.mem pc)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry) (hentry : EntryHypM E imgL P s0 fL T)
    (hmiss : MissHypM E imgL P s0 (regionDL fL []) Z) (hsys : SysHypM E imgL imgR P s0 Z) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvMM E imgL imgR P s0 Z [typedSeg T hc ht ho hz hfp hbL hbR hdom hent]) s0 r0 := by
  have hU : unionD [typedSeg (E := E) (imgL := imgL) (imgR := imgR) (Z := Z)
      T hc ht ho hz hfp hbL hbR hdom hent] = regionDL fL [] := by
    simp [unionD]
  refine refineMM ?_ (hU ▸ hfetch) ?_ ag0 hsafe hterm ?_ ?_ (hU ▸ hmiss) hsys
  · intro g hg h hh
    simp only [List.mem_singleton] at hg hh
    exact .inl (hh ▸ hg ▸ rfl)
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg; exact hsub
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg; exact hcfi
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg; exact entryHyp_typed T hc ht ho hz hfp hbL hbR hdom hent hentry

end NoCompiler.Rel.ReplaceMixedMulti
