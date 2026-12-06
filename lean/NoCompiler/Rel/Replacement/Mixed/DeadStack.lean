import NoCompiler.Rel.Replacement.Mixed.DeadX

/-!
# Dead stack after the replaced region

`Dead` relates the two processes after the region while the registers the certificate does not
observe are dead. Memory there must agree everywhere but `Z` (the replaced bytes): the region's
certificate has no stack zone (`X.zone = 0`), so the candidate must leave every byte below `sp` as
the original does. Here it may not: the region's equivalence fixes memory but for `Z` and the
stack zone below the entry `sp` (`RegionEqVZ`, `regionEqVZ_typed`: the certificate's zone), and
after the region those bytes are *dead* — the original reads none of them before writing it.

A *stack map* `S` lists, at pcs after the return sites, the *window*: `sp`-relative byte ranges
that may differ there (`zW`). The relation after the region is `AgV` with memory excluded on `Z`
and the window at the left state's pc. The simulation (`simW`, `refineW`) takes one fact per step
(`DeadWStepHyp`, with dead registers and the window), one per `ecall` (`SysHypW`) and one for the
region's exits (`ExitStackHyp`: the zone the region left lies in the window at its exit). A pc
outside `S` has an empty window: the relation there is `Dead`'s.

`DeadStackScan` gives `DeadWStepHyp` from a kernel-checked scan of the original's image with
exceptions, the exceptions' reads left to an obligation of the original program (H-deadstack).
-/

namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.RV64MixedLower (isa)
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS exec_iff_safe_term)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv stepOf regionDL regionDR outsAll)
open NoCompiler.Rel.ReplaceCongrRV64 (AgZ)

/-! ## Stack windows -/

/-- A stack window: `sp`-relative byte ranges `(off, len)`, the bytes `sp + off + k` for
    `k < len`. -/
abbrev Win := List (Word × Nat)

/-- `x` lies in the window `W` at stack pointer `sp`. -/
def inWin (W : Win) (sp x : Word) : Prop := ∃ p ∈ W, (x - (sp + p.1)).toNat < p.2

/-- A stack map: at a pc, the window that may differ. -/
abbrev StackMap := List (Word × Win)

/-- The window at `pc` (empty outside the map). -/
def wAt (S : StackMap) (pc : Word) : Win := (S.lookup pc).getD []

/-- Memory that may differ at the left state `l`: `Z` and the window at its pc. -/
def zW (Z : Word → Prop) (S : StackMap) (l : RV64Mixed.State) : Word → Prop :=
  fun x => Z x ∨ inWin (wAt S l.integer.pc) (l.integer.reg Reg.sp) x

theorem inWin_nil {sp x : Word} : ¬ inWin [] sp x := by
  rintro ⟨p, hp, _⟩; cases hp

theorem wAt_none {S : StackMap} {pc : Word} (h : S.lookup pc = none) : wAt S pc = [] := by
  simp [wAt, h]

theorem zW_none {Z : Word → Prop} {S : StackMap} {l : RV64Mixed.State}
    (h : S.lookup l.integer.pc = none) (x : Word) : zW Z S l x ↔ Z x := by
  simp only [zW, wAt_none h]
  exact ⟨fun h' => h'.elim id (fun w => absurd w inWin_nil), Or.inl⟩

theorem zW_nil (Z : Word → Prop) (l : RV64Mixed.State) : zW Z [] l = Z := by
  funext x; exact propext (zW_none (by rfl) x)

/-- Agreement on a smaller set of differing bytes gives agreement on a larger one. -/
theorem agV_monoZ {V : RV64MixedLower.Reg → Bool} {Z Z' : Word → Prop} {s t : RV64Mixed.State}
    (hz : ∀ x, Z x → Z' x) (ag : AgV V Z s t) : AgV V Z' s t :=
  ⟨ag.reg, ag.flag, fun x hx => ag.mem x (fun h => hx (hz x h)), ag.pc, ag.aux⟩

theorem agV_zW_of {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {S : StackMap}
    {l r : RV64Mixed.State} (ag : AgV V Z l r) : AgV V (zW Z S l) l r :=
  agV_monoZ (fun _ h => Or.inl h) ag

theorem agV_zW_none {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {S : StackMap}
    {l r : RV64Mixed.State} (h : S.lookup l.integer.pc = none) (ag : AgV V (zW Z S l) l r) :
    AgV V Z l r :=
  agV_monoZ (fun x hx => (zW_none h x).mp hx) ag

/-! ## The region as a statement, with a stack zone -/

/-- **The region equivalence observing `V`, with a stack zone of `N` bytes**: as `RegionEqV`,
    the ends agreeing on memory but for `Z` and the `N` bytes below the entry `sp`
    (`Spec.stackRegion`). With `N = 0` it is `RegionEqV` (`regionEqVZ_of`). -/
def RegionEqVZ (cL cR : Code) (D : Dom) (e : Word)
    (P : (Word → Prop) → NoCompiler.State → Prop) (V : RV64MixedLower.Reg → Bool) (N : Nat) :
    Prop :=
  ∀ (Z : Word → Prop) (l r : NoCompiler.State), Entry D e l → P Z l → AgZ Z l r →
    Core.Exec (stepOf cL) (inDom D) (fun _ => True) l ∧
      ∀ l', Core.Run (stepOf cL) (inDom D) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom D) r r' ∧
          MAgree V (fun _ => true) (fun x => Z x ∨ (Spec.stackRegion l N).mem x)
            (RV64.Lower.view l') (RV64.Lower.view r')

/-- A region equivalence without a zone is one with any zone. -/
theorem regionEqVZ_of {cL cR : Code} {D : Dom} {e : Word}
    {P : (Word → Prop) → NoCompiler.State → Prop} {V : RV64MixedLower.Reg → Bool}
    (h : RegionEqV cL cR D e P V) (N : Nat) : RegionEqVZ cL cR D e P V N := by
  intro Z l r he hp ag
  obtain ⟨tot, seg⟩ := h Z l r he hp ag
  refine ⟨tot, fun l' run => ?_⟩
  obtain ⟨r', hr', ag'⟩ := seg l' run
  exact ⟨r', hr', ⟨ag'.reg, ag'.flag, fun x hx => ag'.mem x (fun h => hx (Or.inl h)), ag'.pc,
    ag'.aux⟩⟩

/-- Agreement but for `Z1`, then agreement but for `Z`: agreement but for both. -/
theorem MAgree.trans_agzW {V : RV64.Lower.Reg → Bool} {F : FlagBit → Bool}
    {Z Z1 : Word → Prop} {a b c : NoCompiler.State}
    (h1 : MAgree V F Z1 (RV64.Lower.view a) (RV64.Lower.view b)) (h2 : AgZ Z b c) :
    MAgree V F (fun x => Z x ∨ Z1 x) (RV64.Lower.view a) (RV64.Lower.view c) :=
  ⟨fun r hr => (h1.reg r hr).trans (h2.reg r rfl), fun f hf => (h1.flag f hf).trans (h2.flag f rfl),
    fun x hx => (h1.mem x (fun h => hx (Or.inr h))).trans (h2.mem x (fun h => hx (Or.inl h))),
    h1.pc.trans h2.pc, h1.aux.trans h2.aux⟩

open NoCompiler.Rel.ReplaceCtxRV64 (regionChecks regionChecks_sound run_regs0) in
/-- **A typed region's checks give its region equivalence with the certificate's stack zone**
    (`regionEqV_typed` without `X.zone = 0`). -/
theorem regionEqVZ_typed {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) :
    RegionEqVZ cL cR (regionDL fL []) fL.entry (sigPreRdV fL fR T) (outsV X) X.zone := by
  intro Z l r heL hpr ag
  have heR : Entry (regionDR fR []) fR.entry l := hdom ▸ hent ▸ heL
  obtain ⟨hML, hRR⟩ := regionChecks_sound hc ht T
  obtain ⟨a, hpa, hrda⟩ := hpr
  have totL : Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l :=
    Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩) (exec_top (hML a l heL hpa))
  refine ⟨totL, fun l' run => ?_⟩
  have zt : ZoneEntry X.entryZone fR.entry l l := ⟨heR.pc, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨r1, hr1, hob⟩ := hRR.matchRun ⟨heL, ⟨a, hpa⟩, heR, zt⟩ totL l' run
  have h1 : MAgree (outsV X) (fun _ => true) (fun x => (Spec.stackRegion l X.zone).mem x)
      (RV64.Lower.view l') (RV64.Lower.view r1) :=
    agree_of_obsV (V := fun _ => true) (F := fun _ => true) rfl (fun _ => Iff.rfl)
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      rfl (run_regs0 run) (run_regs0 hr1) hob
  have hpR := ReplaceCongrRV64.regionChecks_preR hc hpa
  have hexR := exec_iff_core_live.mp (ReplaceCongrRV64.regionChecks_meetsR hc T a l heR hpR)
  obtain ⟨r', hr', ag'⟩ := ReplaceCongrRV64.run_congrZ (fun y hy => hrda y hy) hne hr1 hexR ag
  rw [hdom] at hr'
  exact ⟨r', hr', MAgree.trans_agzW h1 ag'⟩

/-- **The region segment of a region equivalence with a zone, in the mixed images.** -/
theorem regionSegEqZ {E : SysEnv} {imgL imgR : Image} {cL cR : Code} {D : Dom} {e : Word}
    {P : (Word → Prop) → NoCompiler.State → Prop} {V : RV64MixedLower.Reg → Bool} {N : Nat}
    {Z : Word → Prop} (h : RegionEqVZ cL cR D e P V N)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    {l r : RV64Mixed.State} (heL : Entry D e l.integer) (hp : P Z l.integer) (ag : AgM Z l r) :
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom D u.integer) r r' ∧
        AgV V (fun x => Z x ∨ (Spec.stackRegion l.integer N).mem x) l' r' := by
  intro l' run
  obtain ⟨agz, hfr⟩ := agm_iff.mp ag
  obtain ⟨totL, seg⟩ := h Z l.integer r.integer heL hp agz
  obtain ⟨frun, hfl⟩ := run_lower hbL run totL
  obtain ⟨r2, hr2, ag2⟩ := seg _ frun
  exact ⟨{ r with integer := r2 }, run_lift hbR r hr2, agV_of ag2 (hfl.trans hfr)⟩

/-! ## Whole-program refinement with a dead stack -/

section
variable (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- The relation at segment boundaries with dead registers and a dead stack: as `InvV`, memory
    excluded on `Z` and the window at the left state's pc. -/
abbrev InvW (D : Dom) (e : Word) (Z : Word → Prop) (K : DeadMap) (S : StackMap)
    (l r : RV64Mixed.State) : Prop :=
  ReachedM E imgL P s0 l ∧ AgV (vSt K l) (zW Z S l) l r ∧ AtEntry D e l

/-- **The step fact with dead registers and a dead stack** (from the scan, `DeadStackScan`): at a
    reached running state whose pc is in the dead map or the stack map and is not an `ecall`,
    every state agreeing with it as the maps allow there steps, in the original, to a state
    agreeing with the successor as they allow at the successor's pc. -/
def DeadWStepHyp (Z : Word → Prop) (K : DeadMap) (S : StackMap) : Prop :=
  ∀ l t l', ReachedM E imgL P s0 l → inP P l →
    ((K.lookup l.integer.pc).isSome || (S.lookup l.integer.pc).isSome) = true →
    imgL.fetch l.integer.pc ≠ some (.ordinary, 0x00000073) →
    AgV (vAt K l.integer.pc) (zW Z S l) l t → RV64Mixed.Step imgL Perm.top l l' →
    ∃ t', RV64Mixed.Step imgL Perm.top t t' ∧ AgV (vAt K l'.integer.pc) (zW Z S l') l' t'

/-- **H-sys with dead registers and a dead stack**: at a reached `ecall`, the environment
    answers two states agreeing as the maps allow with states agreeing as they allow. -/
def SysHypW (Z : Word → Prop) (K : DeadMap) (S : StackMap) : Prop :=
  ∀ l r l', ReachedM E imgL P s0 l → inP P l → imgL.fetch l.integer.pc = some (.ordinary, 0x00000073) →
    AgV (vAt K l.integer.pc) (zW Z S l) l r → stepM E imgL l l' →
    ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') (zW Z S l') l' r'

/-- **H-exit for the stack**: a run of the region from a reached entry ends where the window
    covers the region's stack zone (the `N` bytes below the entry `sp`). From the scan: `sp` is
    restored at the exit, and the return sites' window holds `[-N, 0)`. -/
def ExitStackHyp (D : Dom) (e : Word) (N : Nat) (S : StackMap) : Prop :=
  ∀ l0 l', ReachedM E imgL P s0 l0 → inP P l0 → l0.integer.pc = e →
    Core.Run (stepM E imgL) (fun u => inDom D u.integer) l0 l' →
    ∀ x, (Spec.stackRegion l0.integer N).mem x →
      inWin (wAt S l'.integer.pc) (l'.integer.reg Reg.sp) x

variable {E imgL imgR P s0}

/-- With an empty stack map the step fact is `Dead`'s. -/
theorem deadWStepHyp_nil {Z : Word → Prop} {K : DeadMap} (h : DeadStepHyp E imgL P s0 Z K) :
    DeadWStepHyp E imgL P s0 Z K [] := by
  intro l t l' reach hl hk hs ag st
  rw [zW_nil] at ag ⊢
  exact h l t l' reach hl (by simpa using hk) hs ag st

/-- With an empty stack map H-sys is `Dead`'s. -/
theorem sysHypW_nil {Z : Word → Prop} {K : DeadMap} (h : SysHypV E imgL imgR P s0 Z K) :
    SysHypW E imgL imgR P s0 Z K [] := by
  intro l r l' reach hl hs ag st
  rw [zW_nil] at ag ⊢
  exact h l r l' reach hl hs ag st

/-- **The relational simulation from a region equivalence with a stack zone**, dead registers
    and a dead stack. -/
theorem simW {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {N : Nat} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (h : RegionEqVZ cL cR D e Pr V N) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hKD : ∀ pc, D.mem pc → K.lookup pc = none) (hSD : ∀ pc, D.mem pc → S.lookup pc = none)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hstep : DeadWStepHyp E imgL P s0 Z K S)
    (hexit : ExitHyp E imgL P s0 D K V) (hexs : ExitStackHyp E imgL P s0 D e N S)
    (hsys : SysHypW E imgL imgR P s0 Z K S) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvW E imgL P s0 D e Z K S) (InvW E imgL P s0 D e Z K S) where
  dom l r h := by unfold inP inDom; rw [(agV_parts h.2.1).2.2.1, agV_pc h.2.1]
  final _ _ h _ := h
  seg l r hi hl := by
    obtain ⟨reach, ag, hat⟩ := hi
    rw [vSt_live hl.2] at ag
    by_cases hD : D.mem l.integer.pc
    · have hpc := hat hl.2 hD
      rw [vAt_none (hKD _ hD)] at ag
      have ag0 : AgM Z l r := agV_zW_none (hSD _ hD) ag
      obtain ⟨hsp, hral, hrout, hp⟩ := hentry l reach hl hpc
      have heL : Entry D e l.integer := ⟨hpc, hl.2, hrout, hral, hsp⟩
      have hsubL : ∀ u, inDom D u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
      refine ⟨fun u => inDom D u.integer, fun u => inDom D u.integer,
        ⟨hD, hl.2⟩, hsubL, hsubL, fun l' run => ?_⟩
      obtain ⟨r', hr', ag'⟩ := regionSegEqZ (E := E) h hbL hbR heL hp ag0 l' run
      have hend := run_last run
      have hwin := hexs l l' reach hl hpc run
      have ag'' : AgV V (zW Z S l') l' r' :=
        agV_monoZ (fun x hx => hx.elim Or.inl (fun hz => Or.inr (hwin x hz))) ag'
      refine ⟨r', hr', reach.trans (run_steps hsubL run), agV_mono ?_ ag'',
        fun hl' hD' => absurd ⟨hD', hl'⟩ hend⟩
      intro x hx
      unfold vSt at hx
      split at hx
      · next hlv =>
        obtain ⟨u, _, su, hu, stu⟩ := run_lastStep run ⟨hD, hl.2⟩
        have hnD : ¬ D.mem l'.integer.pc := fun h => hend ⟨h, hlv⟩
        exact vLe_sound (hexit u l' (reach.trans (steps_mono hsubL su)) hu.2 hu.1 stu hlv hnD) x hx
      · cases hx
    · refine ⟨(· = l), fun u => u = r ∧ ¬ stepM E imgR r r, rfl, fun _ h => h ▸ hl,
        fun _ h => ?_, fun l' run => ?_⟩
      · rw [h.1]; unfold inP inDom; rw [← (agV_parts ag).2.2.1, ← agV_pc ag]; exact hl
      obtain ⟨st, _⟩ := ReplaceUntypedRV64.run_eq_single run rfl
      have reach' : ReachedM E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') (zW Z S l') l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hl hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · have hf : imgL.fetch r.integer.pc = imgR.fetch r.integer.pc := by
              rw [← agV_pc ag]; exact hfetch _ hD
            by_cases hm : ((K.lookup l.integer.pc).isSome || (S.lookup l.integer.pc).isSome) = true
            · obtain ⟨r', sr, ag'⟩ := hstep l r l' reach hl hm hs ag sm
              have sr' : RV64Mixed.Step imgR Perm.top r r' := by
                cases sr with
                | exec f d lv al run => exact .exec (hf ▸ f) d lv al run
              exact ⟨r', stepM_of_step sr', agV_mono (vSt_le K l') ag'⟩
            · have hk : K.lookup l.integer.pc = none := by
                cases h1 : K.lookup l.integer.pc
                · rfl
                · simp [h1] at hm
              have hsn : S.lookup l.integer.pc = none := by
                cases h1 : S.lookup l.integer.pc
                · rfl
                · simp [h1] at hm
              rw [vAt_none hk] at ag
              obtain ⟨r', sr, ag'⟩ :=
                step_congrM sm (hfetch _ hD) (hmiss l reach hl hD) (agV_zW_none hsn ag)
              exact ⟨r', stepM_of_step sr, agV_zW_of (agV_mono (fun _ _ => rfl) ag')⟩
          · exact absurd f hs
      obtain ⟨r', sr, ag'⟩ := hr
      exact ⟨r', single_right (stepM_det E imgR _) sr, reach', ag', hcfi.2 l l' reach hl hD st⟩

/-- **Whole-program refinement in place from a region equivalence with a stack zone**, the
    registers it does not observe and the zone dead after it. The results are equal but for
    memory in `Z` and the window, and the registers that may still differ. -/
theorem refineW {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {N : Nat} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (h : RegionEqVZ cL cR D e Pr V N) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hKD : ∀ pc, D.mem pc → K.lookup pc = none) (hSD : ∀ pc, D.mem pc → S.lookup pc = none)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hstep : DeadWStepHyp E imgL P s0 Z K S)
    (hexit : ExitHyp E imgL P s0 D K V) (hexs : ExitStackHyp E imgL P s0 D e N S)
    (hsys : SysHypW E imgL imgR P s0 Z K S) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvW E imgL P s0 D e Z K S) s0 r0 :=
  (simW h hbL hbR hfetch hsub hKD hSD hcfi hentry hmiss hstep hexit hexs hsys).totalRefine
    (stepM_det E imgR _) ⟨.refl _, agV_zW_of (agV_mono (fun _ _ => rfl) ag0), hcfi.1⟩
    (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

end

end NoCompiler.Rel.ReplaceMixed
