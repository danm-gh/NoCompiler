import NoCompiler.Rel.Replacement.Mixed.Sys

/-!
# Dead registers after the replaced region

The region certificate observes the ABI outputs and the callee-saved registers, not all 31
(`outsAll`): after the region returns, the two processes may differ in the other registers. They
stay related while those registers are dead: a *dead map* `K` lists, at pcs after the return
sites, the registers that may still differ; each listed instruction reads none of them (its
agreeing set computed by `postList`, as `Lowered.exec_congr` uses it) and the registers that may
differ at every static successor are among those that may differ after it (`deadOk`, a kernel
`decide`). At a pc outside `K` the two states agree on every register, as in `ReplaceMixed`.

At an `ecall` listed in `K` the environment must read none of the differing registers: an
environment assumption (`EnvRegs`: the kernel's answer depends only on the registers the call
reads, `linuxRegs`, and resumes at `pc + 4` unless the process exits) and an input contract
(H-sysdead, `SysDeadHyp`: at those `ecall`s the call reads none of them).
-/

namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.RV64MixedLower (isa)
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS exec_iff_safe_term)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv stepOf regionDL regionDR outsAll)
open NoCompiler.Rel.ReplaceCongrRV64 (AgZ)

/-! ## Register sets -/

/-- Every register of the fixed-width view. -/
def allV : List RV64MixedLower.Reg := none :: (List.finRange 32).map some

theorem mem_allV (r : RV64MixedLower.Reg) : r ∈ allV := by
  cases r with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)

/-- `V ⊆ W`. -/
def vLe (V W : RV64MixedLower.Reg → Bool) : Bool := allV.all fun r => !V r || W r

theorem vLe_sound {V W : RV64MixedLower.Reg → Bool} (h : vLe V W = true) (r : RV64MixedLower.Reg)
    (hr : V r = true) : W r = true := by
  have := List.all_eq_true.mp h r (mem_allV r)
  simp only [hr, Bool.not_true, Bool.false_or] at this
  exact this

/-- A dead map: at a pc, the registers that may differ. -/
abbrev DeadMap := List (Word × List NoCompiler.Reg)

/-- The registers that agree at `pc`: all but the listed ones. -/
def vAt (K : DeadMap) (pc : Word) : RV64MixedLower.Reg → Bool :=
  match K.lookup pc with
  | some ks => fun r => match r with | none => true | some x => !ks.contains x
  | none => fun _ => true

/-- The registers the certificate's observation fixes: its outputs (and `x0`). -/
def outsV (X : Cert) : RV64MixedLower.Reg → Bool
  | none => true
  | some x => x == 0 || X.outs.contains x

/-! ## Agreement on a register set -/

/-- Two mixed states equal but for memory in `Z` and the registers outside `V`. -/
abbrev AgV (V : RV64MixedLower.Reg → Bool) (Z : Word → Prop) (s t : RV64Mixed.State) : Prop :=
  MAgree V (fun _ => true) Z (RV64MixedLower.view s) (RV64MixedLower.view t)

theorem agV_parts {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {s t : RV64Mixed.State}
    (ag : AgV V Z s t) :
    s.integer.regs 0 = t.integer.regs 0 ∧ s.integer.trace = t.integer.trace ∧
      s.integer.exit = t.integer.exit ∧ RV64MixedLower.extOf s = RV64MixedLower.extOf t := by
  have := MAgree.aux ag
  simp only [RV64MixedLower.view, RV64MixedLower.liftM, RV64.Lower.view, Prod.mk.injEq] at this
  exact ⟨this.1.1, this.1.2.1, this.1.2.2, this.2⟩

theorem agV_pc {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {s t : RV64Mixed.State}
    (ag : AgV V Z s t) : s.integer.pc = t.integer.pc := MAgree.pc ag

theorem agV_mono {V W : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {s t : RV64Mixed.State}
    (h : ∀ r, W r = true → V r = true) (ag : AgV V Z s t) : AgV W Z s t :=
  ⟨fun r hr => ag.reg r (h r hr), ag.flag, ag.mem, ag.pc, ag.aux⟩

theorem agV_all {Z : Word → Prop} {s t : RV64Mixed.State} :
    AgV (fun _ => true) Z s t ↔ AgM Z s t := Iff.rfl

/-! ## The check -/

/-- No floating-point flag of the view is unknown. -/
def fAll (F : FlagBit → Bool) : Bool := [FlagBit.n, .z, .c, .v, .q].all F

/-- The dead-map entry `(pc, ks)`: the instruction at `pc` is not an `ecall`, its agreeing set
    from `vAt K pc` is computed (`postList`: it reads no register that may differ) and covers
    the agreeing set of each static successor (it has only static successors). A pc that fetches
    or decodes nothing has no step and needs nothing (e.g. after an `exit` call). -/
def deadStepOk (fetch : Word → Option (Width × BitVec 32)) (K : DeadMap) (pc : Word) : Bool :=
  match fetch pc with
  | some raw =>
    match decodeFetched raw with
    | some op =>
      if op = .integer .ecall then false else
      match RV64MixedLower.lower (raw.1, op), staticSuccs pc raw.1 op with
      | some ops, some L =>
        match postList (fun _ => 0) true (vAt K pc) (fun _ => true) ops with
        | some a => fAll a.2 && L.all fun q => vLe (vAt K q) a.1
        | none => false
      | _, _ => false
    | none => true
  | none => true

/-- An `ecall` in the dead map: the registers agreeing at `pc + 4` agree at `pc`. -/
def deadSysOk (K : DeadMap) (pc : Word) : Bool := vLe (vAt K (pc + 4)) (vAt K pc)

/-- The dead map's entries: steps (`deadStepOk`) or `ecall`s (`deadSysOk`), none in the region. -/
def deadOk (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap) : Bool :=
  K.all fun p => !decide (D.mem p.1) &&
    if fetch p.1 = some (.ordinary, 0x00000073) then deadSysOk K p.1 else deadStepOk fetch K p.1

theorem flagBit_all (F : FlagBit → Bool) (h : fAll F = true) (f : FlagBit) : F f = true := by
  simp only [fAll, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases f
  all_goals simp_all

/-! ## Step congruence modulo the dead registers -/

theorem deadStep_post {fetch : Word → Option (Width × BitVec 32)} {K : DeadMap} {pc : Word}
    (h : deadStepOk fetch K pc = true) {raw : Width × BitVec 32} {op : Operation}
    (hf : fetch pc = some raw) (hd : decodeFetched raw = some op) :
    op ≠ .integer .ecall ∧ ∃ ops L a, RV64MixedLower.lower (raw.1, op) = some ops ∧
      staticSuccs pc raw.1 op = some L ∧
      postList (fun _ => 0) true (vAt K pc) (fun _ => true) ops = some a ∧
      (∀ f, a.2 f = true) ∧ ∀ q ∈ L, ∀ r, vAt K q r = true → a.1 r = true := by
  unfold deadStepOk at h
  rw [hf] at h; simp only at h; rw [hd] at h; simp only at h
  by_cases he : op = .integer .ecall
  · rw [if_pos he] at h; cases h
  rw [if_neg he] at h
  refine ⟨he, ?_⟩
  revert h
  cases hl : RV64MixedLower.lower (raw.1, op) with
  | none => simp
  | some ops =>
    cases hs : staticSuccs pc raw.1 op with
    | none => simp
    | some L =>
      cases hp : postList (fun _ => 0) true (vAt K pc) (fun _ => true) ops with
      | none => intro h; dsimp only at h; rw [hp] at h; cases h
      | some a =>
        intro h
        dsimp only at h; rw [hp] at h
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        exact ⟨ops, L, a, rfl, rfl, hp, flagBit_all _ h.1, fun q hq r hr => vLe_sound (h.2 q hq) r hr⟩

/-- **Mixed step congruence modulo the dead registers**: a step of the left image at a pc of the
    dead map, from a state agreeing with another on the registers that agree there, whose reads
    miss `Z`, is matched by a step of the right image when the two images fetch the same at the
    pc; the results agree on the registers that agree at the new pc. -/
theorem step_congrV {imgL imgR : Image} {Z : Word → Prop} {K : DeadMap}
    {s s' t : RV64Mixed.State} (st : RV64Mixed.Step imgL Perm.top s s')
    (hk : deadStepOk imgL.fetch K s.integer.pc = true)
    (hf : imgL.fetch s.integer.pc = imgR.fetch s.integer.pc)
    (miss : ∀ raw op, imgL.fetch s.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ RV64MixedLower.evs (raw.1, op) s, MissesRd Z e)
    (ag : AgV (vAt K s.integer.pc) Z s t) :
    ∃ t', RV64Mixed.Step imgR Perm.top t t' ∧ AgV (vAt K s'.integer.pc) Z s' t' := by
  have hmem := fun {raw op L} f d hL => step_succ (raw := raw) (op := op) (L := L) st f d hL
  cases st with
  | @exec raw op f d live allowed run =>
    obtain ⟨_, ops, L, a, hl, hL, hp, hF, hcov⟩ := deadStep_post hk f d
    have hrun : ∀ u : RV64Mixed.State, isa.runAt (raw.1, op) ops u =
        (RV64MixedLower.outcome (raw.1, op) u, RV64MixedLower.evs (raw.1, op) u) :=
      fun u => RV64MixedLower.lower_run (raw.1, op) ops u hl
    have miss' : ∀ e ∈ (isa.runAt (raw.1, op) ops s).2, MissesRd Z e := by
      rw [hrun]; exact miss raw op f d
    obtain ⟨ev, h | ⟨s1, t1, hs1, ht1, ag1⟩⟩ :=
      Lowered.exec_congr isa (fun _ => 0) (fun _ _ _ _ => Nat.zero_le _) hl hp ag miss'
    · have h1 : RV64Mixed.exec raw.1 op s = none := h.1
      rw [h1] at run; cases run
    · have e1 : s1 = s' := by
        have : isa.exec (raw.1, op) s = RV64Mixed.exec raw.1 op s := rfl
        rw [this, run] at hs1; cases hs1; rfl
      subst e1
      have hpc : t.integer.pc = s.integer.pc := (MAgree.pc ag).symm
      have hxt : t.integer.exit = none := (agV_parts ag).2.2.1 ▸ live
      have hrs : (isa.runAt (raw.1, op) ops s).1 = .ok (RV64MixedLower.view s1) := by
        rw [hrun]; exact outcome_ok run
      have hrt : (isa.runAt (raw.1, op) ops t).1 = .ok (RV64MixedLower.view t1) := by
        rw [hrun]; exact outcome_ok (show RV64Mixed.exec raw.1 op t = some t1 from ht1)
      have hok : RV64Mixed.Allowed Perm.top op t :=
        (Lowered.instrOk_congr isa Perm.top hl ev hrs hrt).mp allowed
      have hq : s1.integer.pc ∈ L := hmem f d hL
      refine ⟨t1, .exec (hpc ▸ hf ▸ f) d hxt hok ht1, ?_⟩
      exact ⟨fun r hr => ag1.reg r (hcov _ hq r hr), fun g _ => ag1.flag g (hF g), ag1.mem,
        ag1.pc, ag1.aux⟩

/-! ## Dead-map lookups -/

theorem lookup_mem : ∀ {K : DeadMap} {pc : Word} {ks : List NoCompiler.Reg},
    K.lookup pc = some ks → (pc, ks) ∈ K
  | [], _, _, h => by simp at h
  | (a, b) :: t, pc, ks, h => by
    by_cases e : pc = a
    · subst e; simp at h; subst h; exact List.mem_cons_self
    · have hb : (pc == a) = false := by simp [e]
      have : List.lookup pc ((a, b) :: t) = List.lookup pc t := by
        simp only [List.lookup, hb]
      rw [this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem vAt_none {K : DeadMap} {pc : Word} (h : K.lookup pc = none) : vAt K pc = fun _ => true := by
  simp [vAt, h]

theorem deadOk_mem {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {K : DeadMap}
    (h : deadOk fetch D K = true) {pc : Word} {ks : List NoCompiler.Reg} (hk : K.lookup pc = some ks) :
    ¬ D.mem pc ∧ (fetch pc = some (.ordinary, 0x00000073) → deadSysOk K pc = true) ∧
      (fetch pc ≠ some (.ordinary, 0x00000073) → deadStepOk fetch K pc = true) := by
  have := List.all_eq_true.mp h _ (lookup_mem hk)
  rw [Bool.and_eq_true] at this
  obtain ⟨hD, hc⟩ := this
  refine ⟨by simpa using hD, fun he => ?_, fun he => ?_⟩
  · rw [if_pos he] at hc; exact hc
  · rw [if_neg he] at hc; exact hc

/-- In the region every register agrees. -/
theorem vAt_in {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {K : DeadMap}
    (h : deadOk fetch D K = true) {pc : Word} (hD : D.mem pc) : vAt K pc = fun _ => true := by
  cases hk : K.lookup pc with
  | none => exact vAt_none hk
  | some ks => exact absurd hD (deadOk_mem h hk).1

/-! ## The region segment with the observed registers -/

open NoCompiler.Rel.ReplaceCtxRV64 (regionChecks regionChecks_sound agree_of_obs run_regs0)

/-- The agreement after a region from its observation `ObsFrom`, on the observed registers. -/
theorem agree_of_obsV {X : Cert} {N : Nat} {Z : Word → Prop} {V : RV64.Lower.Reg → Bool}
    {F F' : Shared.FlagBit → Bool} (hz : X.zone = N) {l r l' r' : State}
    (hW : ∀ x, Z x ↔ (Spec.stackRegion l N).mem x)
    (ag : MAgree V F Z (RV64.Lower.view l) (RV64.Lower.view r)) (h0 : l.regs 0 = r.regs 0)
    (h0l : l'.regs 0 = l.regs 0) (h0r : r'.regs 0 = r.regs 0)
    (h : ObsFrom X.obs l l' r' r.mem) :
    MAgree (outsV X) F' Z (RV64.Lower.view l') (RV64.Lower.view r') := by
  obtain ⟨hp, he, ht, hreg, hm⟩ := h
  refine ⟨fun x hx => ?_, fun _ _ => rfl, fun x hx => ?_, hp, ?_⟩
  · cases x with
    | none => rfl
    | some x =>
      show l'.reg x = r'.reg x
      simp only [outsV, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hx
      rcases hx with e | e
      · subst e; simp [State.reg]
      · exact hreg x e
  · apply hm x
    · simpa [Cert.obs, hz, ← hW] using hx
    · exact ag.mem x hx
  · simp only [RV64.Lower.view, Prod.mk.injEq]
    exact ⟨by rw [h0l, h0r, h0], ht, he⟩

/-- A mixed agreement from the integer parts' agreement and equal floating-point parts. -/
theorem agV_of {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {s t : RV64Mixed.State}
    (ag : MAgree V (fun _ => true) Z (RV64.Lower.view s.integer) (RV64.Lower.view t.integer))
    (hf : RV64MixedLower.extOf s = RV64MixedLower.extOf t) : AgV V Z s t := by
  have hp : s.integer.pc = t.integer.pc := MAgree.pc ag
  refine ⟨fun r h => MAgree.reg ag r h, fun f h => MAgree.flag ag f h,
    fun x h => MAgree.mem ag x h, hp, ?_⟩
  show ((RV64.Lower.view s.integer).aux, RV64MixedLower.extOf s) =
    ((RV64.Lower.view t.integer).aux, RV64MixedLower.extOf t)
  rw [MAgree.aux ag, hf]

/-- The typed precondition with the candidate's readable bytes outside `Z`. -/
def sigPreRdV (fL fR : Typed.Fn) (T : Typed.TokEnv) (Z : Word → Prop) (s : NoCompiler.State) :
    Prop :=
  ∃ a : Typed.Val × Typed.TokFp, fL.sig.Pre T a.1 a.2 s ∧
    ∀ y, ((fR.sig.spec T).perm a s).readable y → ¬ Z y

/-- **The region segment, fixed width, observed registers**: `regionSeg` for a certificate
    observing any registers (`outsV`): the ends agree on the observed registers, and memory but
    for `Z`. -/
theorem regionSegV {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop}
    (T : Typed.TokEnv) (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (hz : X.zone = 0)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall)
    {l r : NoCompiler.State} (heL : Entry (regionDL fL []) fL.entry l)
    (heR : Entry (regionDR fR []) fR.entry l) (hpr : sigPreRdV fL fR T Z l)
    (ag : ReplaceCongrRV64.AgZ Z l r) :
    Core.Exec (stepOf cL) (inDom (regionDL fL [])) (fun _ => True) l ∧
      ∀ l', Core.Run (stepOf cL) (inDom (regionDL fL [])) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom (regionDR fR [])) r r' ∧
          MAgree (outsV X) (fun _ => true) Z (RV64.Lower.view l') (RV64.Lower.view r') := by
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
  have h1' : MAgree (outsV X) (fun _ => true) (fun _ => False)
      (RV64.Lower.view l') (RV64.Lower.view r1) :=
    ⟨h1.reg, h1.flag, fun x _ => h1.mem x (by simp [hz, Spec.stackRegion, Shared.Region.mem]),
      h1.pc, h1.aux⟩
  have hpR := ReplaceCongrRV64.regionChecks_preR hc hpa
  have hexR := exec_iff_core_live.mp (ReplaceCongrRV64.regionChecks_meetsR hc T a l heR hpR)
  obtain ⟨r', hr', ag'⟩ := ReplaceCongrRV64.run_congrZ (fun y hy => hrda y hy)
    hne hr1 hexR ag
  exact ⟨r', hr', ReplaceCongrRV64.MAgree.trans_agz h1' ag'⟩

/-- **The region segment in the mixed images, observed registers.** -/
theorem regionSegMV {E : SysEnv} {imgL imgR : Image} {cL cR : Code} {fL fR : Typed.Fn} {X : Cert}
    {Z : Word → Prop} (T : Typed.TokEnv) (hc : regionChecks cL cR fL fR X [] [] = true)
    (ht : TableOk X.table) (hz : X.zone = 0)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    {l r : RV64Mixed.State} (heL : Entry (regionDL fL []) fL.entry l.integer)
    (heR : Entry (regionDR fR []) fR.entry l.integer)
    (hpr : sigPreRdV fL fR T Z l.integer) (ag : AgM Z l r) :
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom (regionDL fL []) u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom (regionDR fR []) u.integer) r r' ∧
        AgV (outsV X) Z l' r' := by
  intro l' run
  obtain ⟨agz, hfr⟩ := agm_iff.mp ag
  have hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall := by
    intro u _ hi
    obtain ⟨_, _, _, h⟩ := bind_sound hbR hi
    exact h rfl
  obtain ⟨totL, seg⟩ := regionSegV T hc ht hz hne heL heR hpr agz
  obtain ⟨frun, hfl⟩ := run_lower hbL run totL
  obtain ⟨r2, hr2, ag2⟩ := seg _ frun
  exact ⟨{ r with integer := r2 }, run_lift hbR r hr2, agV_of ag2 (hfl.trans hfr)⟩

/-! ## The region as a statement: checker or hand proof

`RegionEqV cL cR D e P V` is the region's equivalence on the fixed-width machine observing the
registers `V`: from an entry state satisfying `P Z`, the original's run in `D` exists, and each of
its finished runs is matched by the candidate's from a state equal but for memory in `Z`, the ends
agreeing on `V` and on memory but for `Z`. It mentions only the two codes, so the checker gives
it (`regionEqV_typed`) and so may a hand-written Lean proof of the same statement. With `V` all
registers it is `ReplaceMixedMulti.RegionEq`. `refineVE` is the whole-program refinement from
it. -/

/-- **The region equivalence observing `V`.** -/
def RegionEqV (cL cR : Code) (D : Dom) (e : Word)
    (P : (Word → Prop) → NoCompiler.State → Prop) (V : RV64MixedLower.Reg → Bool) : Prop :=
  ∀ (Z : Word → Prop) (l r : NoCompiler.State), Entry D e l → P Z l → AgZ Z l r →
    Core.Exec (stepOf cL) (inDom D) (fun _ => True) l ∧
      ∀ l', Core.Run (stepOf cL) (inDom D) l l' →
        ∃ r', Core.Run (stepOf cR) (inDom D) r r' ∧
          MAgree V (fun _ => true) Z (RV64.Lower.view l') (RV64.Lower.view r')

/-- The registers `rs` (and `x0`): an observed register set given by a list. -/
def obsOf (rs : List NoCompiler.Reg) : RV64MixedLower.Reg → Bool
  | none => true
  | some x => x == 0 || rs.contains x

theorem outsV_eq (X : Cert) : outsV X = obsOf X.outs := by
  funext r; cases r <;> rfl

/-- No `ecall` in a bound candidate's region (from the binding). -/
theorem noEcall_bindB {img : Image} {cR : Code} (hb : bindB img cR = true) (D : Dom) :
    ∀ u, inDom D u → cR.instr u.pc ≠ some .ecall := by
  intro u _ hi
  obtain ⟨_, _, _, h⟩ := bind_sound hb hi
  exact h rfl

/-- **A typed region's checks give its region equivalence**, observing the certificate's
    registers. -/
theorem regionEqV_typed {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} (T : Typed.TokEnv)
    (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table) (hz : X.zone = 0)
    (hne : ∀ u, inDom (regionDR fR []) u → cR.instr u.pc ≠ some .ecall)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry) :
    RegionEqV cL cR (regionDL fL []) fL.entry (sigPreRdV fL fR T) (outsV X) := by
  intro Z l r heL hpr ag
  have heR : Entry (regionDR fR []) fR.entry l := hdom ▸ hent ▸ heL
  have := regionSegV T hc ht hz hne heL heR hpr ag
  rw [hdom] at this
  exact this

/-- **The region segment of a region equivalence in the mixed images.** -/
theorem regionSegEq {E : SysEnv} {imgL imgR : Image} {cL cR : Code} {D : Dom} {e : Word}
    {P : (Word → Prop) → NoCompiler.State → Prop} {V : RV64MixedLower.Reg → Bool}
    {Z : Word → Prop} (h : RegionEqV cL cR D e P V)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    {l r : RV64Mixed.State} (heL : Entry D e l.integer) (hp : P Z l.integer) (ag : AgM Z l r) :
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom D u.integer) r r' ∧ AgV V Z l' r' := by
  intro l' run
  obtain ⟨agz, hfr⟩ := agm_iff.mp ag
  obtain ⟨totL, seg⟩ := h Z l.integer r.integer heL hp agz
  obtain ⟨frun, hfl⟩ := run_lower hbL run totL
  obtain ⟨r2, hr2, ag2⟩ := seg _ frun
  exact ⟨{ r with integer := r2 }, run_lift hbR r hr2, agV_of ag2 (hfl.trans hfr)⟩

/-! ## Whole-program refinement with dead registers -/

/-- A run that starts in its domain ends by a step from a state in the domain. -/
theorem run_lastStep {σ : Type} {R : σ → σ → Prop} {D : σ → Prop} {a b : σ}
    (run : Core.Run R D a b) (ha : D a) : ∃ u, Core.Run R D a b ∧ Core.Steps R D a u ∧ D u ∧ R u b := by
  induction run with
  | done hn => exact absurd ha hn
  | @step x x1 y hin st rest ih =>
    by_cases h1 : D x1
    · obtain ⟨u, _, su, hu, stu⟩ := ih h1
      exact ⟨u, .step hin st rest, .step hin st su, hu, stu⟩
    · cases rest with
      | done _ => exact ⟨x, .step hin st (.done h1), .refl _, hin, st⟩
      | step h _ _ => exact absurd h h1

theorem steps_mono {σ : Type} {R : σ → σ → Prop} {D D' : σ → Prop} (h : ∀ u, D u → D' u)
    {a b : σ} (s : Core.Steps R D a b) : Core.Steps R D' a b := by
  induction s with
  | refl => exact .refl _
  | step hd st _ ih => exact .step (h _ hd) st ih

/-- The registers that agree at a state: those of the dead map at its pc while it runs, none
    once it has finished (a finished process is observed by its trace, exit and memory). -/
def vSt (K : DeadMap) (l : RV64Mixed.State) : RV64MixedLower.Reg → Bool :=
  if l.integer.exit = none then vAt K l.integer.pc else fun _ => false

theorem vSt_le (K : DeadMap) (l : RV64Mixed.State) (r : RV64MixedLower.Reg)
    (h : vSt K l r = true) : vAt K l.integer.pc r = true := by
  unfold vSt at h; split at h
  · exact h
  · cases h

theorem vSt_live {K : DeadMap} {l : RV64Mixed.State} (h : live l) : vSt K l = vAt K l.integer.pc := by
  simp [vSt, show l.integer.exit = none from h]

section
variable (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- The relation at segment boundaries with dead registers: the left state reached and in the
    region only at its entry, the two equal but for memory in `Z` and the registers that may
    differ there (`vSt`). -/
abbrev InvV (D : Dom) (e : Word) (Z : Word → Prop) (K : DeadMap) (l r : RV64Mixed.State) : Prop :=
  ReachedM E imgL P s0 l ∧ AgV (vSt K l) Z l r ∧ AtEntry D e l

/-- **H-exit** (from checks, `exitHyp_of_scan`): a step leaving the region `D` from a reached
    running state lands, when the process still runs, where the registers that agree are among the
    observed ones `V0`. -/
def ExitHyp (D : Dom) (K : DeadMap) (V0 : RV64MixedLower.Reg → Bool) : Prop :=
  ∀ u l', ReachedM E imgL P s0 u → live u → D.mem u.integer.pc → stepM E imgL u l' → live l' →
    ¬ D.mem l'.integer.pc → vLe (vAt K l'.integer.pc) V0 = true

/-- **H-sys with dead registers** (from the environment assumption, `sysHypV_of_regs`): at a
    reached `ecall`, the environment answers two states agreeing as the dead map allows with
    states agreeing as it allows. -/
def SysHypV (Z : Word → Prop) (K : DeadMap) : Prop :=
  ∀ l r l', ReachedM E imgL P s0 l → inP P l → imgL.fetch l.integer.pc = some (.ordinary, 0x00000073) →
    AgV (vAt K l.integer.pc) Z l r → stepM E imgL l l' → ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') Z l' r'

/-- **The dead-register step fact** (from the scan, `deadStepHyp_of_deadOk`; with exceptions and
    an input contract, `ReplaceMixedDeadX.deadStepHyp_of_scanX`): at a reached running state whose
    pc is in the dead map `K` and is not an `ecall`, every state agreeing with it as `K` allows
    there (memory but `Z`) steps in the original to a state agreeing with the successor as `K`
    allows at the successor's pc. -/
def DeadStepHyp (Z : Word → Prop) (K : DeadMap) : Prop :=
  ∀ l t l', ReachedM E imgL P s0 l → inP P l → (K.lookup l.integer.pc).isSome = true →
    imgL.fetch l.integer.pc ≠ some (.ordinary, 0x00000073) →
    AgV (vAt K l.integer.pc) Z l t → RV64Mixed.Step imgL Perm.top l l' →
    ∃ t', RV64Mixed.Step imgL Perm.top t t' ∧ AgV (vAt K l'.integer.pc) Z l' t'

variable {E imgL imgR P s0}

/-- **The relational simulation with dead registers**: as `simM`, the region's certificate
    observing the registers `outsV X`, the other registers dead after it (`deadOk`, H-exit). -/
theorem simV {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop} {K : DeadMap}
    (T : Typed.TokEnv) (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (hz : X.zone = 0) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry)
    (hfetch : ∀ pc, ¬ (regionDL fL []).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, (regionDL fL []).mem pc → P.mem pc)
    (hdead : deadOk imgL.fetch (regionDL fL []) K = true)
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry) (hentry : EntryHypM E imgL P s0 fL T)
    (hrd : RdHyp E imgL P s0 fL fR T Z) (hmiss : MissHypM E imgL P s0 (regionDL fL []) Z)
    (hexit : ExitHyp E imgL P s0 (regionDL fL []) K (outsV X))
    (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvV E imgL P s0 (regionDL fL []) fL.entry Z K)
      (InvV E imgL P s0 (regionDL fL []) fL.entry Z K) where
  dom l r h := by unfold inP inDom; rw [(agV_parts h.2.1).2.2.1, agV_pc h.2.1]
  final _ _ h _ := h
  seg l r h hl := by
    obtain ⟨reach, ag, hat⟩ := h
    rw [vSt_live hl.2] at ag
    by_cases hD : (regionDL fL []).mem l.integer.pc
    · have hpc := hat hl.2 hD
      rw [vAt_in hdead hD] at ag
      obtain ⟨hsp, hral, hrout, hpa⟩ := hentry l reach hl hpc
      have heL : Entry (regionDL fL []) fL.entry l.integer := ⟨hpc, hl.2, hrout, hral, hsp⟩
      have heR : Entry (regionDR fR []) fR.entry l.integer :=
        ⟨hent ▸ hpc, hl.2, hdom ▸ hrout, hral, hsp⟩
      have hsubL : ∀ u, inDom (regionDL fL []) u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
      refine ⟨fun u => inDom (regionDL fL []) u.integer, fun u => inDom (regionDR fR []) u.integer,
        ⟨hD, hl.2⟩, hsubL, fun u h => hsubL u (hdom ▸ h), fun l' run => ?_⟩
      obtain ⟨r', hr', ag'⟩ := regionSegMV T hc ht hz hbL hbR heL heR
        (by obtain ⟨a, ha⟩ := hpa; exact ⟨a, ha, fun y hy => hrd l reach hl hpc a y ha hy⟩) ag l' run
      have hend := run_last run
      refine ⟨r', hr', reach.trans (run_steps hsubL run), agV_mono ?_ ag',
        fun hl' hD' => absurd ⟨hD', hl'⟩ hend⟩
      intro x hx
      unfold vSt at hx
      split at hx
      · next hlv =>
        obtain ⟨u, _, su, hu, stu⟩ := run_lastStep run ⟨hD, hl.2⟩
        have hnD : ¬ (regionDL fL []).mem l'.integer.pc := fun h => hend ⟨h, hlv⟩
        exact vLe_sound (hexit u l' (reach.trans (steps_mono hsubL su)) hu.2 hu.1 stu hlv hnD) x hx
      · cases hx
    · refine ⟨(· = l), fun u => u = r ∧ ¬ stepM E imgR r r, rfl, fun _ h => h ▸ hl,
        fun _ h => ?_, fun l' run => ?_⟩
      · rw [h.1]; unfold inP inDom; rw [← (agV_parts ag).2.2.1, ← agV_pc ag]; exact hl
      obtain ⟨st, _⟩ := ReplaceUntypedRV64.run_eq_single run rfl
      have reach' : ReachedM E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') Z l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hl hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · cases hk : K.lookup l.integer.pc with
            | none =>
              rw [vAt_none hk] at ag
              obtain ⟨r', sr, ag'⟩ := step_congrM sm (hfetch _ hD) (hmiss l reach hl hD) ag
              exact ⟨r', stepM_of_step sr, agV_mono (fun _ _ => rfl) ag'⟩
            | some ks =>
              have hk' := (deadOk_mem hdead hk).2.2 hs
              obtain ⟨r', sr, ag'⟩ := step_congrV sm hk' (hfetch _ hD) (hmiss l reach hl hD) ag
              exact ⟨r', stepM_of_step sr, agV_mono (vSt_le K l') ag'⟩
          · exact absurd f hs
      obtain ⟨r', sr, ag'⟩ := hr
      exact ⟨r', single_right (stepM_det E imgR _) sr, reach', ag', hcfi.2 l l' reach hl hD st⟩

variable (E imgL P s0) in
/-- **H-entry for a region equivalence**: at a reached entry, `sp` 16-aligned, `ra` 4-aligned and
    outside `D`, and the region's entry condition `P Z`. -/
def EntryHypE (D : Dom) (e : Word) (Pr : (Word → Prop) → NoCompiler.State → Prop)
    (Z : Word → Prop) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → inP P l → l.integer.pc = e →
    aligned (l.integer.reg Reg.sp) 16 ∧ aligned (l.integer.reg Reg.ra) 4 ∧
      ¬ D.mem (l.integer.reg Reg.ra) ∧ Pr Z l.integer

/-- H-entry and H-rdz give H-entry for the typed region equivalence's entry condition. -/
theorem entryHypE_typed {fL fR : Typed.Fn} {T : Typed.TokEnv} {Z : Word → Prop}
    (hentry : EntryHypM E imgL P s0 fL T) (hrd : RdHyp E imgL P s0 fL fR T Z) :
    EntryHypE E imgL P s0 (regionDL fL []) fL.entry (sigPreRdV fL fR T) Z := by
  intro l reach hl hpc
  obtain ⟨h1, h2, h3, a, ha⟩ := hentry l reach hl hpc
  exact ⟨h1, h2, h3, a, ha, fun y hy => hrd l reach hl hpc a y ha hy⟩

/-- **The relational simulation from a region equivalence** (checker or hand proof), with dead
    registers. -/
theorem simVS {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {K : DeadMap}
    (h : RegionEqV cL cR D e Pr V) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hKD : ∀ pc, D.mem pc → K.lookup pc = none)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hstep : DeadStepHyp E imgL P s0 Z K) (hexit : ExitHyp E imgL P s0 D K V)
    (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvV E imgL P s0 D e Z K) (InvV E imgL P s0 D e Z K) where
  dom l r h := by unfold inP inDom; rw [(agV_parts h.2.1).2.2.1, agV_pc h.2.1]
  final _ _ h _ := h
  seg l r hi hl := by
    obtain ⟨reach, ag, hat⟩ := hi
    rw [vSt_live hl.2] at ag
    by_cases hD : D.mem l.integer.pc
    · have hpc := hat hl.2 hD
      rw [vAt_none (hKD _ hD)] at ag
      obtain ⟨hsp, hral, hrout, hp⟩ := hentry l reach hl hpc
      have heL : Entry D e l.integer := ⟨hpc, hl.2, hrout, hral, hsp⟩
      have hsubL : ∀ u, inDom D u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
      refine ⟨fun u => inDom D u.integer, fun u => inDom D u.integer,
        ⟨hD, hl.2⟩, hsubL, hsubL, fun l' run => ?_⟩
      obtain ⟨r', hr', ag'⟩ := regionSegEq (E := E) h hbL hbR heL hp ag l' run
      have hend := run_last run
      refine ⟨r', hr', reach.trans (run_steps hsubL run), agV_mono ?_ ag',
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
      have hr : ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') Z l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hl hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · cases hk : K.lookup l.integer.pc with
            | none =>
              rw [vAt_none hk] at ag
              obtain ⟨r', sr, ag'⟩ := step_congrM sm (hfetch _ hD) (hmiss l reach hl hD) ag
              exact ⟨r', stepM_of_step sr, agV_mono (fun _ _ => rfl) ag'⟩
            | some ks =>
              obtain ⟨r', sr, ag'⟩ := hstep l r l' reach hl (by rw [hk]; rfl) hs ag sm
              have hf : imgL.fetch r.integer.pc = imgR.fetch r.integer.pc := by
                rw [← agV_pc ag]; exact hfetch _ hD
              have sr' : RV64Mixed.Step imgR Perm.top r r' := by
                cases sr with
                | exec f d lv al run => exact .exec (hf ▸ f) d lv al run
              exact ⟨r', stepM_of_step sr', agV_mono (vSt_le K l') ag'⟩
          · exact absurd f hs
      obtain ⟨r', sr, ag'⟩ := hr
      exact ⟨r', single_right (stepM_det E imgR _) sr, reach', ag', hcfi.2 l l' reach hl hD st⟩

/-- The dead-map scan (`deadOk`) and H-miss give the dead-register step fact. -/
theorem deadStepHyp_of_deadOk {D : Dom} {Z : Word → Prop} {K : DeadMap}
    (hdead : deadOk imgL.fetch D K = true) (hmiss : MissHypM E imgL P s0 D Z) :
    DeadStepHyp E imgL P s0 Z K := by
  intro l t l' reach hl hk hs ag st
  cases hks : K.lookup l.integer.pc with
  | none => rw [hks] at hk; cases hk
  | some ks =>
    have ⟨hD, _, hstep⟩ := deadOk_mem hdead hks
    exact step_congrV (imgR := imgL) st (hstep hs) rfl (hmiss l reach hl hD) ag

/-- `deadOk` keeps the region out of the dead map. -/
theorem lookup_none_of_deadOk {fetch : Word → Option (Width × BitVec 32)} {D : Dom} {K : DeadMap}
    (h : deadOk fetch D K = true) (pc : Word) (hD : D.mem pc) : K.lookup pc = none := by
  cases hk : K.lookup pc with
  | none => rfl
  | some ks => exact absurd hD (deadOk_mem h hk).1

/-- **The relational simulation from a region equivalence** (checker or hand proof), with dead
    registers checked by the scan (`deadOk`). -/
theorem simVE {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {K : DeadMap}
    (h : RegionEqV cL cR D e Pr V) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hdead : deadOk imgL.fetch D K = true)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hexit : ExitHyp E imgL P s0 D K V)
    (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvV E imgL P s0 D e Z K) (InvV E imgL P s0 D e Z K) :=
  simVS h hbL hbR hfetch hsub (lookup_none_of_deadOk hdead) hcfi hentry hmiss
    (deadStepHyp_of_deadOk hdead hmiss) hexit hsys

/-- **Whole-program refinement in place from a region equivalence** with the dead-register step
    fact (`DeadStepHyp`: from the scan, or from the scan with exceptions and an input contract). -/
theorem refineVS {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {K : DeadMap}
    (h : RegionEqV cL cR D e Pr V) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hKD : ∀ pc, D.mem pc → K.lookup pc = none)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hstep : DeadStepHyp E imgL P s0 Z K)
    (hexit : ExitHyp E imgL P s0 D K V) (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvV E imgL P s0 D e Z K) s0 r0 :=
  (simVS h hbL hbR hfetch hsub hKD hcfi hentry hmiss hstep hexit hsys).totalRefine
    (stepM_det E imgR _) ⟨.refl _, agV_mono (fun _ _ => rfl) ag0, hcfi.1⟩
    (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

/-- **Whole-program refinement in place from a region equivalence** (checker or hand proof,
    `RegionEqV`), observing `V` after the region with the other registers dead (`deadOk`,
    H-exit, H-sys with dead registers). -/
theorem refineVE {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {K : DeadMap}
    (h : RegionEqV cL cR D e Pr V) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hdead : deadOk imgL.fetch D K = true)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hexit : ExitHyp E imgL P s0 D K V)
    (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvV E imgL P s0 D e Z K) s0 r0 :=
  (simVE h hbL hbR hfetch hsub hdead hcfi hentry hmiss hexit hsys).totalRefine
    (stepM_det E imgR _) ⟨.refl _, agV_mono (fun _ _ => rfl) ag0, hcfi.1⟩
    (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

/-- **Whole-program refinement in place with dead registers**: as `refineMR`, the region's
    certificate observing the registers `outsV X` (the ABI outputs and callee-saved registers),
    the others dead after the region by the checked dead map `K` (`deadOk`) with H-exit and
    H-sys for it. The results are equal but for memory in `Z` and the registers that may still
    differ (none at a pc outside `K`, all once finished). -/
theorem refineV {cL cR : Code} {fL fR : Typed.Fn} {X : Cert} {Z : Word → Prop} {K : DeadMap}
    (T : Typed.TokEnv) (hc : regionChecks cL cR fL fR X [] [] = true) (ht : TableOk X.table)
    (hz : X.zone = 0) (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hdom : regionDR fR [] = regionDL fL []) (hent : fR.entry = fL.entry)
    (hfetch : ∀ pc, ¬ (regionDL fL []).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, (regionDL fL []).mem pc → P.mem pc)
    (hdead : deadOk imgL.fetch (regionDL fL []) K = true)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 (regionDL fL []) fL.entry) (hentry : EntryHypM E imgL P s0 fL T)
    (hrd : RdHyp E imgL P s0 fL fR T Z) (hmiss : MissHypM E imgL P s0 (regionDL fL []) Z)
    (hexit : ExitHyp E imgL P s0 (regionDL fL []) K (outsV X))
    (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvV E imgL P s0 (regionDL fL []) fL.entry Z K) s0 r0 :=
  (simV T hc ht hz hbL hbR hdom hent hfetch hsub hdead hcfi hentry hrd hmiss hexit hsys).totalRefine
    (stepM_det E imgR _) ⟨.refl _, agV_mono (fun _ _ => rfl) ag0, hcfi.1⟩
    (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

end

/-! ## H-sys with dead registers from the environment -/

/-- The registers the Linux kernel may read for the system call at `u` (RV64, number in `a7`):
    `a0` and `a7` for `exit` (93) and `exit_group` (94), `a0`–`a5` and `a7` otherwise. -/
def linuxRegs (u : NoCompiler.State) : List NoCompiler.Reg :=
  match (u.reg 17).toNat with
  | 93 | 94 => [10, 17]
  | _ => [10, 11, 12, 13, 14, 15, 17]

/-- **Register locality of the environment** (environment assumption, extends `EnvLocal`): for
    a footprint `foot` and the registers `regs` a call reads, states agreeing on the registers `V`
    (containing those the call reads) and outside any `S` the footprint misses are answered with
    states agreeing on `V` and outside `S`; a call the process survives resumes at `pc + 4`.
    **The kernel's answer depends only on the call's registers, the trace and the memory it
    reads, and it writes no register it does not read but `a0`.** -/
def EnvRegs (E : SysEnv) (foot : NoCompiler.State → Word → Prop)
    (regs : NoCompiler.State → List NoCompiler.Reg) : Prop :=
  (∀ (S : Word → Prop) (V : RV64.Lower.Reg → Bool) (u v : NoCompiler.State),
    MAgree V (fun _ => true) S (RV64.Lower.view u) (RV64.Lower.view v) →
    (∀ x, foot u x → ¬ S x) → (∀ r ∈ regs u, V (some r) = true) →
    MAgree V (fun _ => true) S (RV64.Lower.view (E.next u)) (RV64.Lower.view (E.next v))) ∧
  ∀ u, (E.next u).exit = none → (E.next u).pc = u.pc + 4

theorem envLocal_of_regs {E : SysEnv} {foot : NoCompiler.State → Word → Prop}
    {regs : NoCompiler.State → List NoCompiler.Reg} (h : EnvRegs E foot regs) : EnvLocal E foot :=
  fun S u v ag hf => h.1 S (fun _ => true) u v ag hf (fun _ _ => rfl)

theorem agV_int {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {s t : RV64Mixed.State}
    (ag : AgV V Z s t) :
    MAgree V (fun _ => true) Z (RV64.Lower.view s.integer) (RV64.Lower.view t.integer) := by
  have ha := MAgree.aux ag
  have hp : s.integer.pc = t.integer.pc := agV_pc ag
  simp only [RV64MixedLower.view, RV64MixedLower.liftM, Prod.mk.injEq] at ha
  exact ⟨fun r h => MAgree.reg ag r h, fun f h => MAgree.flag ag f h, fun x h => MAgree.mem ag x h,
    hp, ha.1⟩

section
variable (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- **H-sysdead** (input contract): at a reached running `ecall`, the call reads no register
    that may differ there by the dead map. **No system call of the original program reads a
    caller-saved register the replaced function left dead.** Trivial at an `ecall` outside the
    dead map. -/
def SysDeadHyp (regs : NoCompiler.State → List NoCompiler.Reg) (K : DeadMap) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → live l → imgL.fetch l.integer.pc = some (.ordinary, 0x00000073) →
    ∀ r ∈ regs l.integer, vAt K l.integer.pc (some r) = true

variable {E imgL imgR P s0}

/-- **H-sys with dead registers** from register locality (environment assumption), H-sysmiss
    and H-sysdead, the dead map checked, no `ecall` in the region and the images fetching the
    same outside it. -/
theorem sysHypV_of_regs {foot : NoCompiler.State → Word → Prop}
    {regs : NoCompiler.State → List NoCompiler.Reg} {Z : Word → Prop} {D : Dom} {K : DeadMap}
    (hloc : EnvRegs E foot regs) (hmiss : SysMissHyp E imgL P s0 foot Z)
    (hsd : SysDeadHyp E imgL P s0 regs K) (hdead : deadOk imgL.fetch D K = true)
    (hno : ∀ pc, D.mem pc → noEcall imgL.fetch pc = true)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc) :
    SysHypV E imgL imgR P s0 Z K := by
  intro l r l' reach _ hf ag st
  rcases st with sm | ⟨_, hl, rfl⟩
  · exact absurd hf sm.notSyscall
  · have hD : ¬ D.mem l.integer.pc := fun hD => by
      have := hno _ hD
      simp [noEcall, hf] at this
    have hfp := (agV_parts ag).2.2.2
    refine ⟨{r with integer := E.next r.integer}, .inr ⟨?_, ?_, rfl⟩, ?_⟩
    · rw [← agV_pc ag, ← hfetch _ hD]; exact hf
    · rw [← (agV_parts ag).2.2.1]; exact hl
    · have h1 := hloc.1 Z _ _ _ (agV_int ag) (hmiss l reach hf hl) (hsd l reach hl hf)
      refine agV_mono ?_ (agV_of h1 hfp)
      intro x hx
      unfold vSt at hx
      split at hx
      · next hlv =>
        have hpc : (E.next l.integer).pc = l.integer.pc + 4 := hloc.2 _ hlv
        change vAt K (E.next l.integer).pc x = true at hx
        rw [hpc] at hx
        cases hk : K.lookup l.integer.pc with
        | none => rw [vAt_none hk]
        | some ks => exact vLe_sound ((deadOk_mem hdead hk).2.1 hf) x hx
      · cases hx

end

/-! ## H-exit from checks -/

/-- A step of the region at `pc` (`regionOk`, `ra` 4-aligned) keeps `ra` and goes to `ra` or to
    a static successor. -/
theorem region_step {E : SysEnv} {imgL : Image} {D : Dom} {e : Word} {l l' : RV64Mixed.State}
    (hr : regionOk imgL.fetch D e l.integer.pc = true) (hra4 : aligned (l.integer.reg Reg.ra) 4)
    (st : stepM E imgL l l') :
    l'.integer.reg Reg.ra = l.integer.reg Reg.ra ∧
      (l'.integer.pc = l.integer.reg Reg.ra ∨ ∃ raw op L, imgL.fetch l.integer.pc = some raw ∧
        decodeFetched raw = some op ∧ staticSuccs l.integer.pc raw.1 op = some L ∧
        l'.integer.pc ∈ L) := by
  unfold regionOk at hr
  rcases st with sm | ⟨f, _, _⟩
  · have hmem := fun {raw op L} f d hL => step_succ (raw := raw) (op := op) (L := L) sm f d hL
    obtain ⟨raw, op, f, d, _, run⟩ := step_inv sm
    rw [f] at hr
    obtain ⟨wd, w⟩ := raw
    cases wd with
    | compressed => simp at hr
    | ordinary =>
      simp only at hr
      rw [d] at hr
      cases op with
      | integer i =>
        simp only [Bool.and_eq_true] at hr
        obtain ⟨hk, _⟩ := hr
        have hm := fun {L} (hL : staticSuccs l.integer.pc _ _ = some L) => hmem (L := L) f d hL
        simp only [RV64Mixed.exec] at run
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp run
        have hkr : u.reg Reg.ra = l.integer.reg Reg.ra := execInteger_reg hu (keepsRS_rd hk).1
        refine ⟨hkr, ?_⟩
        cases hsc : staticSuccs l.integer.pc .ordinary (.integer i) with
        | some L => exact .inr ⟨_, _, L, f, d, hsc, hm hsc⟩
        | none =>
          cases i with
          | jalr rd rs off =>
            simp only [keepsRS, Bool.and_eq_true, beq_iff_eq] at hk
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
            refine .inl ?_
            show u.pc = _
            rw [(execInteger_jalr hu).1, ret_target hra4]
          | ecall => simp [keepsRS] at hk
          | _ => simp [staticSuccs, succI] at hsc
      | _ => simp at hr
  · rw [f] at hr; dsimp only at hr; rw [decode_ecall] at hr; simp [keepsRS] at hr

/-- The region word at `pc`: its static successors outside `D` are where the registers that agree
    are among `V0`. -/
def exitOk (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap)
    (V0 : RV64MixedLower.Reg → Bool) (pc : Word) : Bool :=
  match fetch pc with
  | some raw =>
    match decodeFetched raw with
    | some op =>
      match staticSuccs pc raw.1 op with
      | some L => L.all fun t => decide (D.mem t) || vLe (vAt K t) V0
      | none => true
    | none => true
  | none => true

/-- The return sites `pc + 4` of the call sites `S`: the registers that agree there are among
    `V0`. -/
def retOk (K : DeadMap) (V0 : RV64MixedLower.Reg → Bool) (S : List Word) : Bool :=
  S.all fun pc => vLe (vAt K (pc + 4)) V0

section
variable (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State)

/-- A running state in `D` has `ra` at a return site of `S`. -/
def RaInv (D : Dom) (S : List Word) (l : RV64Mixed.State) : Prop :=
  live l → D.mem l.integer.pc → l.integer.reg Reg.ra ∈ S.map (· + 4)

variable {E imgL P s0}

/-- **`ra` is a return site in the region**, by the invariant's induction (`entInv_reached`). -/
theorem raInv_reached {D : Dom} {e e' : Word} {S : List Word}
    (hcfi : CfiHyp E imgL P s0 D e)
    (hscan : ∀ pc, cfiOk imgL.fetch D e' pc = true) (he' : ¬ D.mem e')
    (hreg : ∀ pc, D.mem pc → (pc - e).toNat % 4 = 0 → regionOk imgL.fetch D e pc = true)
    (hcalls : ∀ pc ∈ S, callOk imgL.fetch D pc = true)
    (h0 : EntInv D e s0) (h0r : RaInv D S s0)
    (hcall : CallHyp E imgL P s0 D e S) (hsp : CallSpHyp E imgL P s0 S)
    {l : RV64Mixed.State} (reach : ReachedM E imgL P s0 l) : RaInv D S l := by
  refine steps_inv reach h0r fun l l' rl hl st J => ?_
  intro hl' hD'
  by_cases hD : D.mem l.integer.pc
  · obtain ⟨hal, _, hra4, _⟩ :=
      entInv_reached hcfi hscan he' hreg hcalls h0 hcall hsp rl hl.2 hD
    obtain ⟨hra', _⟩ := region_step (hreg _ hD hal) hra4 st
    rw [hra']; exact J hl.2 hD
  · have hpc : l'.integer.pc = e := hcfi.2 l l' rl hl hD st hl' hD'
    by_cases hdy : ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
        staticSuccs l.integer.pc raw.1 op = none
    · have hS := hcall l l' rl hl hD st hl' hpc hdy
      have hc := hcalls _ hS
      unfold callOk at hc
      rcases st with sm | ⟨f, _, _⟩
      · obtain ⟨raw, op, f, d, _, run⟩ := step_inv sm
        rw [f] at hc
        obtain ⟨wd, w⟩ := raw
        cases wd with
        | compressed => simp at hc
        | ordinary =>
          simp only at hc
          rw [d] at hc
          cases op with
          | integer i =>
            cases i with
            | jalr rd rs off =>
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
                decide_eq_false_iff_not] at hc
              obtain ⟨⟨rfl, _⟩, _⟩ := hc
              simp only [RV64Mixed.exec] at run
              obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp run
              have hra := (execInteger_jalr hu).2 (by decide)
              show u.reg Reg.ra ∈ S.map (· + 4)
              rw [hra]
              exact List.mem_map.mpr ⟨_, hS, rfl⟩
            | _ => simp at hc
          | _ => simp at hc
      · rw [f] at hc; dsimp only at hc; rw [decode_ecall] at hc; simp at hc
    · exfalso
      have hex : ∃ raw op, imgL.fetch l.integer.pc = some raw ∧ decodeFetched raw = some op ∧
          staticSuccs l.integer.pc raw.1 op ≠ none := by
        apply Classical.byContradiction; intro hn; apply hdy; intro raw op hf hd
        apply Classical.byContradiction; intro hne; exact hn ⟨raw, op, hf, hd, hne⟩
      obtain ⟨raw, op, hf, hd, hL⟩ := hex
      obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp hL
      rcases st with sm | ⟨f, _, _⟩
      · have hmem := step_succ sm hf hd hL
        have hc := hscan l.integer.pc
        simp only [cfiOk, hD, decide_false, Bool.false_or, hf, hd, hL, List.all_eq_true] at hc
        have := hc _ hmem
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at this
        rcases this with h | h
        · exact h hD'
        · exact he' (h ▸ hD')
      · rw [f] at hf; cases hf
        rw [decode_ecall] at hd; cases hd
        simp [staticSuccs, succI] at hL

/-- **H-exit from the checks**: the region's exits are its `ret` (to a return site of the call
    sites, `RaInv`) and its static successors outside it, both checked against `V0` (`retOk`,
    `exitOk` over the region's words). -/
theorem exitHyp_of_scan {D : Dom} {e e' : Word} {S : List Word} {K : DeadMap}
    {V0 : RV64MixedLower.Reg → Bool}
    (hcfi : CfiHyp E imgL P s0 D e)
    (hscan : ∀ pc, cfiOk imgL.fetch D e' pc = true) (he' : ¬ D.mem e')
    (hreg : ∀ pc, D.mem pc → (pc - e).toNat % 4 = 0 → regionOk imgL.fetch D e pc = true)
    (hcalls : ∀ pc ∈ S, callOk imgL.fetch D pc = true)
    (h0 : EntInv D e s0) (h0r : RaInv D S s0)
    (hcall : CallHyp E imgL P s0 D e S) (hsp : CallSpHyp E imgL P s0 S)
    (hexits : ∀ pc, D.mem pc → (pc - e).toNat % 4 = 0 → exitOk imgL.fetch D K V0 pc = true)
    (hret : retOk K V0 S = true) :
    ExitHyp E imgL P s0 D K V0 := by
  intro u l' ru hu hD st _ hnD
  obtain ⟨hal, _, hra4, _⟩ := entInv_reached hcfi hscan he' hreg hcalls h0 hcall hsp ru hu hD
  obtain ⟨_, hcase⟩ := region_step (hreg _ hD hal) hra4 st
  rcases hcase with hpc | ⟨raw, op, L, f, d, hL, hm⟩
  · rw [hpc]
    obtain ⟨pc, hs, hpe⟩ :=
      List.mem_map.mp (raInv_reached hcfi hscan he' hreg hcalls h0 h0r hcall hsp ru hu hD)
    rw [← hpe]
    exact List.all_eq_true.mp hret pc hs
  · have hx := hexits _ hD hal
    simp only [exitOk, f, d, hL, List.all_eq_true] at hx
    have := hx _ hm
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hnD

end

end NoCompiler.Rel.ReplaceMixed
