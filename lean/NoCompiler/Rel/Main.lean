import NoCompiler.Rel.Sound
import NoCompiler.Rel.Arith
import NoCompiler.Rel.LoweredSound
import NoCompiler.Generic.Rel.Invariant

/-!
# The relational theorems

* `checkWith_sound`: an accepted certificate proves `PartialEquiv` (Rel/Spec.lean).
* `equiv_of_meets`: with the unary guarantee of both functions (`VerifiedImg`, e.g. the
  `Meets` of their signatures from the type checker), every run of both terminates, both meet
  their specifications, and the results are observably equal.
-/
namespace NoCompiler.Rel

/-- The valuation of an entry state: `var r` is register `r`, `mvar 0` the memory. -/
def entryEnv (s : State) : Env := ⟨regN s, fun _ _ => 0, fun _ => s.mem, fun _ _ _ _ => 0⟩

/-- The certificate's entry facts, on the entry state. -/
def Cert.Pre (X : Cert) (s : State) : Prop := ∀ f ∈ X.pre, f.B (entryEnv s) = true

def Cert.obs (X : Cert) : Obs := ⟨X.outs, X.zone⟩

theorem entrySide_rep (s : State) (e : Word) (he : s.pc = e) (hx : s.exit = none) :
    (entrySide e).Rep (entryEnv s) s.trace s := by
  refine ⟨he, hx, rfl, ?_, rfl⟩
  intro r
  simp only [Side.get, entrySide]
  split
  · rename_i h0; have : r = 0 := Fin.ext h0; subst this; simp
  · simp [entryEnv, regN, r.isLt]

/-- No cut assumes unary facts. -/
def Cert.noUni (X : Cert) : Bool := X.cuts.all fun C => C.uniL.isEmpty && C.uniR.isEmpty

theorem Cert.uni_of_noUni {X : Cert} (h : X.noUni = true) (cL : Code) (DL : Dom) (cR : Code)
    (DR : Dom) (eR : Word) (s : State) : X.Uni cL DL cR DR eR s := by
  intro C hC
  have := List.all_eq_true.1 h C hC
  simp only [Bool.and_eq_true, List.isEmpty_iff] at this
  refine ⟨fun _ _ _ _ _ f hf => ?_, fun _ _ _ _ f hf => ?_⟩
  · rw [this.1] at hf; cases hf
  · rw [this.2] at hf; cases hf

theorem Tm.eval_varsBelow {k : Nat} {ρ ρ' : Env} (hw : ∀ i, i < k → ρ.w i = ρ'.w i)
    (hh : ρ.h = ρ'.h) (hm : ρ.m = ρ'.m) (hu : ρ.u = ρ'.u) :
    ∀ t : Tm, t.varsBelow k = true → t.eval ρ = t.eval ρ' := by
  intro t ht
  induction t with
  | var i => simp only [Tm.varsBelow, decide_eq_true_eq] at ht; simp [Tm.eval, hw i ht]
  | hv => simp [Tm.eval, hh]
  | mvar => simp [Tm.eval, hm]
  | lit | blit => rfl
  | uf => simp_all [Tm.varsBelow, Tm.eval, ← Tm.eval_W]
  | _ => simp_all [Tm.varsBelow, Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

/-! ## The right entry with a zone (`Cert.entryZone`) -/

/-- The right state of a zone check: the left entry state at `eR`, with any memory in the `z`
    bytes below `sp`. -/
structure ZoneEntry (z : Nat) (eR : Word) (s t : State) : Prop where
  pc : t.pc = eR
  regs : ∀ r, t.reg r = s.reg r
  trace : t.trace = s.trace
  exit : t.exit = s.exit
  mem : ∀ x, ¬ (Spec.stackRegion s z).mem x → t.mem x = s.mem x

theorem ZoneEntry.setPc (s : State) (eR : Word) (z : Nat) : ZoneEntry z eR s (s.setPc eR) :=
  ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩

/-- The valuation of a zone check: the entry registers of `s`, its memory, and the zone's
    words of `t`. -/
def zoneEnv (z : Nat) (s t : State) : Env :=
  ⟨fun i => if i < zoneVar then regN s i else
      BitVec.ofNat 64 (readLE t.mem (s.reg Reg.sp - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * (i - zoneVar))) 8),
   fun _ _ => 0, fun _ => s.mem, fun _ _ _ _ => 0⟩

theorem zoneMem_M {z : Nat} {ρ : Env} {s t : State} (hz : z < 2 ^ 64) (h8 : z % 8 = 0)
    (hsp : ρ.w 2 = s.reg Reg.sp) (hm : ρ.m 0 = s.mem)
    (hw : ∀ i, ρ.w (zoneVar + i) =
      BitVec.ofNat 64 (readLE t.mem (ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * i)) 8))
    (ht : ∀ x, ¬ (Spec.stackRegion s z).mem x → t.mem x = s.mem x) :
    (zoneMem z (.mvar 0)).M ρ = t.mem :=
  zoneMem_eq hz h8 hw (by simpa only [Tm.M_mvar, hm, hsp, Spec.stackRegion, Shared.Region.mem] using ht)

/-- The RV64 checker on Gen: entry sides `entrySide eL` and `X.rightEntryZ eR`, the return
    observations of the certificate, no further kept registers. -/
def checkWith (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  Gen.checkWithZoneChecks Lowered.isa dec (Gen.defaultChecks Lowered.isa dec [] X)
    (fun _ _ path => path) cL DL cR DR X (entrySide eL) eR Cut.uniFacts

/-! ### Events -/

theorem exec_trace {i : Instr} {s s' : State} (h : exec i s = some s') : s'.trace = s.trace := by
  cases i <;> simp only [exec, jumpTo] at h <;> (try split at h) <;> (try split at h) <;>
    (try split at h) <;> (first | cases h | (obtain rfl := Option.some.inj h)) <;> simp

/-- RV64 with the event trace fixed to `tr`. -/
def traceMach (tr : List Event) : Gen.Mach :=
  Generic.Rel.withInvariant Lowered.mach (fun u => u.trace = tr) (fun _ _ => Iff.rfl)

theorem traceSym (tr : List Event) : Gen.Sym (traceMach tr) Lowered.isa :=
  Generic.Rel.sym_withInvariant Lowered.sym _ (by
    intro c ld ρ σ s t p _ hrep hp _ _ hstep hres hinv
    cases hstep with
    | exec _ _ _ hx => exact (exec_trace hx).trans hinv
    | sys _ hi _ _ =>
      have hsp : s.pc = p := by have := hrep.1; rw [hp] at this; exact this
      rw [hsp] at hi
      simp only [Lowered.isa, Lowered.symL, hi, Lowered.stepL, Generic.Rel.represented] at hres)

/-! ### Machine states -/

theorem genRegN (tr : List Event) (u : State) (r : Nat) :
    Gen.regN (M := traceMach tr) u r = regN u r := by
  unfold Gen.regN
  by_cases h : r < 32
  · simp [h, traceMach, Generic.Rel.withInvariant, Lowered.mach]
  · simp [h, regN, traceMach, Generic.Rel.withInvariant, Lowered.mach]

/-- A represented state, in the RV64 representation (`x0` reads `.lit 0`). -/
theorem sideRep_of_rep {tr : List Event} {ρ : Env} {σ : Side} {u : State}
    (h : Gen.Rep (traceMach tr) 1 ρ σ u) : σ.Rep ρ tr u := by
  obtain ⟨pc, live, regs, _, mem, ⟨_, trace⟩⟩ := h
  refine ⟨pc, live, trace, fun r => ?_, mem⟩
  by_cases h0 : r.val = 0
  · have : r = 0 := Fin.ext h0
    subst this
    simp [Side.get, State.reg]
  · have := regs r.val r.isLt
    simp only [Side.get, h0, ↓reduceIte]
    simpa [traceMach, Generic.Rel.withInvariant, Lowered.mach, regN, Gen.get] using this

theorem run_gen {tr : List Event} {c : Code} {D : Dom} {s s' : State} (h : Run c D s s') :
    Core.Run ((traceMach tr).step c) ((traceMach tr).inD D) s s' := by
  induction h with
  | done hf => exact .done (not_inD_iff_final.mpr hf)
  | step hd hs _ ih =>
    obtain ⟨_, _, _, hlive⟩ := hs.instrOk
    exact .step ⟨hd, hlive⟩ hs ih

theorem steps_of_gen {tr : List Event} {c : Code} {D : Dom} {s s' : State}
    (h : Core.Steps ((traceMach tr).step c) ((traceMach tr).inD D) s s') : Steps c D s s' := by
  induction h with
  | refl => exact .refl _
  | step hd hs _ ih => exact .step hd.1 hs ih

/-! ### Soundness -/

/-- The cuts' unary facts hold where the certificate's `UniFrom` says. -/
theorem uniFacts_sound {X : Cert} {cL cR : Code} {DL DR : Dom} {s t : State}
    (uni : X.UniFrom cL DL cR DR s t) :
    ∀ C ∈ X.cuts, ∀ env u v,
      Gen.Ctx (M := traceMach s.trace) Lowered.isa env s DL DR X.entryMemR t.mem →
      Core.Steps ((traceMach s.trace).step cL) ((traceMach s.trace).inD DL) s u →
      Core.Steps ((traceMach s.trace).step cR) ((traceMach s.trace).inD DR) t v →
      Gen.Rep (traceMach s.trace) Lowered.isa.ra env (cutSide false C.pcLo C.regsL C.slotsL C.mem) u →
      Gen.Rep (traceMach s.trace) Lowered.isa.ra env
        (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory) v →
      (∀ r, env.h false r = Gen.regN (M := traceMach s.trace) u r) →
      (∀ r, env.h true r = Gen.regN (M := traceMach s.trace) v r) →
      ∀ f ∈ Cut.uniFacts C, f.B env = true := by
  intro C hC env u v ctx hsL hsR hrL hrR hhL hhR f hf
  have rL := sideRep_of_rep hrL
  have rR := sideRep_of_rep hrR
  have hwL : ∀ r, env.h false r = regN u r := fun r => (hhL r).trans (genRegN _ u r)
  have hwR : ∀ r, env.h true r = regN v r := fun r => (hhR r).trans (genRegN _ v r)
  have hw : ∀ i, i < 32 → env.w i = regN s i := fun i hi => by
    have := ctx.regs i hi
    simpa [traceMach, Generic.Rel.withInvariant, Lowered.mach] using this
  unfold Cut.uniFacts at hf
  obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
  rw [Tm.B, substHv_eval rL rR hwL hwR]
  rcases List.mem_append.1 hf0 with hf0 | hf0
  · cases hret : C.retL
    · rw [hret] at hf0
      simp only [Bool.false_eq_true, if_false, List.mem_filter] at hf0
      rw [uni_eval (side := false) (ρ' := uniEnv false s u) hw
        (fun r => by simp [uniEnv, hwL]) f0 hf0.2, ← Tm.B]
      refine (uni C hC).1 hret u (steps_of_gen hsL) ?_ rL.2.1 f0 hf0.1 hf0.2
      have := rL.1
      simp only [cutSide, Cut.pcLo, hret] at this
      exact this
    · rw [hret] at hf0; simp at hf0
  · simp only [List.mem_filter] at hf0
    rw [uni_eval (side := true) (ρ' := uniEnv true s v) hw
      (fun r => by simp [uniEnv, hwR]) f0 hf0.2, ← Tm.B]
    exact (uni C hC).2 v (steps_of_gen hsR) rR.1 rR.2.1 f0 hf0.1 hf0.2

/-- The core of `checkWithG_soundZ`, for any valuation of the entry. -/
theorem checkWith_sound_env {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert}
    (hck : Gen.checkWithChecks Lowered.isa dec (Gen.defaultChecks Lowered.isa dec [] X)
      (fun _ _ path => path) cL DL cR DR X (entrySide eL) (X.rightEntryZ eR) Cut.uniFacts = true)
    {s t l r : State} {ρ : Env} (hpc : s.pc = eL) (hent : RelEntry DL DR s)
    (uni : X.UniFrom cL DL cR DR s t) (zt : ZoneEntry X.entryZone eR s t)
    (hw : ∀ i, i < 32 → ρ.w i = regN s i) (hu : ρ.u = fun _ _ _ _ => 0) (hm0 : ρ.m 0 = s.mem)
    (hmR : (zoneMem X.entryZone (.mvar X.entryMemR)).M ρ = t.mem)
    (hentry : X.entryMemR ≠ 0 → ρ.m 0 = s.mem ∧ ρ.m X.entryMemR = t.mem)
    (pre : (factsPath X.pre).Holds ρ)
    (runL : Run cL DL s l) (runR : Run cR DR t r) : ObsFrom X.obs s l r t.mem := by
  let M := traceMach s.trace
  have hra : ρ.w 1 = s.reg Reg.ra := by rw [hw 1 (by omega)]; rfl
  have ctx : Gen.Ctx (M := M) Lowered.isa ρ s DL DR X.entryMemR t.mem :=
    { retL := by
        show ¬ DL.mem (ρ.w 1)
        rw [hra]; exact hent.retL
      retR := by
        show ¬ DR.mem (ρ.w 1)
        rw [hra]; exact hent.retR
      retOk := by
        show aligned (ρ.w 1) 4
        rw [hra]; exact hent.retAligned
      regs := hw
      uf := hu
      entryMemory := hentry }
  have left : Gen.Rep M Lowered.isa.ra ρ (entrySide eL) s :=
    ⟨hpc, hent.live, fun r hr => (hw r hr).symm, fun _ hk => absurd hk (Nat.not_lt_zero _),
      hm0.symm, trivial, rfl⟩
  have right : Gen.Rep M Lowered.isa.ra ρ (X.rightEntryZ eR) t := by
    refine ⟨zt.pc, by show t.exit = none; rw [zt.exit]; exact hent.live, fun i hi => ?_,
      fun _ hk => absurd hk (Nat.not_lt_zero _), hmR.symm, trivial, zt.trace⟩
    show regN t i = ρ.w i
    rw [hw i hi]
    simp only [regN, hi, ↓reduceDIte, zt.regs]
  have fin := Gen.checkWith_sound_withCutFacts (M := M) (I := Lowered.isa)
    (Observation := fun u v => Gen.FinalFrom (M := M) [] Lowered.isa X.outs X.zone s u v t.mem)
    (Inv := fun _ => True)
    (traceSym s.trace) hdec hck (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    ctx left right rfl rfl pre trivial
    (fun _ _ _ _ _ _ _ path checked ctx left right pcL pcR => by
      obtain ⟨pair, mem⟩ := Bool.and_eq_true_iff.mp checked
      exact Gen.final_obs (traceSym s.trace) hdec path rfl pair mem ctx left right pcL pcR)
    (uniFacts_sound uni) (run_gen runL) (run_gen runR)
  obtain ⟨pc, liveL, liveR, regs, mem, ⟨_, trL⟩, ⟨_, trR⟩⟩ := fin
  refine ⟨pc, ?_, trL.trans trR.symm, fun q hq => ?_, fun x hx => mem x hx⟩
  · exact liveL.trans liveR.symm
  · have := regs q (List.mem_append_left _ hq)
    simpa [M, traceMach, Generic.Rel.withInvariant, Lowered.mach, regN] using this

/-- The RV64 checker on Gen: entry sides `entrySide eL` and `X.rightEntryZ eR`, the return
    observations of the certificate, no further kept registers. -/
def checkWith (dec : Path → Tm → Option Bool) (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  Gen.checkWithZoneChecks Lowered.isa dec (Gen.defaultChecks Lowered.isa dec [] X)
    (fun _ _ path => path) cL DL cR DR X (entrySide eL) eR Cut.uniFacts

/-! ### Events -/

theorem exec_trace {i : Instr} {s s' : State} (h : exec i s = some s') : s'.trace = s.trace := by
  cases i <;> simp only [exec, jumpTo] at h <;> (try split at h) <;> (try split at h) <;>
    (try split at h) <;> (first | cases h | (obtain rfl := Option.some.inj h)) <;> simp

/-- RV64 with the event trace fixed to `tr`. -/
def traceMach (tr : List Event) : Gen.Mach :=
  Generic.Rel.withInvariant Lowered.mach (fun u => u.trace = tr) (fun _ _ => Iff.rfl)

theorem traceSym (tr : List Event) : Gen.Sym (traceMach tr) Lowered.isa :=
  Generic.Rel.sym_withInvariant Lowered.sym _ (by
    intro c ld ρ σ s t p _ hrep hp _ _ hstep hres hinv
    cases hstep with
    | exec _ _ _ hx => exact (exec_trace hx).trans hinv
    | sys _ hi _ _ =>
      have hsp : s.pc = p := by have := hrep.1; rw [hp] at this; exact this
      rw [hsp] at hi
      simp only [Lowered.isa, Lowered.symL, hi, Lowered.stepL, Generic.Rel.represented] at hres)

/-! ### Machine states -/

theorem genRegN (tr : List Event) (u : State) (r : Nat) :
    Gen.regN (M := traceMach tr) u r = regN u r := by
  unfold Gen.regN
  by_cases h : r < 32
  · simp [h, traceMach, Generic.Rel.withInvariant, Lowered.mach]
  · simp [h, regN, traceMach, Generic.Rel.withInvariant, Lowered.mach]

/-- A represented state, in the RV64 representation (`x0` reads `.lit 0`). -/
theorem sideRep_of_rep {tr : List Event} {ρ : Env} {σ : Side} {u : State}
    (h : Gen.Rep (traceMach tr) 1 ρ σ u) : σ.Rep ρ tr u := by
  obtain ⟨pc, live, regs, _, mem, ⟨_, trace⟩⟩ := h
  refine ⟨pc, live, trace, fun r => ?_, mem⟩
  by_cases h0 : r.val = 0
  · have : r = 0 := Fin.ext h0
    subst this
    simp [Side.get, State.reg]
  · have := regs r.val r.isLt
    simp only [Side.get, h0, ↓reduceIte]
    simpa [traceMach, Generic.Rel.withInvariant, Lowered.mach, regN, Gen.get] using this

theorem run_gen {tr : List Event} {c : Code} {D : Dom} {s s' : State} (h : Run c D s s') :
    Core.Run ((traceMach tr).step c) ((traceMach tr).inD D) s s' := by
  induction h with
  | done hf => exact .done (not_inD_iff_final.mpr hf)
  | step hd hs _ ih =>
    obtain ⟨_, _, _, hlive⟩ := hs.instrOk
    exact .step ⟨hd, hlive⟩ hs ih

theorem steps_of_gen {tr : List Event} {c : Code} {D : Dom} {s s' : State}
    (h : Core.Steps ((traceMach tr).step c) ((traceMach tr).inD D) s s') : Steps c D s s' := by
  induction h with
  | refl => exact .refl _
  | step hd hs _ ih => exact .step hd.1 hs ih

/-! ### Soundness -/

/-- The cuts' unary facts hold where the certificate's `UniFrom` says. -/
theorem uniFacts_sound {X : Cert} {cL cR : Code} {DL DR : Dom} {s t : State}
    (uni : X.UniFrom cL DL cR DR s t) :
    ∀ C ∈ X.cuts, ∀ env u v,
      Gen.Ctx (M := traceMach s.trace) Lowered.isa env s DL DR X.entryMemR t.mem →
      Core.Steps ((traceMach s.trace).step cL) ((traceMach s.trace).inD DL) s u →
      Core.Steps ((traceMach s.trace).step cR) ((traceMach s.trace).inD DR) t v →
      Gen.Rep (traceMach s.trace) Lowered.isa.ra env (cutSide false C.pcLo C.regsL C.slotsL C.mem) u →
      Gen.Rep (traceMach s.trace) Lowered.isa.ra env
        (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory) v →
      (∀ r, env.h false r = Gen.regN (M := traceMach s.trace) u r) →
      (∀ r, env.h true r = Gen.regN (M := traceMach s.trace) v r) →
      ∀ f ∈ Cut.uniFacts C, f.B env = true := by
  intro C hC env u v ctx hsL hsR hrL hrR hhL hhR f hf
  have rL := sideRep_of_rep hrL
  have rR := sideRep_of_rep hrR
  have hwL : ∀ r, env.h false r = regN u r := fun r => (hhL r).trans (genRegN _ u r)
  have hwR : ∀ r, env.h true r = regN v r := fun r => (hhR r).trans (genRegN _ v r)
  have hw : ∀ i, i < 32 → env.w i = regN s i := fun i hi => by
    have := ctx.regs i hi
    simpa [traceMach, Generic.Rel.withInvariant, Lowered.mach] using this
  unfold Cut.uniFacts at hf
  obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
  rw [Tm.B, substHv_eval rL rR hwL hwR]
  rcases List.mem_append.1 hf0 with hf0 | hf0
  · cases hret : C.retL
    · rw [hret] at hf0
      simp only [Bool.false_eq_true, if_false, List.mem_filter] at hf0
      rw [uni_eval (side := false) (ρ' := uniEnv false s u) hw
        (fun r => by simp [uniEnv, hwL]) f0 hf0.2, ← Tm.B]
      refine (uni C hC).1 hret u (steps_of_gen hsL) ?_ rL.2.1 f0 hf0.1 hf0.2
      have := rL.1
      simp only [cutSide, Cut.pcLo, hret] at this
      exact this
    · rw [hret] at hf0; simp at hf0
  · simp only [List.mem_filter] at hf0
    rw [uni_eval (side := true) (ρ' := uniEnv true s v) hw
      (fun r => by simp [uniEnv, hwR]) f0 hf0.2, ← Tm.B]
    exact (uni C hC).2 v (steps_of_gen hsR) rR.1 rR.2.1 f0 hf0.1 hf0.2

/-- The core of `checkWithG_soundZ`, for any valuation of the entry. -/
theorem checkWith_sound_env {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert}
    (hck : Gen.checkWithChecks Lowered.isa dec (Gen.defaultChecks Lowered.isa dec [] X)
      (fun _ _ path => path) cL DL cR DR X (entrySide eL) (X.rightEntryZ eR) Cut.uniFacts = true)
    {s t l r : State} {ρ : Env} (hpc : s.pc = eL) (hent : RelEntry DL DR s)
    (uni : X.UniFrom cL DL cR DR s t) (zt : ZoneEntry X.entryZone eR s t)
    (hw : ∀ i, i < 32 → ρ.w i = regN s i) (hu : ρ.u = fun _ _ _ _ => 0) (hm0 : ρ.m 0 = s.mem)
    (hmR : (zoneMem X.entryZone (.mvar X.entryMemR)).M ρ = t.mem)
    (hentry : X.entryMemR ≠ 0 → ρ.m 0 = s.mem ∧ ρ.m X.entryMemR = t.mem)
    (pre : (factsPath X.pre).Holds ρ)
    (runL : Run cL DL s l) (runR : Run cR DR t r) : ObsFrom X.obs s l r t.mem := by
  let M := traceMach s.trace
  have hra : ρ.w 1 = s.reg Reg.ra := by rw [hw 1 (by omega)]; rfl
  have ctx : Gen.Ctx (M := M) Lowered.isa ρ s DL DR X.entryMemR t.mem :=
    { retL := by
        show ¬ DL.mem (ρ.w 1)
        rw [hra]; exact hent.retL
      retR := by
        show ¬ DR.mem (ρ.w 1)
        rw [hra]; exact hent.retR
      retOk := by
        show aligned (ρ.w 1) 4
        rw [hra]; exact hent.retAligned
      regs := hw
      uf := hu
      entryMemory := hentry }
  have left : Gen.Rep M Lowered.isa.ra ρ (entrySide eL) s :=
    ⟨hpc, hent.live, fun r hr => (hw r hr).symm, fun _ hk => absurd hk (Nat.not_lt_zero _),
      hm0.symm, trivial, rfl⟩
  have right : Gen.Rep M Lowered.isa.ra ρ (X.rightEntryZ eR) t := by
    refine ⟨zt.pc, by show t.exit = none; rw [zt.exit]; exact hent.live, fun i hi => ?_,
      fun _ hk => absurd hk (Nat.not_lt_zero _), hmR.symm, trivial, zt.trace⟩
    show regN t i = ρ.w i
    rw [hw i hi]
    simp only [regN, hi, ↓reduceDIte, zt.regs]
  have fin := Gen.checkWith_sound_withCutFacts (M := M) (I := Lowered.isa)
    (Observation := fun u v => Gen.FinalFrom (M := M) [] Lowered.isa X.outs X.zone s u v t.mem)
    (Inv := fun _ => True)
    (traceSym s.trace) hdec hck (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    ctx left right rfl rfl pre trivial
    (fun _ _ _ _ _ _ _ path checked ctx left right pcL pcR => by
      obtain ⟨pair, mem⟩ := Bool.and_eq_true_iff.mp checked
      exact Gen.final_obs (traceSym s.trace) hdec path rfl pair mem ctx left right pcL pcR)
    (uniFacts_sound uni) (run_gen runL) (run_gen runR)
  obtain ⟨pc, liveL, liveR, regs, mem, ⟨_, trL⟩, ⟨_, trR⟩⟩ := fin
  refine ⟨pc, ?_, trL.trans trR.symm, fun q hq => ?_, fun x hx => mem x hx⟩
  · exact liveL.trans liveR.symm
  · have := regs q (List.mem_append_left _ hq)
    simpa [M, traceMach, Generic.Rel.withInvariant, Lowered.mach, regN] using this

/-- **Soundness with a zone.** An accepted certificate: from a left entry state `s` and a right
    one `t` that differs from it only in the `X.entryZone` bytes below `sp`, two finished runs end
    at the same place with the same events and results, and with the same memory outside the
    certificate's zone wherever the two entry memories agree. -/
theorem checkWith_soundZ {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} (hck : checkWith dec cL DL eL cR DR eR X = true)
    {s t l r : State} (hpc : s.pc = eL) (hent : RelEntry DL DR s) (hpre : X.Pre s)
    (uni : X.UniFrom cL DL cR DR s t) (zt : ZoneEntry X.entryZone eR s t)
    (runL : Run cL DL s l) (runR : Run cR DR t r) : ObsFrom X.obs s l r t.mem := by
  unfold checkWith Gen.checkWithZoneChecks at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨hz, -⟩, hck⟩ := hck
  by_cases z0 : X.entryZone = 0
  · -- no zone: the memories are equal, the entry valuation
    have tm : t.mem = s.mem := funext fun x => zt.mem x (by
      simp [Spec.stackRegion, Shared.Region.mem, z0])
    have hm : (zoneMem X.entryZone (.mvar X.entryMemR)).M (entryEnv s) = t.mem := by
      rw [z0, tm]; rfl
    exact checkWith_sound_env hdec hck hpc hent uni zt (fun _ _ => rfl) rfl rfl hm
      (fun _ => ⟨rfl, tm.symm⟩) (factsPath_holds hpre) runL runR
  · have z0b : (X.entryZone == 0) = false := by simpa using z0
    unfold Cert.zoneOk at hz
    rw [z0b, Bool.false_or] at hz
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hz
    obtain ⟨⟨⟨hK, h8⟩, hlt⟩, hvars⟩ := hz
    have h8' : X.entryZone % 8 = 0 := by simpa using h8
    let ρ := zoneEnv X.entryZone s t
    have hw32 : ∀ i, i < 32 → ρ.w i = regN s i := fun i hi => by
      show (if i < zoneVar then regN s i else _) = _
      rw [if_pos (by unfold zoneVar; omega)]
    have hm : (zoneMem X.entryZone (.mvar X.entryMemR)).M ρ = t.mem := by
      rw [hK]
      refine zoneMem_M hlt h8' (hw32 2 (by omega)) rfl (fun i => ?_) zt.mem
      rw [hw32 2 (by omega)]
      show (if zoneVar + i < zoneVar then regN s (zoneVar + i) else BitVec.ofNat 64 (readLE t.mem
        (s.reg Reg.sp - BitVec.ofNat 64 X.entryZone + BitVec.ofNat 64 (8 * (zoneVar + i - zoneVar))) 8)) = _
      rw [if_neg (by omega), Nat.add_sub_cancel_left]; rfl
    have pre : (factsPath X.pre).Holds ρ := factsPath_holds fun f hf => by
      have e := Tm.eval_varsBelow (k := zoneVar) (ρ := ρ) (ρ' := entryEnv s) (fun i hi => by
          show (if i < zoneVar then regN s i else _) = regN s i; rw [if_pos hi]) rfl rfl rfl f (hvars f hf)
      have := hpre f hf
      rw [Tm.B] at this ⊢; rw [e]; exact this
    exact checkWith_sound_env hdec hck hpc hent uni zt hw32 rfl rfl hm (fun h => absurd hK h)
      pre runL runR

/-- An accepted certificate proves partial equivalence on the entry states where its entry
    facts hold and its cuts' unary facts hold of every reachable state at them. -/
theorem checkWith_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} (hck : checkWith dec cL DL eL cR DR eR X = true) :
    PartialEquiv cL DL eL cR DR eR (fun s => X.Pre s ∧ X.Uni cL DL cR DR eR s) X.obs := by
  intro s sL sR hpc hent ⟨hpre, hU⟩ hrL hrR
  obtain ⟨pc, exited, trace, regs, mem⟩ :=
    checkWith_soundZ hdec hck hpc hent hpre hU (ZoneEntry.setPc s eR _) hrL hrR
  exact ⟨pc, exited, trace, regs, fun x hx => mem x hx rfl⟩

/-- The checker, with conditions decided by the path and by Presburger arithmetic. -/
def check (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  checkWith (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X

theorem check_soundU {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : check cL DL eL cR DR eR X = true) :
    PartialEquiv cL DL eL cR DR eR (fun s => X.Pre s ∧ X.Uni cL DL cR DR eR s) X.obs :=
  checkWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

/-- The checker with the table's entries checked apart (`TableOk`): the kernel's proof of the
    check only looks them up. -/
def checkV (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  checkWith (decArithWith (refutesV X.table)) cL DL eL cR DR eR X

theorem checkV_soundU {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : checkV cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    PartialEquiv cL DL eL cR DR eR (fun s => X.Pre s ∧ X.Uni cL DL cR DR eR s) X.obs :=
  checkWith_sound (decArithWith_sound (refutesV_sound ht)) h

/-- `checkV_soundU` from a right entry state that differs in the certificate's entry zone. -/
theorem checkV_soundZ {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : checkV cL DL eL cR DR eR X = true) (ht : TableOk X.table) {s t l r : State}
    (hpc : s.pc = eL) (hent : RelEntry DL DR s) (hpre : X.Pre s) (uni : X.UniFrom cL DL cR DR s t)
    (zt : ZoneEntry X.entryZone eR s t) (runL : Run cL DL s l) (runR : Run cR DR t r) :
    ObsFrom X.obs s l r t.mem :=
  checkWith_soundZ (decArithWith_sound (refutesV_sound ht)) h hpc hent hpre uni zt runL runR

theorem PartialEquiv.noUni {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : PartialEquiv cL DL eL cR DR eR (fun s => X.Pre s ∧ X.Uni cL DL cR DR eR s) X.obs)
    (hu : X.noUni = true) : PartialEquiv cL DL eL cR DR eR X.Pre X.obs :=
  fun s sL sR hpc hent hpre => h s sL sR hpc hent ⟨hpre, Cert.uni_of_noUni hu cL DL cR DR eR s⟩

/-- A certificate without unary facts: the entry facts are the whole precondition. -/
theorem check_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : check cL DL eL cR DR eR X = true) (hu : X.noUni = true := by decide) :
    PartialEquiv cL DL eL cR DR eR X.Pre X.obs := fun s sL sR hpc hent hpre =>
  check_soundU h s sL sR hpc hent ⟨hpre, Cert.uni_of_noUni hu cL DL cR DR eR s⟩

/-! ## With the unary guarantees -/

theorem Exec.run_exists {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State}
    (h : Exec c P D Q s) : ∃ s', Run c D s s' ∧ Q s' := by
  unfold Exec at h
  induction h with
  | done hq => exact ⟨_, .done hq.1, hq.2⟩
  | step hd hex _ ih =>
    obtain ⟨s₁, h₁⟩ := hex
    obtain ⟨s', hr, hq⟩ := ih s₁ h₁
    exact ⟨s', .step hd (h₁.mono (Shared.Perm.le_top _)) hr, hq⟩

theorem Exec.run_all {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State}
    (h : Exec c P D Q s) : ∀ s', Run c D s s' → Q s' := by
  unfold Exec at h
  induction h with
  | done hq =>
    intro s' hr
    cases hr with
    | done _ => exact hq.2
    | step hd hs _ =>
      rcases hq.1 with hf | hf
      · exact absurd hd hf
      · obtain ⟨_, _, _, he⟩ := hs.instrOk; exact absurd he hf
  | step _ hex _ ih =>
    intro s' hr
    cases hr with
    | done hf =>
      obtain ⟨s₁, h₁⟩ := hex
      obtain ⟨_, _, _, he⟩ := h₁.instrOk
      rcases hf with hf | hf
      · contradiction
      · exact absurd he hf
    | step _ hs hr' =>
      obtain ⟨s₁, h₁⟩ := hex
      exact ih _ (h₁.restrict hs) _ hr'

/-- **Total equivalence.** Two verified functions (each meets its specification: it terminates,
    stays safe, returns as specified), partially equivalent by the relational checker: from a
    state that enters both, both runs finish, meet their specifications, and every pair of
    finished runs is observably equal. -/
theorem equiv_of_meets {α β : Type} {cL cR : Code} {DL DR : Dom} {eL eR : Word}
    {spL : Spec α} {spR : Spec β} {pre : State → Prop} {o : Obs}
    (hL : VerifiedImg cL DL eL spL) (hR : VerifiedImg cR DR eR spR)
    (hpe : PartialEquiv cL DL eL cR DR eR pre o)
    (s : State) (a : α) (b : β) (heL : Entry DL eL s) (hpL : spL.pre a s)
    (heR : Entry DR eR (s.setPc eR)) (hpR : spR.pre b (s.setPc eR)) (hpre : pre s) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run cL DL s sL → spL.Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPc eR) sR → spR.Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPc eR) sR → o.Eq s sL sR) := by
  have eL := hL a s heL hpL
  have eR := hR b _ heR hpR
  obtain ⟨sL, hsL, _⟩ := Exec.run_exists eL
  obtain ⟨sR, hsR, _⟩ := Exec.run_exists eR
  have hent : RelEntry DL DR s := ⟨heL.live, heL.ret, by simpa using heR.ret, heL.retAligned⟩
  exact ⟨⟨sL, sR, hsL, hsR⟩, Exec.run_all eL, Exec.run_all eR,
    fun _ _ h1 h2 => hpe s _ _ heL.pc hent hpre h1 h2⟩

end NoCompiler.Rel
