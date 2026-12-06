import NoCompiler.Rel.Sound
import NoCompiler.Rel.Arith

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

/-- Check separately represented starts with the existing segment
checker and the explicit entry-memory bindings. -/
theorem checkWith_sound_with {Inv : Env → Prop} {checks : SegmentChecks} {Observation : State → State → Prop} {extend : Side → Side → Path → Path} {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {X : Cert} {initialL initialR : Side}
    (hck : checkWithChecks dec checks extend cL DL cR DR X initialL initialR = true)
    (extendSound : ∀ (ρ : Env) (a b : Side) (path : Path), Inv ρ → path.Holds ρ →
      (extend a b path).Holds ρ)
    (preserve : ∀ (C : Cut) (cr : List (Nat × Tm)) (a b : Side) (path : Path) (ρ : Env) (uL uR : State),
      C ∈ X.cuts → Inv ρ → path.Holds ρ →
      checkCut dec C cr a b path = true → checks.cut C cr a b path = true →
      Inv ((ρ.cutUsing (C.pin cr a b) (C.memories a b)).start uL uR))
    {s t l r : State} {ρ : Env} (ctx : Ctx ρ s DL DR X.entryMemR t.mem)
    (left : initialL.Rep ρ s.trace s) (right : initialR.Rep ρ s.trace t)
    (leftPc : initialL.pc.isSome) (rightPc : initialR.pc.isSome)
    (pre : (factsPath X.pre).Holds ρ) (invariant : Inv ρ) (uni : X.UniFrom cL DL cR DR s t)
    (observe : ∀ (env : Env) (a b : Side) (path : Path) (u v : State),
      Inv env → path.Holds env → checks.final a b path = true →
      Ctx env s DL DR X.entryMemR t.mem →
      a.Rep env s.trace u → b.Rep env s.trace v → a.pc = none → b.pc = none → Observation u v)
    (runL : Run cL DL s l) (runR : Run cR DR t r) :
    Observation l r := by
  obtain ⟨nL, stepsL⟩ := runL.toN
  obtain ⟨nR, stepsR⟩ := runR.toN
  have segment : checkSegWith dec checks extend X cL DL cR DR true true [] initialL initialR
      (factsPath X.pre) = true := by
    unfold checkWithChecks at hck
    simp only [Bool.and_eq_true] at hck
    exact hck.1.2
  exact seg_sound_with hdec extendSound hck preserve s t l r uni observe (nL + nR) true true [] initialL initialR
    (factsPath X.pre) ρ s t nL nR rfl rfl segment (fun _ => leftPc) (fun _ => rightPc)
    ctx left right pre invariant stepsL stepsR (.refl _) (.refl _)

theorem checkWith_sound_using {Inv : Env → Prop} {extend : Side → Side → Path → Path} {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {X : Cert} {initialL initialR : Side}
    (hck : checkWithUsing dec extend cL DL cR DR X initialL initialR = true)
    (extendSound : ∀ (ρ : Env) (a b : Side) (path : Path), Inv ρ → path.Holds ρ →
      (extend a b path).Holds ρ)
    (preserve : ∀ (C : Cut) (cr : List (Nat × Tm)) (a b : Side) (path : Path) (ρ : Env) (uL uR : State),
      C ∈ X.cuts → Inv ρ → path.Holds ρ →
      checkCut dec C cr a b path = true →
      Inv ((ρ.cutUsing (C.pin cr a b) (C.memories a b)).start uL uR))
    {s t l r : State} {ρ : Env} (ctx : Ctx ρ s DL DR X.entryMemR t.mem)
    (left : initialL.Rep ρ s.trace s) (right : initialR.Rep ρ s.trace t)
    (leftPc : initialL.pc.isSome) (rightPc : initialR.pc.isSome)
    (pre : (factsPath X.pre).Holds ρ) (invariant : Inv ρ) (uni : X.UniFrom cL DL cR DR s t)
    (runL : Run cL DL s l) (runR : Run cR DR t r) :
    ObsFrom X.obs s l r t.mem :=
  checkWith_sound_with (checks := defaultChecks dec X) hdec hck extendSound
    (fun C cr a b p env u v member inv path cut _ => preserve C cr a b p env u v member inv path cut)
    ctx left right leftPc rightPc pre invariant uni
    (fun _ _ _ _ _ _ _ path checked ctx left right pcL pcR =>
      final_obs hdec path (Bool.and_eq_true_iff.mp checked).1
        (Bool.and_eq_true_iff.mp checked).2 ctx left right pcL pcR)
    runL runR

theorem checkWith_sound_fromEntries {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {X : Cert} {initialL initialR : Side}
    (hck : checkWithFrom dec cL DL cR DR X initialL initialR = true)
    {s t l r : State} {ρ : Env} (ctx : Ctx ρ s DL DR X.entryMemR t.mem)
    (left : initialL.Rep ρ s.trace s) (right : initialR.Rep ρ s.trace t)
    (leftPc : initialL.pc.isSome) (rightPc : initialR.pc.isSome)
    (pre : (factsPath X.pre).Holds ρ) (uni : X.UniFrom cL DL cR DR s t)
    (runL : Run cL DL s l) (runR : Run cR DR t r) :
    ObsFrom X.obs s l r t.mem :=
  checkWith_sound_using (Inv := fun _ => True) hdec hck
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    ctx left right leftPc rightPc pre trivial uni runL runR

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

/-- Storing the bytes read from `t` puts `t`'s bytes back. -/
theorem writeLE_readLE (m t : Word → Byte) :
    ∀ (n : Nat) (a x : Word), n < 2 ^ 64 → (x - a).toNat < n → writeLE m a (readLE t a n) n x = t x
  | 0, _, _, _, h => by simp at h
  | n + 1, a, x, hn, h => by
    simp only [writeLE]
    by_cases e : x = a
    · subst e
      simp only [if_true, readLE]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      have := (t x).isLt
      have : ((t x).toNat + 256 * readLE t (x + 1) n) % 2 ^ 8 = (t x).toNat := by omega
      exact this
    · simp only [e, if_false]
      have hd : readLE t a (n + 1) / 256 = readLE t (a + 1) n := by
        show ((t a).toNat + 256 * readLE t (a + 1) n) / 256 = _; have := (t a).isLt
        have : (t a).toNat < 256 := this
        omega
      rw [hd]
      exact writeLE_readLE m t n (a + 1) x (by omega) (by
        have : (x - a).toNat ≠ 0 := fun h0 => e (by bv_omega)
        rw [sub_succ_toNat x a e]; omega)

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

theorem zoneMemN_M {z : Nat} {base : Tm} {ρ : Env} {tm : Word → Byte} (hz : z < 2 ^ 64)
    (hw : ∀ i, ρ.w (zoneVar + i) =
      BitVec.ofNat 64 (readLE tm (ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * i)) 8)) :
    ∀ n, 8 * n ≤ z → ∀ x, (zoneMemN z base n).M ρ x =
      if (x - (ρ.w 2 - BitVec.ofNat 64 z)).toNat < 8 * n then tm x else base.M ρ x
  | 0, _, x => by simp [zoneMemN]
  | n + 1, hn, x => by
    have ih := zoneMemN_M (base := base) hz hw n (by omega) x
    have ha : (zoneAddr z n).W ρ = ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * n) := by
      unfold zoneAddr; rw [Tm.W, nf_eval]; simp only [Tm.eval_W, Tm.W_rop, evalR, Tm.W_var, Tm.W_lit]
      bv_omega
    have hv : ((Tm.var (zoneVar + n)).W ρ).toNat =
        readLE tm (ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * n)) 8 := by
      rw [Tm.W_var, hw, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Shared.readLE_lt _ _ 8)
    simp only [zoneMemN, Tm.M_st, ha, hv]
    generalize hlo : ρ.w 2 - BitVec.ofNat 64 z = lo at *
    by_cases hx : (x - (lo + BitVec.ofNat 64 (8 * n))).toNat < 8
    · rw [writeLE_readLE _ _ 8 _ _ (by omega) hx]
      have : (x - lo).toNat < 8 * (n + 1) := by bv_omega
      rw [if_pos this]
    · rw [writeLE_other _ _ _ _ _ (by omega), ih]
      have e : (x - lo).toNat < 8 * (n + 1) ↔ (x - lo).toNat < 8 * n := by bv_omega
      simp only [e]

theorem zoneMem_M {z : Nat} {ρ : Env} {s t : State} (hz : z < 2 ^ 64) (h8 : z % 8 = 0)
    (hsp : ρ.w 2 = s.reg Reg.sp) (hm : ρ.m 0 = s.mem)
    (hw : ∀ i, ρ.w (zoneVar + i) =
      BitVec.ofNat 64 (readLE t.mem (ρ.w 2 - BitVec.ofNat 64 z + BitVec.ofNat 64 (8 * i)) 8))
    (ht : ∀ x, ¬ (Spec.stackRegion s z).mem x → t.mem x = s.mem x) :
    (zoneMem z (.mvar 0)).M ρ = t.mem := by
  funext x
  unfold zoneMem
  rw [zoneMemN_M hz hw (z / 8) (by omega) x, Tm.M_mvar, hm]
  split
  · rfl
  · rename_i hx
    refine (ht x ?_).symm
    simp only [Spec.stackRegion, Shared.Region.mem, ← hsp]
    omega

theorem entrySide_get_W {ρ : Env} {s : State} (e : Word) (hw : ∀ i, i < 32 → ρ.w i = regN s i)
    (r : Reg) : ((entrySide e).get r).W ρ = s.reg r := by
  simp only [Side.get, entrySide]
  split
  · rename_i h0; have : r = 0 := Fin.ext h0; subst this; simp [State.reg]
  · simp [hw r.val r.isLt, regN, r.isLt]

/-- **Soundness with a zone.** An accepted certificate: from a left entry state `s` and a right
    one `t` that differs from it only in the `X.entryZone` bytes below `sp`, two finished runs end
    at the same place with the same events and results, and with the same memory outside the
    certificate's zone wherever the two entry memories agree. -/
theorem checkWith_soundZ {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} (hck : checkWith dec cL DL eL cR DR eR X = true)
    {s t l r : State} (hpc : s.pc = eL) (hent : RelEntry DL DR s) (hpre : X.Pre s)
    (uni : X.UniFrom cL DL cR DR s t) (zt : ZoneEntry X.entryZone eR s t)
    (runL : Run cL DL s l) (runR : Run cR DR t r) : ObsFrom X.obs s l r t.mem := by
  unfold checkWith at hck
  obtain ⟨hz, hck⟩ := Bool.and_eq_true_iff.1 hck
  have hR0 (ρ : Env) (hw : ∀ i, i < 32 → ρ.w i = regN s i)
      (hm : (zoneMem X.entryZone (.mvar X.entryMemR)).M ρ = t.mem) :
      (X.rightEntryZ eR).Rep ρ s.trace t :=
    ⟨zt.pc, by rw [zt.exit]; exact hent.live, zt.trace,
      fun q => by rw [zt.regs]; exact (entrySide_get_W eR hw q).symm, hm.symm⟩
  have hL0 (ρ : Env) (hw : ∀ i, i < 32 → ρ.w i = regN s i) (hm : ρ.m 0 = s.mem) :
      (entrySide eL).Rep ρ s.trace s :=
    ⟨hpc, hent.live, rfl, fun q => (entrySide_get_W eL hw q).symm, hm.symm⟩
  by_cases z0 : X.entryZone = 0
  · -- no zone: the memories are equal, the entry valuation
    have tm : t.mem = s.mem := funext fun x => zt.mem x (by
      simp [Spec.stackRegion, Shared.Region.mem, z0])
    have hctx : Ctx (entryEnv s) s DL DR X.entryMemR t.mem :=
      ⟨by simp [entryEnv, regN], by simp [entryEnv, regN], by simpa [entryEnv, regN] using hent.retL,
        by simpa [entryEnv, regN] using hent.retR, by simpa [entryEnv, regN] using hent.retAligned,
        fun _ _ => rfl, fun _ => ⟨rfl, tm.symm⟩⟩
    have hm : (zoneMem X.entryZone (.mvar X.entryMemR)).M (entryEnv s) = t.mem := by
      rw [z0, tm]; rfl
    exact checkWith_sound_fromEntries hdec hck hctx (hL0 _ (fun _ _ => rfl) rfl)
      (hR0 _ (fun _ _ => rfl) hm) rfl rfl (factsPath_holds hpre) uni runL runR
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
    have hctx : Ctx ρ s DL DR X.entryMemR t.mem :=
      ⟨hw32 1 (by omega), hw32 2 (by omega), by rw [hw32 1 (by omega)]; exact hent.retL,
        by rw [hw32 1 (by omega)]; exact hent.retR, by rw [hw32 1 (by omega)]; exact hent.retAligned,
        hw32, fun h => absurd hK h⟩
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
    exact checkWith_sound_fromEntries hdec hck hctx (hL0 _ hw32 rfl) (hR0 _ hw32 hm) rfl rfl pre
      uni runL runR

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

theorem check_sound_fromEntries {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (checked : check cL DL eL cR DR eR X = true)
    {s t l r : State} {ρ : Env} (ctx : Ctx ρ s DL DR X.entryMemR t.mem)
    (left : (entrySide eL).Rep ρ s.trace s) (right : (X.rightEntryZ eR).Rep ρ s.trace t)
    (pre : (factsPath X.pre).Holds ρ) (uni : X.UniFrom cL DL cR DR s t)
    (runL : Run cL DL s l) (runR : Run cR DR t r) :
    ObsFrom X.obs s l r t.mem :=
  checkWith_sound_fromEntries (decArithWith_sound (refutesT_sound X.table X.search))
    (Bool.and_eq_true_iff.1 checked).2 ctx left right rfl rfl pre uni runL runR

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
