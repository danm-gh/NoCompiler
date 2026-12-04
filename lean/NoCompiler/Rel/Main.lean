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

/-- An accepted certificate proves partial equivalence on the entry states where its entry
    facts hold and its cuts' unary facts hold of every reachable state at them. -/
theorem checkWith_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert} (hck : checkWith dec cL DL eL cR DR eR X = true) :
    PartialEquiv cL DL eL cR DR eR (fun s => X.Pre s ∧ X.Uni cL DL cR DR eR s) X.obs := by
  intro s sL sR hpc hent ⟨hpre, hU⟩ hrL hrR
  have hctx : Ctx (entryEnv s) s DL DR X.entryMemR (s.setPc eR).mem :=
    ⟨by simp [entryEnv, regN], by simp [entryEnv, regN], by simpa [entryEnv, regN] using hent.retL,
      by simpa [entryEnv, regN] using hent.retR, by simpa [entryEnv, regN] using hent.retAligned,
      fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  have hR : (X.rightEntry eR).Rep (entryEnv s) s.trace (s.setPc eR) := by
    have e : entryEnv (s.setPc eR) = entryEnv s := rfl
    have := entrySide_rep (s.setPc eR) eR rfl hent.live
    rw [e] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, rfl⟩
  obtain ⟨pc, exited, trace, regs, mem⟩ :=
    checkWith_sound_fromEntries hdec hck hctx (entrySide_rep s eL hpc hent.live) hR
      rfl rfl (factsPath_holds hpre) hU hrL hrR
  exact ⟨pc, exited, trace, regs, fun x hx => mem x hx rfl⟩


/-- The checker, with conditions decided by the path and by Presburger arithmetic. -/
def check (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  checkWith (decArithWith (refutesT X.table X.search)) cL DL eL cR DR eR X

theorem check_sound_fromEntries {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (checked : check cL DL eL cR DR eR X = true)
    {s t l r : State} {ρ : Env} (ctx : Ctx ρ s DL DR X.entryMemR t.mem)
    (left : (entrySide eL).Rep ρ s.trace s) (right : (X.rightEntry eR).Rep ρ s.trace t)
    (pre : (factsPath X.pre).Holds ρ) (uni : X.UniFrom cL DL cR DR s t)
    (runL : Run cL DL s l) (runR : Run cR DR t r) :
    ObsFrom X.obs s l r t.mem :=
  checkWith_sound_fromEntries (decArithWith_sound (refutesT_sound X.table X.search))
    checked ctx left right rfl rfl pre uni runL runR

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

theorem Perm.le_top (P : Perm) : P.le Perm.top := by
  constructor
  · intro x _; exact ⟨⟨0, 2 ^ 64⟩, by simp [Perm.top], by simp [Region.mem]; exact x.isLt⟩
  · intro x _; exact ⟨⟨0, 2 ^ 64⟩, by simp [Perm.top], by simp [Region.mem]; exact x.isLt⟩

theorem Exec.run_exists {c : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s : State}
    (h : Exec c P D Q s) : ∃ s', Run c D s s' ∧ Q s' := by
  unfold Exec at h
  induction h with
  | done hq => exact ⟨_, .done hq.1, hq.2⟩
  | step hd hex _ ih =>
    obtain ⟨s₁, h₁⟩ := hex
    obtain ⟨s', hr, hq⟩ := ih s₁ h₁
    exact ⟨s', .step hd (h₁.mono (Perm.le_top _)) hr, hq⟩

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
