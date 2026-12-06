import NoCompiler.Shared.MOp
import NoCompiler.Rel.Checker.Gen.Sound

/-!
Symbolic execution of lowered instructions for relational checking. The symbolic domain
supplies the representation and primitive operations. The common runner handles sequencing
and conditionals. It exposes at most one unresolved branch per instruction to Rel.Gen.
-/
namespace NoCompiler.Generic.Rel

open Shared

/-- A condition the symbolic domain has already decided, or a term it can expose to the path
    checker. -/
inductive Cond (B : Type)
  | known (value : Bool)
  | term (test : B)

/-- The outcomes expected by single-instruction path exploration. -/
inductive Result (B S : Type)
  | next (state : S)
  | fork (test : B) (yes no : S)
  | stuck

def Result.covers (eval : B → Bool) (post : S → Prop) : Result B S → Prop
  | .next q => post q
  | .fork test yes no => if eval test then post yes else post no
  | .stuck => True

/-- Representation-specific operations on symbolic states. -/
structure Symbolic (w : Nat) (R X B S : Type) where
  step : S → MOp w R X → Option S
  cond : S → CExp w R → Option (Cond B)

namespace Symbolic

variable {w : Nat} {R X A B S : Type}

/-- Run with separate bounds on micro-op visits and symbolic branches along a path.
    A nested fork can be joined only after both arms complete the remaining instruction. -/
def runWithin (T : Symbolic w R X B S) (join : B → S → S → Option S) :
    Nat → Nat → Bool → List (MOp w R X) → S → Result B S
  | _, _, _, [], q => .next q
  | 0, _, _, _ :: _, _ => .stuck
  | fuel + 1, branches, expose, .ite c yes no :: rest, q =>
    match T.cond q c with
    | none => .stuck
    | some (.known b) => T.runWithin join fuel branches expose ((if b then yes else no) ++ rest) q
    | some (.term test) =>
      match branches with
      | 0 => .stuck
      | branches + 1 =>
        match T.runWithin join fuel branches false (yes ++ rest) q,
              T.runWithin join fuel branches false (no ++ rest) q with
        | .next t, .next f =>
          if expose then .fork test t f
          else match join test t f with
            | some merged => .next merged
            | none => .stuck
        | _, _ => .stuck
  | fuel + 1, branches, expose, op :: rest, q =>
    match T.step q op with
    | none => .stuck
    | some q' => T.runWithin join fuel branches expose rest q'

/-- Run with at most one unresolved branch. -/
def run (T : Symbolic w R X B S) (fuel : Nat) (fork : Bool)
    (ops : List (MOp w R X)) (q : S) : Result B S :=
  T.runWithin (fun _ _ _ => none) fuel (if fork then 1 else 0) fork ops q

/-- A domain represents the successful primitive steps and the truth of branch conditions.
    Concrete faults and traps do not have a normal successor to cover. -/
structure Sound [DecidableEq R] (T : Symbolic w R X B S) (I : OpSem w R X A)
    (eval : B → Bool) (holds : S → MState w R A → Prop) : Prop where
  step : ∀ {q q' op s t es}, holds q s → T.step q op = some q' →
    MOp.step I s op = (.ok t, es) → holds q' t
  cond : ∀ {q c v s}, holds q s → T.cond q c = some v →
    (match v with | .known b => b | .term test => eval test) = c.eval s

variable [DecidableEq R] {T : Symbolic w R X B S} {I : OpSem w R X A}
variable {eval : B → Bool} {holds : S → MState w R A → Prop}

private theorem run_tail {op : MOp w R X} {rest : List (MOp w R X)}
    {s t : MState w R A} {es : List (Ev w)}
    (ordinary : MOp.exec1 I s op = MOp.step I s op)
    (hex : MOp.run I (op :: rest) s = (.ok t, es)) :
    ∃ u head tail, MOp.step I s op = (.ok u, head) ∧ MOp.run I rest u = (.ok t, tail) := by
  rw [MOp.run_cons, ordinary] at hex
  cases hstep : MOp.step I s op with
  | mk out first =>
    cases out with
    | fault => simp [hstep, seqR] at hex
    | trap => simp [hstep, seqR] at hex
    | ok u =>
      cases hrun : MOp.run I rest u with
      | mk out tail =>
        simp only [hstep, seqR, hrun, Prod.mk.injEq] at hex
        exact ⟨u, first, tail, rfl, by rw [hrun, hex.1]⟩

theorem runWithin_sound (H : Sound T I eval holds) {join : B → S → S → Option S}
    (joinSound : ∀ {test yes no merged state}, join test yes no = some merged →
      (if eval test then holds yes state else holds no state) → holds merged state)
    (fuel branches : Nat) (expose : Bool)
    {ops : List (MOp w R X)} {q : S} {s t : MState w R A} {es : List (Ev w)}
    (hq : holds q s) (hex : MOp.run I ops s = (.ok t, es)) :
    (T.runWithin join fuel branches expose ops q).covers eval (fun q' => holds q' t) := by
  induction fuel generalizing branches expose ops q s t es with
  | zero =>
    cases ops with
    | nil =>
      cases hex
      exact hq
    | cons => exact True.intro
  | succ fuel ih =>
    cases ops with
    | nil =>
      cases hex
      exact hq
    | cons op rest =>
      cases op
      case ite c yes no =>
        simp only [runWithin]
        cases hc : T.cond q c with
        | none => exact True.intro
        | some cond =>
          have hcond := H.cond hq hc
          cases cond with
          | known b =>
            change b = c.eval s at hcond
            apply ih branches expose hq
            cases b <;> simpa [MOp.run_append, MOp.run_cons, MOp.exec1, ← hcond] using hex
          | term test =>
            change eval test = c.eval s at hcond
            cases branches with
            | zero => exact True.intro
            | succ branches =>
              cases ht : T.runWithin join fuel branches false (yes ++ rest) q <;>
                cases hf : T.runWithin join fuel branches false (no ++ rest) q <;>
                simp only [ht, hf, Result.covers] <;> try exact True.intro
              rename_i yes' no'
              have hr : if eval test then holds yes' t else holds no' t := by
                cases hb : eval test
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have hrun : MOp.run I (no ++ rest) s = (.ok t, es) := by
                    simpa [MOp.run_append, MOp.run_cons, MOp.exec1, ← hcond, hb] using hex
                  simpa only [hf, Result.covers] using ih branches false hq hrun
                · simp only [↓reduceIte]
                  have hrun : MOp.run I (yes ++ rest) s = (.ok t, es) := by
                    simpa [MOp.run_append, MOp.run_cons, MOp.exec1, ← hcond, hb] using hex
                  simpa only [ht, Result.covers] using ih branches false hq hrun
              cases expose
              · cases hm : join test yes' no' with
                | none => simp [hm]
                | some merged => simpa [hm, Result.covers] using joinSound hm hr
              · simpa [Result.covers] using hr
      all_goals
        simp only [runWithin]
        split
        next => exact True.intro
        next q' hq' =>
          obtain ⟨u, head, tail, hstep, hrun⟩ := run_tail (I := I) rfl hex
          exact ih branches expose (H.step hq hq' hstep) hrun

theorem run_sound (H : Sound T I eval holds) (fuel : Nat) (fork : Bool)
    {ops : List (MOp w R X)} {q : S} {s t : MState w R A} {es : List (Ev w)}
    (hq : holds q s) (hex : MOp.run I ops s = (.ok t, es)) :
    (T.run fuel fork ops q).covers eval (fun q' => holds q' t) :=
  runWithin_sound H (fun hm _ => by cases hm) fuel (if fork then 1 else 0) fork hq hex

end Symbolic


/-- Symbolically execute an instruction with a checked nested-branch join. -/
def symWithin {w : Nat} (L : IsaLowering w) {B S : Type}
    (T : Symbolic w L.R L.X B S) (join : B → S → S → Option S)
    (fuel branches : Nat) (i : L.Instr) (q : S) : Result B S :=
  match L.lower i with
  | none => .stuck
  | some ops => T.runWithin join fuel branches true ops q

/-- Symbolically execute only instructions for which the ISA supplies a lowering. -/
def sym {w : Nat} (L : IsaLowering w) {B S : Type}
    (T : Symbolic w L.R L.X B S) (fuel : Nat) (i : L.Instr) (q : S) : Result B S :=
  match L.lower i with
  | none => .stuck
  | some ops => T.run fuel true ops q

/-- A checked join preserves coverage on the completed ISA successor. -/
theorem symWithin_sound {w : Nat} (L : IsaLowering w) {B S : Type}
    (T : Symbolic w L.R L.X B S) {eval : B → Bool}
    {holds : S → MState w L.R L.A → Prop}
    (H : @Symbolic.Sound w L.R L.X L.A B S L.decR T L.I eval holds)
    {join : B → S → S → Option S}
    (joinSound : ∀ {test yes no merged state}, join test yes no = some merged →
      (if eval test then holds yes state else holds no state) → holds merged state)
    (fuel branches : Nat) {q : S} {s t : L.State} {i : L.Instr}
    (hq : holds q (L.view s)) (hex : L.exec i s = some t) :
    (symWithin L T join fuel branches i q).covers eval (fun q' => holds q' (L.view t)) := by
  letI := L.decR
  unfold symWithin
  split
  next => exact True.intro
  next ops hl =>
    have hr := L.run_ok_of_exec hl hex
    have hrun : MOp.run L.I ops (L.view s) = (.ok (L.view t), (L.runAt i ops s).2) :=
      Prod.ext hr rfl
    exact Symbolic.runWithin_sound H joinSound fuel branches true hq hrun

/-- The coverage needed for an ordinary, executable ISA instruction. -/
theorem sym_sound {w : Nat} (L : IsaLowering w) {B S : Type}
    (T : Symbolic w L.R L.X B S) {eval : B → Bool}
    {holds : S → MState w L.R L.A → Prop}
    (H : @Symbolic.Sound w L.R L.X L.A B S L.decR T L.I eval holds)
    (fuel : Nat) {q : S} {s t : L.State} {i : L.Instr}
    (hq : holds q (L.view s)) (hex : L.exec i s = some t) :
    (sym L T fuel i q).covers eval (fun q' => holds q' (L.view t)) :=
  symWithin_sound L T H (fun hm _ => by cases hm) fuel 1 hq hex

/-- Relational execution and the permission judgement refer to the same ordinary lowered run. -/
theorem sym_sound_with_access {w : Nat} (L : IsaLowering w) {B S : Type}
    (T : Symbolic w L.R L.X B S) {eval : B → Bool}
    {holds : S → MState w L.R L.A → Prop}
    (H : @Symbolic.Sound w L.R L.X L.A B S L.decR T L.I eval holds)
    (fuel : Nat) (P : Shared.Perm w) {q : S} {s t : L.State} {i : L.Instr}
    {ops : List (MOp w L.R L.X)} (hl : L.lower i = some ops)
    (hq : holds q (L.view s)) (hex : L.exec i s = some t) :
    (L.runAt i ops s).1 = .ok (L.view t) ∧
      (sym L T fuel i q).covers eval (fun q' => holds q' (L.view t)) ∧
      (L.InstrOk P i s ↔ ∀ e ∈ (L.runAt i ops s).2, e.allowedBy P) :=
  let hr := L.run_ok_of_exec hl hex
  ⟨hr, sym_sound L T H fuel hq hex, L.lower_access_ok P hl hr⟩

/-- Expose a completed lowered run to Gen. If the finalizer cannot describe a successor (for
    example, an unresolved jump), the whole instruction is unsupported by this path. -/
def Result.finish {S : Type} (result : Result NoCompiler.Rel.Tm S)
    (finish : S → Option NoCompiler.Rel.Side) : NoCompiler.Rel.Res :=
  match result with
  | .stuck => .stuck
  | .next q => match finish q with
    | some s => .next s
    | none => .stuck
  | .fork c t f => match finish t, finish f with
    | some t', some f' => .fork c t' f'
    | _, _ => .stuck

theorem Result.covers_finish {Img DomT S : Type} (M : NoCompiler.Rel.Gen.Mach Img DomT)
    {ρ : NoCompiler.Rel.Env} {ra : Nat} {t : M.S} {post : S → Prop}
    {result : Result NoCompiler.Rel.Tm S} {finish : S → Option NoCompiler.Rel.Side}
    (hfinish : ∀ {q side}, post q → finish q = some side → NoCompiler.Rel.Gen.Rep M ra ρ side t)
    (hresult : result.covers (fun c => c.B ρ) post) :
    NoCompiler.Rel.Gen.Covers M ra ρ t (result.finish finish) := by
  cases result with
  | stuck => exact True.intro
  | next q =>
    cases hq : finish q with
    | none => simp [Result.finish, hq, NoCompiler.Rel.Gen.Covers]
    | some side => simpa [Result.finish, hq, NoCompiler.Rel.Gen.Covers] using hfinish hresult hq
  | fork c q r =>
    cases hq : finish q <;> cases hr : finish r <;>
      simp only [Result.finish, hq, hr, NoCompiler.Rel.Gen.Covers] <;> try trivial
    cases hcond : c.B ρ with
    | false => exact Or.inr ⟨rfl, hfinish (by simpa [Result.covers, hcond] using hresult) hr⟩
    | true => exact Or.inl ⟨rfl, hfinish (by simpa [Result.covers, hcond] using hresult) hq⟩

end NoCompiler.Generic.Rel
