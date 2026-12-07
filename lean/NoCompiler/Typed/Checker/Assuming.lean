import NoCompiler.Typed.Checker.Soundness

/-!
# Residual obligations

A function the checker accepts only with some entailments assumed: the queries `qs`
(`Query`: hypotheses ⊢ goal over the checker's integer variables) are proved outside the
checker (by `omega`, `bv_decide`, a lemma, by hand) and become lemmas of every point
(`Fn.assuming`, `STy.lemmas`); an entailment of the checker then also succeeds by a lemma whose
goal is the goal and whose hypotheses are among the point's (`STy.byLemma`).

`Fn.check_sound_assuming`: if `∀ q ∈ qs, q.Valid` and the checker accepts `f` with the lemmas of
`qs`, `f` meets its signature. The check is stated for every proof of the queries (`∀ hv, …`):
the checker computes with the queries only, so the check is evaluated before the obligations are
proved (`nocompiler_safe … assuming qs` leaves them as goals).
-/
namespace NoCompiler.Typed

/-- `f` with the lemmas `ls` at every point of its record. Signature, entry, size and callees
    are `f`'s. -/
def Fn.assuming (f : Fn) (ls : List Lemma) : Fn :=
  { f with types := f.types.map fun p => (p.1, { p.2 with lemmas := p.2.lemmas ++ ls }) }

/-- Every query holds under every valuation. -/
abbrev Query.AllValid (qs : List Query) : Prop := ∀ q ∈ qs, q.Valid

theorem Query.allValid_nil : Query.AllValid [] := fun _ h => nomatch h

theorem Query.allValid_cons {q : Query} {qs : List Query} (h : q.Valid) (t : Query.AllValid qs) :
    Query.AllValid (q :: qs) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact t x hx

/-- `∀ hv, P hv` from `P` at one proof `hv` (proof irrelevance: all proofs of `AllValid qs` are
    equal). `nocompiler_safe … assuming qs using h` checks the function with the lemmas of the
    closed proof `h` (a theorem proved beforehand), not of a variable: every term the kernel
    reduces is then closed, which it reduces much faster. -/
theorem Query.forall_of_valid {qs : List Query} {P : Query.AllValid qs → Prop}
    (hv : Query.AllValid qs) (h : P hv) : ∀ hv', P hv' := fun _ => h

/-- An expression in constructor form (as the Rust export writes them) evaluated. -/
theorem IExpr.eval_mk (ι : Val) (c : Int) (ts : List (Int × Var)) :
    IExpr.eval ι ⟨c, ts⟩ = c + (ts.map fun t => t.1 * ι t.2).sum := rfl

theorem rangeAll_of_range' {p : Nat → Bool} {n : Nat} (h : (List.range' 0 n).all p = true) :
    (List.range n).all p = true := by
  rw [List.range_eq_range']; exact h

/-- **Soundness with residual obligations**: `Fn.check_sound` for `f` with the lemmas `qs`. -/
theorem Fn.check_sound_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) (hp : f.sig.isPartial = false) {D : Dom}
    (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, Meets c Dg p.1 T p.2 ∧ Dg.sub D ∧
      ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j)) :
    Meets c D f.entry T f.sig :=
  Fn.check_sound (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hp hDf hcall

/-- `Fn.check_sound_leaf` with residual obligations. -/
theorem Fn.check_sound_leaf_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) (hnc : f.callees = []) (hp : f.sig.isPartial = false := by decide) :
    Meets c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  Fn.check_sound_leaf (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hnc hp

/-- `Fn.check_soundP` (partial) with residual obligations. -/
theorem Fn.check_soundP_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) {D : Dom} (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, MeetsP c Dg p.1 T p.2 ∧ Dg.sub D ∧
      ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j)) :
    MeetsP c D f.entry T f.sig :=
  Fn.check_soundP (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hDf hcall

/-- `Fn.check_soundP_leaf` with residual obligations. -/
theorem Fn.check_soundP_leaf_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) (hnc : f.callees = []) :
    MeetsP c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  Fn.check_soundP_leaf (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hnc

end NoCompiler.Typed
