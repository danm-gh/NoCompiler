import NoCompiler.Rel.Checker.TypeView
import NoCompiler.Generic.Typed
import NoCompiler.Typed.Checker.Soundness.Congr

namespace NoCompiler.Rel.TyView
open NoCompiler.Typed

/-- Keep the signature constraint when all its variables are protected parameters. -/
def parameterFacts (params : List Var) (pre : Constr) : List Constr :=
  if pre.vars.all (params.contains ·) then [pre] else []

theorem parameterFacts_hold {params : List Var} {pre : Constr} {values entry : Val}
    (hpre : pre.holds entry) (hparams : ∀ x ∈ params, values x = entry x) :
    Generic.Typed.FactsHold (parameterFacts params pre) values := by
  intro fact hfact
  unfold parameterFacts at hfact
  split at hfact
  · rename_i all
    simp only [List.mem_singleton] at hfact
    subst fact
    unfold Constr.holds at hpre ⊢
    rw [Constr.eval_congr _ (fun x hx => hparams x (List.contains_iff_mem.mp (List.all_eq_true.mp all x hx)))]
    exact hpre
  · cases hfact

/-- The scalar view of a shared point type, with the target's register numbering and
    entry bindings. Additional facts retain the caller's order. -/
def ofTyped {R : Type} (width : Nat) (number : R → Nat) (S : Generic.Typed.Ty R)
    (entry : List (R × Var)) (extra : List Constr) : TyView where
  width := width
  regs := S.regs.map fun p => (number p.1, p.2)
  facts := S.facts ++ extra
  ent := entry.map fun p => (number p.1, p.2)

/-- Transport scalar point semantics into Gen's register numbering. -/
theorem ofTyped_holds {R : Type} {width : Nat} {number : R → Nat} {S : Generic.Typed.Ty R}
    {bindings : List (R × Var)} {extra : List Constr} {w h : Nat → Word}
    {read : R → BitVec width} {values : Val}
    (hregs : Generic.Typed.RegsHold S.regs read values)
    (hread : ∀ p ∈ S.regs, (h (number p.1)).toNat = (read p.1).toNat)
    (hfacts : Generic.Typed.FactsHold S.facts values)
    (hextra : Generic.Typed.FactsHold extra values)
    (hentry : ∀ p ∈ bindings, values p.2 = ((w (number p.1)).toNat : Int)) :
    (ofTyped width number S bindings extra).Holds w h values where
  facts c hc := (List.mem_append.mp hc).elim (hfacts c) (hextra c)
  regs p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    change HasIntW width values (h (number q.1)) q.2
    unfold HasIntW
    rw [hread q hq]
    exact hregs q hq
  ent p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hentry q hq
  caps c hc := by cases hc
  sep c hc := by cases hc

/-- Look up a point type only when its index and encoded PC both match. -/
def atPc {S : Type} (size : Nat) (index : Word → Nat) (pcOf : Nat → Word)
    (typeAt : Nat → Option S) (view : S → TyView) (pc : Word) : Option TyView :=
  let k := index pc
  if k < size && pcOf k == pc then (typeAt k).map view else none

theorem atPc_some {S : Type} {size : Nat} {index : Word → Nat} {pcOf : Nat → Word}
    {typeAt : Nat → Option S} {view : S → TyView} {pc : Word} {V : TyView}
    (found : atPc size index pcOf typeAt view pc = some V) :
    ∃ k s, k < size ∧ pcOf k = pc ∧ typeAt k = some s ∧ V = view s := by
  unfold atPc at found
  simp only at found
  split at found
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
    cases ht : typeAt (index pc) with
    | none => rw [ht] at found; cases found
    | some s => rw [ht] at found; cases found; exact ⟨_, s, valid.1, valid.2, ht, rfl⟩
  · cases found

/-- A linked activation's signature variables are local to that activation. -/
def withoutEntry (V : TyView) : TyView := { V with ent := [] }

theorem Holds.withoutEntry {V : TyView} {entry current root : Nat → Word} {ι : Val}
    (holds : V.Holds entry current ι) : V.withoutEntry.Holds root current ι :=
  ⟨holds.facts, holds.regs, (fun _ h => nomatch h), holds.caps, holds.sep⟩

/-- Lookup for a point table whose ISA supplies a partial index (e.g. Thumb mixed-width PCs). -/
def atIndex {S : Type} (index : Word → Option Nat) (typeAt : Nat → Option S)
    (view : S → TyView) (pc : Word) : Option TyView :=
  (index pc).bind fun k => (typeAt k).map view

theorem atIndex_some {S : Type} {index : Word → Option Nat} {typeAt : Nat → Option S}
    {view : S → TyView} {pc : Word} {V : TyView} (found : atIndex index typeAt view pc = some V) :
    ∃ k s, index pc = some k ∧ typeAt k = some s ∧ V = view s := by
  cases hi : index pc with
  | none => simp [atIndex, hi] at found
  | some k =>
    cases ht : typeAt k with
    | none => simp [atIndex, hi, ht] at found
    | some s =>
      simp [atIndex, hi, ht] at found
      exact ⟨k, s, rfl, ht, found.symm⟩

/-- Resolve a PC against the extents of linked definitions. -/
def ownerAt {F : Type} (covers : F → Word → Bool) (fs : List F) (pc : Word) : Option F :=
  fs.find? fun f => covers f pc

theorem ownerAt_some {F : Type} {covers : F → Word → Bool} {fs : List F} {pc : Word} {f : F}
    (lookup : ownerAt covers fs pc = some f) : f ∈ fs ∧ covers f pc :=
  ⟨List.mem_of_find?_eq_some lookup, List.find?_some (p := fun f => covers f pc) lookup⟩

theorem ownerAt_agrees {F : Type} {covers : F → Word → Bool} {fs : List F} {pc : Word} {f g : F}
    (lookup : ownerAt covers fs pc = some g) (member : f ∈ fs) (inside : covers f pc)
    (unique : ∀ a ∈ fs, ∀ b ∈ fs, a ≠ b → ∀ p, covers a p → ¬ covers b p) : f = g := by
  obtain ⟨found, hpc⟩ := ownerAt_some lookup
  by_cases equal : f = g
  · exact equal
  · exact False.elim (unique f member g found equal pc inside hpc)

/-- Resolve the active body and omit any bindings to its private entry registers. -/
def linkedView {F : Type} (owner : Word → Option F) (viewAt : F → Word → Option TyView)
    (pc : Word) : Option TyView :=
  (owner pc).bind fun f => (viewAt f pc).map withoutEntry

theorem linkedView_some {F : Type} {owner : Word → Option F}
    {viewAt : F → Word → Option TyView} {pc : Word} {V : TyView}
    (found : linkedView owner viewAt pc = some V) :
    ∃ f original, owner pc = some f ∧ viewAt f pc = some original ∧ V = original.withoutEntry := by
  cases hOwner : owner pc with
  | none => simp [linkedView, hOwner] at found
  | some f =>
    cases hView : viewAt f pc with
    | none => simp [linkedView, hOwner, hView] at found
    | some original =>
      simp [linkedView, hOwner, hView] at found
      exact ⟨f, original, rfl, hView, found.symm⟩

end NoCompiler.Rel.TyView
