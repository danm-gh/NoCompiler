import NoCompiler.Typed.Checker.Base

/-!
The register and fact layer of the shared point type (`Generic.Typed.Ty`,
`docs/implementation/isa-adapters.md` step 1): variable bounds of expressions, constraints and point types,
their congruence under valuations that agree below the bound, and `List.lookup` facts for the
ordered register bindings. ISA-independent; the per-ISA point types add their slots, flags and
capabilities to `Ty.maxVar` and their own `Holds` fields.
-/
namespace NoCompiler.Typed

theorem foldr_max_le {α : Type} (g : α → Nat) : ∀ (l : List α) (a : α), a ∈ l →
    g a ≤ l.foldr (fun t m => max (g t) m) 0
  | [], _, h => by simp at h
  | b :: r, a, h => by
    simp only [List.mem_cons] at h; simp only [List.foldr_cons]
    rcases h with h | h
    · subst h; omega
    · have := foldr_max_le g r a h; omega

theorem IExpr.le_maxVar {e : IExpr} {x : Nat} (h : x ∈ e.vars) : x ≤ e.maxVar := by
  unfold vars at h; unfold maxVar
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  exact foldr_max_le (·.2) _ t ht

theorem Constr.eval_congr {ι ι' : Val} : ∀ (p : Constr), (∀ x ∈ p.vars, ι x = ι' x) →
    p.eval ι = p.eval ι'
  | .tt, _ | .ff, _ => rfl
  | .le a b, h | .eq a b, h => by
    simp only [vars, List.mem_append] at h
    simp only [eval, IExpr.eval_congr a (fun x hx => h x (.inl hx)),
      IExpr.eval_congr b (fun x hx => h x (.inr hx))]
  | .dvd c e, h => by simp only [vars] at h; simp only [eval, IExpr.eval_congr e h]
  | .and p q, h | .or p q, h => by
    simp only [vars, List.mem_append] at h
    simp only [eval, Constr.eval_congr p (fun x hx => h x (.inl hx)),
      Constr.eval_congr q (fun x hx => h x (.inr hx))]
  | .not p, h => by simp only [vars] at h; simp only [eval, Constr.eval_congr p h]

theorem Constr.le_maxVar : ∀ {p : Constr} {x : Nat}, x ∈ p.vars → x ≤ p.maxVar
  | .tt, _, h | .ff, _, h => by simp [vars] at h
  | .le a b, _, h | .eq a b, _, h => by
    simp only [vars, List.mem_append] at h; simp only [maxVar]
    rcases h with h | h
    · have := IExpr.le_maxVar h; omega
    · have := IExpr.le_maxVar h; omega
  | .dvd _ e, _, h => IExpr.le_maxVar h
  | .and p q, _, h | .or p q, _, h => by
    simp only [vars, List.mem_append] at h; simp only [maxVar]
    rcases h with h | h
    · have := Constr.le_maxVar h; omega
    · have := Constr.le_maxVar h; omega
  | .not p, _, h => Constr.le_maxVar (p := p) h

theorem Constr.holds_congr {ι ι' : Val} {p : Constr} (h : ∀ x ≤ p.maxVar, ι x = ι' x) :
    p.holds ι ↔ p.holds ι' := by
  unfold holds; rw [Constr.eval_congr p (fun x hx => h x (Constr.le_maxVar hx))]

theorem IExpr.eval_congr_max {ι ι' : Val} {e : IExpr} (h : ∀ x ≤ e.maxVar, ι x = ι' x) :
    e.eval ι = e.eval ι' := IExpr.eval_congr e (fun x hx => h x (IExpr.le_maxVar hx))

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p r ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hx; simp at hx h; subst hx; subst h; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_some_of_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : (a, b) ∈ l) : ∃ b', l.lookup a = some b' := by
  induction l with
  | nil => simp at h
  | cons p r ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.lookup]
    split
    · exact ⟨_, rfl⟩
    · rename_i hne
      rcases List.mem_cons.1 h with e | h
      · cases e; simp at hne
      · exact ih h

end NoCompiler.Typed

namespace NoCompiler.Generic.Typed
open NoCompiler.Typed NoCompiler.Shared

namespace Ty
variable {R : Type}

/-- The largest variable of the register bindings. -/
def regsMaxVar (S : Ty R) : Nat := S.regs.foldr (fun p m => max p.2.maxVar m) 0

/-- The largest variable of the facts. -/
def factsMaxVar (S : Ty R) : Nat := S.facts.foldr (fun p m => max p.maxVar m) 0

/-- Add facts in front (the order the checkers use). -/
def addFacts (S : Ty R) (ps : List Constr) : Ty R := { S with facts := ps ++ S.facts }

theorem le_regsMaxVar {S : Ty R} {p : R × IExpr} (hp : p ∈ S.regs) : p.2.maxVar ≤ S.regsMaxVar :=
  foldr_max_le (fun p : R × IExpr => p.2.maxVar) _ p hp

theorem le_factsMaxVar {S : Ty R} {p : Constr} (hp : p ∈ S.facts) : p.maxVar ≤ S.factsMaxVar :=
  foldr_max_le Constr.maxVar _ p hp

end Ty

/-- Register bindings only read variables up to their bound. -/
theorem RegsHold.congr {R : Type} {w : Nat} {S : Ty R} {read : R → BitVec w} {ι ι' : Val}
    (h : RegsHold S.regs read ι) (hag : ∀ x ≤ S.regsMaxVar, ι x = ι' x) : RegsHold S.regs read ι' := by
  intro p hp
  have hv := h p hp
  unfold HasIntW at hv ⊢
  rw [← IExpr.eval_congr_max (fun x hx => hag x (Nat.le_trans hx (Ty.le_regsMaxVar hp)))]
  exact hv

/-- Facts only read variables up to their bound. -/
theorem FactsHold.congr {R : Type} {S : Ty R} {ι ι' : Val}
    (h : FactsHold S.facts ι) (hag : ∀ x ≤ S.factsMaxVar, ι x = ι' x) : FactsHold S.facts ι' :=
  fun p hp => (Constr.holds_congr (fun x hx => hag x (Nat.le_trans hx (Ty.le_factsMaxVar hp)))).1 (h p hp)

/-- A bound register has its binding's value. -/
theorem RegsHold.lookup {R : Type} [BEq R] [LawfulBEq R] {w : Nat} {regs : List (R × IExpr)}
    {read : R → BitVec w} {ι : Val} (h : RegsHold regs read ι) {r : R} {e : IExpr}
    (he : regs.lookup r = some e) : HasIntW w ι (read r) e :=
  h (r, e) (lookup_mem he)

/-- Adding facts that hold keeps the facts holding. -/
theorem FactsHold.append {ps fs : List Constr} {ι : Val} (hp : FactsHold ps ι) (hf : FactsHold fs ι) :
    FactsHold (ps ++ fs) ι := by
  intro p h
  rcases List.mem_append.1 h with h | h
  · exact hp p h
  · exact hf p h

end NoCompiler.Generic.Typed
