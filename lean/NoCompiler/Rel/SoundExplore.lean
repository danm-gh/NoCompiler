import NoCompiler.Rel.SoundStep

/-! Counted runs, steps inside a region, and the soundness conditions on the decision procedure
    and the load simplifier that the generic checker (`Rel.Gen`) takes for RV64. -/
namespace NoCompiler.Rel

/-- `Run` with its number of steps. -/
inductive RunN (c : Code) (D : Dom) : Nat → State → State → Prop
  | done {s : State} : Final D s → RunN c D 0 s s
  | step {n : Nat} {s s₁ s' : State} : D.mem s.pc → Step c Perm.top s s₁ → RunN c D n s₁ s' →
      RunN c D (n + 1) s s'

theorem Run.toN {c : Code} {D : Dom} {s s' : State} (h : Run c D s s') : ∃ n, RunN c D n s s' := by
  induction h with
  | done hf => exact ⟨0, .done hf⟩
  | step hd hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hd hs hn⟩

theorem Run.ofN {c : Code} {D : Dom} {n : Nat} {s s' : State} (h : RunN c D n s s') : Run c D s s' := by
  induction h with
  | done hf => exact .done hf
  | step hd hs _ ih => exact .step hd hs ih

/-- A run from a final state has ended. -/
theorem RunN.final {c : Code} {D : Dom} {n : Nat} {s s' : State} (h : RunN c D n s s')
    (hf : Final D s) : s' = s := by
  cases h with
  | done _ => rfl
  | step hd hs _ =>
    rcases hf with hf | hf
    · exact absurd hd hf
    · obtain ⟨_, _, _, he⟩ := hs.instrOk; exact absurd he hf

/-- A decision procedure for conditions under a path is sound. -/
def DecSound (dec : Path → Tm → Option Bool) : Prop :=
  ∀ ρ P c b, dec P c = some b → P.Holds ρ → c.B ρ = b

theorem litOf_B (ρ : Env) : ∀ c : Tm, c.B ρ = ((litOf c).1.B ρ == (litOf c).2)
  | .bnot c => by
    simp only [litOf, Tm.B_bnot]; rw [litOf_B ρ c]; cases (litOf c).1.B ρ <;> cases (litOf c).2 <;> rfl
  | .var _ | .hv .. | .lit _ | .rop .. | .rwop .. | .uop .. | .sh .. | .shw .. | .ld .. | .b2w _
  | .blit _ | .br .. | .mvar _ | .st .. | .ite .. | .uf .. => by simp [litOf]

theorem lookup_sound : DecSound Path.lookup := by
  intro ρ P c b h hP
  unfold Path.lookup at h
  split at h
  · cases h; rfl
  · simp only at h
    split at h
    · rename_i q hq; cases h
      have hm := List.mem_of_find?_eq_some hq
      have he := List.find?_some hq
      simp only [beq_iff_eq] at he
      rw [litOf_B, ← he, hP q hm]
    · cases h

/-- Finitely many steps inside the region. -/
inductive Steps (c : Code) (D : Dom) : State → State → Prop
  | refl (s : State) : Steps c D s s
  | step {s s₁ s' : State} : D.mem s.pc → Step c Perm.top s s₁ → Steps c D s₁ s' → Steps c D s s'

theorem Steps.trans {c : Code} {D : Dom} {s t u : State} (h1 : Steps c D s t) (h2 : Steps c D t u) :
    Steps c D s u := by
  induction h1 with
  | refl => exact h2
  | step hd hs _ ih => exact .step hd hs (ih h2)

/-- The load simplifier keeps a load's value under the path. -/
def LdSound (f : Path → LdOp → Tm → Tm → Tm) : Prop :=
  ∀ ρ P op m a, P.Holds ρ → (f P op m a).eval ρ = (Tm.ld op m a).eval ρ

end NoCompiler.Rel
