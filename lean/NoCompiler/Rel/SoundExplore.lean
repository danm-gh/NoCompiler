import NoCompiler.Rel.SoundStep

/-! Every finished run from a represented state passes through one of the explored path ends
    (`explore_sound`). -/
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

/-- Some explored end represents a state of the run from `s0`, with fewer steps left. -/
def Reached (K : Cfg) (ρ : Env) (tr : List Event) (outs : List (Side × Path)) (n : Nat)
    (sf s0 : State) : Prop :=
  ∃ o ∈ outs, o.2.Holds ρ ∧ ∃ u m, o.1.Rep ρ tr u ∧ RunN K.c K.D m u sf ∧ m < n ∧ Steps K.c K.D s0 u

theorem Reached.mono {K : Cfg} {ρ : Env} {tr : List Event} {outs outs' : List (Side × Path)}
    {n n' : Nat} {sf s0 : State} (h : Reached K ρ tr outs n sf s0) (hs : ∀ o ∈ outs, o ∈ outs')
    (hn : n ≤ n') : Reached K ρ tr outs' n' sf s0 := by
  obtain ⟨o, ho, hp, u, m, hr, hru, hm, hst⟩ := h
  exact ⟨o, hs o ho, hp, u, m, hr, hru, by omega, hst⟩

theorem Reached.pre {K : Cfg} {ρ : Env} {tr : List Event} {outs : List (Side × Path)}
    {n : Nat} {sf s s1 : State} (h : Reached K ρ tr outs n sf s1) (hd : K.D.mem s.pc)
    (hs : Step K.c Perm.top s s1) : Reached K ρ tr outs n sf s := by
  obtain ⟨o, ho, hp, u, m, hr, hru, hm, hst⟩ := h
  exact ⟨o, ho, hp, u, m, hr, hru, hm, .step hd hs hst⟩

theorem arrive_sound {K : Cfg} {ρ : Env} {tr : List Event} {sf : State}
    {k : List (Word × Nat) → Side → Path → Option (List (Side × Path))}
    (hk : ∀ cnt σ P outs, k cnt σ P = some outs → ∀ s n, σ.Rep ρ tr s → P.Holds ρ →
      σ.pc.isSome → RunN K.c K.D n s sf → Reached K ρ tr outs n sf s)
    {cnt : List (Word × Nat)} {σ : Side} {P : Path} {outs : List (Side × Path)}
    (h : arrive K k cnt σ P = some outs) {s : State} {n : Nat} (hr : σ.Rep ρ tr s)
    (hP : P.Holds ρ) (hrun : RunN K.c K.D n s sf) : Reached K ρ tr outs (n + 1) sf s := by
  unfold arrive at h
  split at h
  · cases h; exact ⟨_, List.mem_singleton_self _, hP, s, n, hr, hrun, by omega, .refl _⟩
  · rename_i p hp
    split at h
    · simp only at h; split at h
      · cases h; exact ⟨_, List.mem_singleton_self _, hP, s, n, hr, hrun, by omega, .refl _⟩
      · exact (hk _ _ _ _ h s n hr hP (by simp [hp]) hrun).mono (fun _ h => h) (by omega)
    · exact (hk _ _ _ _ h s n hr hP (by simp [hp]) hrun).mono (fun _ h => h) (by omega)

/-- The load simplifier keeps a load's value under the path. -/
def LdSound (f : Path → LdOp → Tm → Tm → Tm) : Prop :=
  ∀ ρ P op m a, P.Holds ρ → (f P op m a).eval ρ = (Tm.ld op m a).eval ρ

theorem refineLoad_rep {K : Cfg} (hld : LdSound K.ldf) {ρ : Env} {tr : List Event} {P : Path}
    (hP : P.Holds ρ) {i : Instr} {σ σ' : Side} {s : State} (h : σ'.Rep ρ tr s) :
    (refineLoad K P i σ σ').Rep ρ tr s := by
  cases i with
  | load op rd rs1 off =>
    simp only [refineLoad]
    by_cases he : (σ'.get rd == nf (.ld op σ.mem (nf (.rop .add (σ.get rs1) (.lit (off.signExtend 64)))))) = true
    · rw [if_pos he]
      apply h.replace
      have e := eq_of_beq he
      rw [e, Tm.W, Tm.W, hld ρ P op _ _ hP, nf_eval]
    · rw [if_neg he]; exact h
  | _ => exact h

theorem explore_sound (K : Cfg) (hdec : DecSound K.dec) (hld : LdSound K.ldf) {ρ : Env} {tr : List Event}
    (hra : aligned (ρ.w 1) 4) {sf : State} :
    ∀ fuel cnt σ P outs, explore K fuel cnt σ P = some outs → ∀ s n, σ.Rep ρ tr s →
      P.Holds ρ → σ.pc.isSome → RunN K.c K.D n s sf → Reached K ρ tr outs n sf s := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [explore] at h
  | succ fuel ih =>
    intro cnt σ P outs h s n hr hP hsome hrun
    obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 hsome
    have hspc : s.pc = pc := by have := hr.1; rw [hpc] at this; exact this
    unfold explore at h
    rw [hpc] at h; simp only at h
    split at h
    · rename_i hD
      cases hrun with
      | done hf =>
        rcases hf with hf | hf
        · exact absurd (hspc ▸ hD) hf
        · exact absurd hr.2.1 hf
      | step hdm hst hrun' =>
        rename_i n' s1
        have hst0 := hst
        have hk := fun cnt σ P outs h s n hr hP hs hrun =>
          ih cnt σ P outs h s n hr hP hs hrun
        cases hst with
        | sys _ hi _ _ =>
          rw [hspc] at hi; rw [hi] at h; simp [symStep] at h
        | exec _ hi _ hx =>
          rw [hspc] at hi; rw [hi] at h; simp only at h
          have hcov := symStep_sound hr hpc hra hx
          revert hcov h
          generalize symStep pc _ σ = R
          intro h hcov
          cases R with
          | stuck => cases h
          | dead => exact hcov.elim
          | next σ' => exact (arrive_sound hk h (refineLoad_rep hld hP hcov) hP hrun').pre hdm hst0
          | fork cnd t f =>
            simp only at h
            split at h
            · rename_i hd
              have hb := hdec ρ P cnd true hd hP
              rcases hcov with ⟨_, hc⟩ | ⟨hc, _⟩
              · exact (arrive_sound hk h hc hP hrun').pre hdm hst0
              · rw [hb] at hc; cases hc
            · rename_i hd
              have hb := hdec ρ P cnd false hd hP
              rcases hcov with ⟨hc, _⟩ | ⟨_, hc⟩
              · rw [hb] at hc; cases hc
              · exact (arrive_sound hk h hc hP hrun').pre hdm hst0
            · split at h
              · rename_i a b ha hb'
                cases h
                have hl := litOf_B ρ cnd
                rcases hcov with ⟨hc, hrt⟩ | ⟨hc, hrf⟩
                · refine ((arrive_sound hk ha hrt ?_ hrun').mono
                    (fun o ho => List.mem_append_left _ ho) (Nat.le_refl _)).pre hdm hst0
                  intro q hq
                  rcases List.mem_cons.1 hq with e | hq
                  · subst e; rw [hc] at hl; simp only at hl ⊢
                    revert hl; cases (litOf cnd).1.B ρ <;> cases (litOf cnd).2 <;> simp
                  · exact hP q hq
                · refine ((arrive_sound hk hb' hrf ?_ hrun').mono
                    (fun o ho => List.mem_append_right _ ho) (Nat.le_refl _)).pre hdm hst0
                  intro q hq
                  rcases List.mem_cons.1 hq with e | hq
                  · subst e; rw [hc] at hl; simp only at hl ⊢
                    revert hl; cases (litOf cnd).1.B ρ <;> cases (litOf cnd).2 <;> simp
                  · exact hP q hq
              · cases h
    · cases h

end NoCompiler.Rel
