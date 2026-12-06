import NoCompiler.Typed.Checker.Prog
import NoCompiler.Typed.Checker.Soundness

/-
Theorem D: every function of a program the checker accepts meets its signature, given that
the external functions meet theirs.
-/
namespace NoCompiler.Typed

theorem Fn.apart_sound {f : Fn} {Dg : Dom} {n : Nat} (h : f.apartFrom Dg n = true) {j : Nat}
    (hj : j < n) : ¬ Dg.mem (f.pcOf j) := by
  unfold Fn.apartFrom at h
  unfold Shared.Dom.mem
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, Nat.not_lt]
  intro r hr
  obtain ⟨h1, h2⟩ := h r hr
  have e : f.pcOf j - r.1 = (f.entry - r.1) + BitVec.ofNat 64 (4 * j) := by
    unfold Fn.pcOf; bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have : 4 * j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Dom.mem_cons_of_mem {r : Word × Nat} {D : Dom} {x : Word} (h : D.mem x) :
    Shared.Dom.mem (r :: D) x := by
  unfold Shared.Dom.mem at *; rw [List.any_cons, h, Bool.or_true]

theorem Dom.mem_head {r : Word × Nat} {D : Dom} {x : Word} (h : Shared.Dom.mem [r] x) :
    Shared.Dom.mem (r :: D) x := by
  unfold Shared.Dom.mem at *
  rw [List.any_cons, List.any_nil, Bool.or_false] at h
  rw [List.any_cons, h, Bool.true_or]

/-- **Theorem D.** -/
theorem Prog.check_sound {c : Code} {T : TokEnv} : ∀ (fs : List Fn) (E : Env),
    (∀ e ∈ E, Meets c e.2.2 e.1 T e.2.1) → Prog.check c E fs = true →
    ∀ e ∈ Prog.env E fs, Meets c e.2.2 e.1 T e.2.1
  | [], _, hE, _ => hE
  | f :: fs, E, hE, h => by
    simp only [Prog.check, Generic.Typed.checkProgram, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hc, hnp⟩, hcalls⟩, hrest⟩ := h
    refine Prog.check_sound fs _ ?_ hrest
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · have hso : f.structOk = true := by
        unfold Fn.check at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1
      have hst := Fn.structOk_spec hso
      refine f.check_sound c T hc hnp (fun k hk => Dom.mem_head (f.pcOf_mem hst hk)) ?_
      intro p hp
      have hq := List.all_eq_true.1 hcalls p hp
      cases hl : E.lookup p.1 with
      | none => rw [hl] at hq; cases hq
      | some q =>
      obtain ⟨σ, Dg⟩ := q
      rw [hl] at hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨⟨rfl, hap⟩, hal⟩ := hq
      exact ⟨hal, Dg, hE _ (lookup_mem hl), Generic.Typed.callee_sub_program (extent := (f.entry, 4 * f.size)) (lookup := fun pc => E.lookup pc) hp hl,
        fun j hj => Fn.apart_sound hap hj⟩
    · exact hE e he

/-- Theorem D for a program with no external functions. -/
theorem Prog.check_sound_closed {c : Code} {T : TokEnv} {fs : List Fn}
    (h : Prog.check c [] fs = true) : ∀ e ∈ Prog.env [] fs, Meets c e.2.2 e.1 T e.2.1 :=
  Prog.check_sound fs [] (by simp) h

end NoCompiler.Typed
