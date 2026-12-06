import NoCompiler.Typed.Checker.Soundness.Rank
import NoCompiler.Generic.TypedScalar

/-
Changing the valuation where a type does not look: fresh variables (above `maxVar`)
can be set freely without disturbing the invariant.
-/
namespace NoCompiler.Typed

namespace STy

theorem capMaxVar_bytes {c : HCap} {b : BytesCap} (hk : c.cap.kind = .bytes b) :
    capMaxVar c = max c.cap.guard.maxVar
      (max b.base.maxVar (max b.len.maxVar (b.fields.foldr (fun f m => max f.ty.maxVar m) 0))) := by
  simp [capMaxVar, hk]

theorem regsMaxVar_le (S : STy) : S.toTy.regsMaxVar ≤ S.maxVar := by
  unfold maxVar Generic.Typed.Ty.regsMaxVar; omega

theorem factsMaxVar_le (S : STy) : S.toTy.factsMaxVar ≤ S.maxVar := by
  unfold maxVar Generic.Typed.Ty.factsMaxVar; omega

theorem le_maxVar_reg {S : STy} {p : Reg × IExpr} (hp : p ∈ S.regs) : p.2.maxVar ≤ S.maxVar :=
  Nat.le_trans (Generic.Typed.Ty.le_regsMaxVar (S := S.toTy) hp) S.regsMaxVar_le

theorem le_maxVar_fact {S : STy} {p : Constr} (hp : p ∈ S.facts) : p.maxVar ≤ S.maxVar :=
  Nat.le_trans (Generic.Typed.Ty.le_factsMaxVar (S := S.toTy) hp) S.factsMaxVar_le

theorem le_maxVar_slot {S : STy} {p : Nat × IExpr} (hp : p ∈ S.slots) : p.2.maxVar ≤ S.maxVar := by
  unfold maxVar; have := foldr_max_le (fun p : Nat × IExpr => p.2.maxVar) _ p hp; omega

theorem le_maxVar_cap {S : STy} {c : HCap} (hc : c ∈ S.caps) : capMaxVar c ≤ S.maxVar := by
  unfold maxVar; have := foldr_max_le capMaxVar _ c hc; omega

end STy


/-- A field depends on the valuation only through its range's base and length and its value. -/
theorem field_holds_congr {ι ι' : Val} {m : Word → Byte} {b : BytesCap} {fd : Field}
    (hb : b.base.eval ι' = b.base.eval ι) (hl : b.len.eval ι' = b.len.eval ι)
    (ht : fd.ty.eval ι' = fd.ty.eval ι) (h : Cap.Field.holds ι' m b fd) :
    Cap.Field.holds ι m b fd := by
  unfold Cap.Field.holds at h ⊢
  simp only [HasInt] at h ⊢
  rw [← hb, ← hl, ← ht]; exact h

/-- A capability's meaning depends only on the variables it mentions. -/
theorem Cap.congr {T : TokEnv} {ι ι' : Val} {F : TokFp} {c : HCap}
    (h : ∀ x ≤ STy.capMaxVar c, ι x = ι' x) :
    (∀ x, c.cap.fp ι F x ↔ c.cap.fp ι' F x) ∧ (∀ m, c.cap.valid T ι F m ↔ c.cap.valid T ι' F m) := by
  have hg : c.cap.guard.eval ι = c.cap.guard.eval ι' :=
    Constr.eval_congr _ (fun x hx => h x (by
      unfold STy.capMaxVar; exact Nat.le_trans (Constr.le_maxVar (x := x) hx) (Nat.le_max_left _ _)))
  cases hk : c.cap.kind with
  | token t =>
    refine ⟨fun x => ?_, fun m => ?_⟩
    · simp [Cap.fp, Cap.regions, hk, hg]
    · simp [Cap.valid, hk, Constr.holds, hg]
  | bytes b =>
    have hcm := STy.capMaxVar_bytes hk
    have hm : ∀ x : Nat, (x ∈ b.base.vars ∨ x ∈ b.len.vars) → ι x = ι' x := by
      intro x hx; apply h
      rcases hx with hx | hx
      · have := IExpr.le_maxVar hx; omega
      · have := IExpr.le_maxVar hx; omega
    have hb := IExpr.eval_congr b.base (fun x hx => hm x (.inl hx))
    have hl := IExpr.eval_congr b.len (fun x hx => hm x (.inr hx))
    have hf : ∀ fd ∈ b.fields, ∀ x : Nat, x ∈ fd.ty.vars → ι x = ι' x := by
      intro fd hfd x hx; apply h
      have h1 := IExpr.le_maxVar hx
      have h2 := foldr_max_le (fun f : Field => f.ty.maxVar) _ fd hfd
      omega
    refine ⟨fun x => ?_, fun m => ?_⟩
    · simp [Cap.fp, Cap.regions, hk, hg, BytesCap.region, hb, hl]
    · simp only [Cap.valid, hk, Constr.holds, hg, hb, hl]
      constructor
      · intro hv hg'
        obtain ⟨a, b', c', d, u⟩ := hv hg'
        refine ⟨a, b', c', fun fd hfd => ?_, fun hh => by simpa [BytesCap.region, hb, hl] using u hh⟩
        exact field_holds_congr hb hl (IExpr.eval_congr _ (hf fd hfd)) (d fd hfd)
      · intro hv hg'
        obtain ⟨a, b', c', d, u⟩ := hv hg'
        refine ⟨a, b', c', fun fd hfd => ?_, fun hh => by simpa [BytesCap.region, hb, hl] using u hh⟩
        exact field_holds_congr hb.symm hl.symm (IExpr.eval_congr _ (hf fd hfd)).symm (d fd hfd)

/-- The invariant depends on the valuation only at the type's variables and the
    protected ones. -/
theorem Inv.congr {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val} {S : STy}
    {s : State} {ι ι' : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F)
    (h : ∀ x ≤ S.maxVar, ι' x = ι x) (hp : ∀ x ∈ f.protectedVars, ι' x = ι x) :
    Inv f T P s0 ι0 S s ι' F := by
  have hcap : ∀ c ∈ S.caps, (∀ x, c.cap.fp ι F x ↔ c.cap.fp ι' F x) ∧
      (∀ m, c.cap.valid T ι F m ↔ c.cap.valid T ι' F m) := fun c hc =>
    Cap.congr (fun x hx => (h x (Nat.le_trans hx (STy.le_maxVar_cap hc))).symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hI.ids, hI.sp, hI.live, hI.depth, ?_, hI.stackW, hI.spAl,
    hI.stackLe⟩
  · exact Generic.Typed.FactsHold.congr (S := S.toTy) hI.facts
      (fun x hx => (h x (Nat.le_trans hx S.factsMaxVar_le)).symm)
  · exact Generic.Typed.RegsHold.congr (S := S.toTy) hI.regs
      (fun x hx => (h x (Nat.le_trans hx S.regsMaxVar_le)).symm)
  · intro x hx; rw [hp x hx]; exact hI.prot x hx
  · intro c hc; exact ((hcap c hc).2 _).1 (hI.valid c hc)
  · intro c hc d hd hne hex x hx hy
    exact hI.sep c hc d hd hne hex x (((hcap c hc).1 x).2 hx) (((hcap d hd).1 x).2 hy)
  · intro c hc x hx; exact hI.stack c hc x (((hcap c hc).1 x).2 hx)
  · intro c hc x hx; exact hI.perm c hc x (((hcap c hc).1 x).2 hx)
  · intro p hp'
    obtain ⟨h1, h3, h2⟩ := hI.slots p hp'
    exact ⟨h1, h3, h2.of_eq (IExpr.eval_congr_max
      (fun x hx => (h x (Nat.le_trans hx (STy.le_maxVar_slot hp'))).symm))⟩

end NoCompiler.Typed
