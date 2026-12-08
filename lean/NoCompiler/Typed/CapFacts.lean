import NoCompiler.Generic.TypedScalar
import NoCompiler.Typed.Checker.Presburger

/-
Facts about capabilities that speak of valuations, footprints and memories only, not of a
machine or a checker's types: shared by the RV64 and AArch64 checker proofs (the return rule's
`give`, the call rule's capabilities).
-/
namespace NoCompiler.Typed

/-- A field depends on the valuation only through its range's base and length and its value. -/
theorem field_holds_congr {ι ι' : Val} {m : Word → Byte} {b : BytesCap} {fd : Field}
    (hb : b.base.eval ι' = b.base.eval ι) (hl : b.len.eval ι' = b.len.eval ι)
    (ht : fd.ty.eval ι' = fd.ty.eval ι) (h : Cap.Field.holds ι' m b fd) :
    Cap.Field.holds ι m b fd := by
  unfold Cap.Field.holds at h ⊢
  simp only [HasInt] at h ⊢
  rw [← hb, ← hl, ← ht]; exact h

/-- A capability's meaning depends only on the variables it mentions. -/
theorem Cap.congr_vars {ι ι' : Val} {F : TokFp} {c : Cap} (h : ∀ x ∈ c.vars, ι x = ι' x) :
    (∀ x, c.fp ι F x ↔ c.fp ι' F x) ∧ (∀ m, c.valid T ι F m ↔ c.valid T ι' F m) := by
  have hg : c.guard.eval ι = c.guard.eval ι' :=
    Constr.eval_congr _ (fun x hx => h x (by simp [Cap.vars, hx]))
  cases hk : c.kind with
  | token t =>
    refine ⟨fun x => ?_, fun m => ?_⟩
    · simp [Cap.fp, Cap.regions, hk, hg]
    · simp [Cap.valid, hk, Constr.holds, hg]
  | bytes b =>
    have hv : ∀ x, x ∈ b.base.vars ++ b.len.vars ++ b.fields.flatMap (·.ty.vars) → ι x = ι' x := by
      intro x hx; apply h; simp only [Cap.vars, hk, List.mem_append]; exact .inr (by simpa only [List.mem_append] using hx)
    have hb := IExpr.eval_congr b.base (fun x hx => hv x (by simp [hx]))
    have hl := IExpr.eval_congr b.len (fun x hx => hv x (by simp [hx]))
    have hf : ∀ fd ∈ b.fields, ∀ x ∈ fd.ty.vars, ι x = ι' x := by
      intro fd hfd x hx; apply hv
      simp only [List.mem_append, List.mem_flatMap]; exact .inr ⟨fd, hfd, hx⟩
    refine ⟨fun x => ?_, fun m => ?_⟩
    · simp [Cap.fp, Cap.regions, hk, hg, BytesCap.region, hb, hl]
    · simp only [Cap.valid, hk, Constr.holds, hg, hb, hl]
      constructor
      · intro hv' hg'
        obtain ⟨a, b', c', d, u⟩ := hv' hg'
        refine ⟨a, b', c', fun fd hfd => ?_, fun hh => by simpa [BytesCap.region, hb, hl] using u hh⟩
        exact field_holds_congr hb hl (IExpr.eval_congr _ (hf fd hfd)) (d fd hfd)
      · intro hv' hg'
        obtain ⟨a, b', c', d, u⟩ := hv' hg'
        refine ⟨a, b', c', fun fd hfd => ?_, fun hh => by simpa [BytesCap.region, hb, hl] using u hh⟩
        exact field_holds_congr hb.symm hl.symm (IExpr.eval_congr _ (hf fd hfd)).symm (d fd hfd)

theorem Cap.fp_bytes_F {c : Cap} {b : BytesCap} (hk : c.kind = .bytes b) (ι : Val) (F F' : TokFp) :
    c.fp ι F = c.fp ι F' := by
  unfold Cap.fp Cap.regions; rw [hk]

theorem nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup) {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) (e : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a r ih =>
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => simp at e; exact absurd (e ▸ List.getElem_mem _) h.1
    | succ i =>
      cases j with
      | zero => simp at e; exact absurd (e ▸ List.getElem_mem _) h.1
      | succ j => simp at e; exact congrArg (· + 1) (ih h.2 (by simpa using hi) (by simpa using hj) e)

theorem Borrow.exitCap_fp (b : Borrow) (ι : Val) (F : TokFp) : b.exitCap.fp ι F = b.cap.fp ι F := by
  unfold Borrow.exitCap
  split
  · rename_i x hx
    funext y
    unfold Cap.fp Cap.regions
    simp only [hx]
    rfl
  · rfl

/-- A whole unguarded byte range without fields is determined by its base and length: two such
    capabilities with the same `heap` flag and equal base and length (each under its valuation)
    have the same footprint and validity. -/
theorem Cap.bytes_eval_congr {T : TokEnv} {ι ι' : Val} {F : TokFp} {c d : Cap} {x y : BytesCap}
    (hc : c.kind = .bytes x) (hd : d.kind = .bytes y) (hcg : c.guard = .tt) (hdg : d.guard = .tt)
    (hxf : x.fields = []) (hyf : y.fields = []) (hh : x.heap = y.heap)
    (hb : x.base.eval ι = y.base.eval ι') (hl : x.len.eval ι = y.len.eval ι') :
    (∀ z, c.fp ι F z ↔ d.fp ι' F z) ∧ (∀ m, c.valid T ι F m ↔ d.valid T ι' F m) := by
  have hr : x.region ι = y.region ι' := by simp [BytesCap.region, hb, hl]
  refine ⟨fun z => ?_, fun m => ?_⟩
  · simp [Cap.fp, Cap.regions, hc, hd, hcg, hdg, Constr.eval, hr]
  · simp [Cap.valid, hc, hd, hcg, hdg, Constr.holds, Constr.eval, hxf, hyf, hb, hl, hh, hr]

end NoCompiler.Typed
