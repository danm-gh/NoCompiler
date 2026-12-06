import NoCompiler.Rel.Checker.Gen.Sound

/-! Carry an unchanged concrete observation through relational segments. -/
namespace NoCompiler.Generic.Rel

open NoCompiler.Rel
open NoCompiler.Rel.Gen

variable {Img DomT : Type} {M : Mach Img DomT}

/-- Add an invariant to the states represented at entries, cuts and returns. -/
def withInvariant (M : Mach Img DomT) (Inv : M.S → Prop)
    (setPcInv : ∀ s p, Inv (M.setPc s p) ↔ Inv s) : Mach Img DomT :=
  { M with
    xrep := fun env regs s => M.xrep env regs s ∧ Inv s
    xinit := fun s => M.xinit s ∧ Inv s
    xrep_init := fun env regs s h hs => ⟨M.xrep_init env regs s h.1 hs, h.2⟩
    setPc_xrep := fun env regs s p =>
      and_congr (M.setPc_xrep env regs s p) (setPcInv s p)
    setPc_xinit := fun s p => and_congr (M.setPc_xinit s p) (setPcInv s p) }

theorem rep_withInvariant {Inv : M.S → Prop}
    {setPcInv : ∀ s p, Inv (M.setPc s p) ↔ Inv s}
    {ra : Nat} {ρ : Env} {side : Side} {s : M.S} :
    Rep (withInvariant M Inv setPcInv) ra ρ side s ↔ Rep M ra ρ side s ∧ Inv s := by
  constructor
  · rintro ⟨pc, live, regs, flags, mem, extra, inv⟩
    exact ⟨⟨pc, live, regs, flags, mem, extra⟩, inv⟩
  · rintro ⟨⟨pc, live, regs, flags, mem, extra⟩, inv⟩
    exact ⟨pc, live, regs, flags, mem, extra, inv⟩

/-- Whether a symbolic result exposes a successor that can reach the next segment. -/
def represented : Res → Prop
  | .next _ | .fork .. => True
  | .dead | .stuck => False

theorem sym_withInvariant {I : Isa Img DomT} (hI : Sym M I) {Inv : M.S → Prop}
    (setPcInv : ∀ s p, Inv (M.setPc s p) ↔ Inv s)
    (preserve : ∀ c ld ρ σ s t p,
      (∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ) →
      Rep M I.ra ρ σ s → σ.pc = some p → M.retOk (ρ.w I.ra) → ρ.u = M.uf →
      M.step c s t → represented (I.sym c ld p σ) → Inv s → Inv t) :
    Sym (withInvariant M Inv setPcInv) I where
  ra_lt := hI.ra_lt
  sp_lt := hI.sp_lt
  inDom_iff := hI.inDom_iff
  cutOk_sound := by
    intro ρ left right s t hc hl hr
    obtain ⟨hl, il⟩ := rep_withInvariant.mp hl
    obtain ⟨hr, ir⟩ := rep_withInvariant.mp hr
    obtain ⟨hL, hR⟩ := hI.cutOk_sound ρ left right s t hc hl hr
    exact ⟨⟨hL, il⟩, ⟨hR, ir⟩⟩
  sound := by
    intro c ld ρ σ s t p hl hs hp hret huf hr
    obtain ⟨hs, hinv⟩ := rep_withInvariant.mp hs
    have h := hI.sound c ld ρ σ s t p hl hs hp hret huf hr
    have keep : represented (I.sym c ld p σ) → Inv t :=
      fun next => preserve c ld ρ σ s t p hl hs hp hret huf hr next hinv
    cases hres : I.sym c ld p σ
    · simp only [hres, Covers] at h ⊢
      exact rep_withInvariant.mpr ⟨h, keep (by simp [hres, represented])⟩
    · simp only [hres, Covers] at h ⊢
      have hinv' := keep (by simp [hres, represented])
      exact h.imp (fun h => ⟨h.1, rep_withInvariant.mpr ⟨h.2, hinv'⟩⟩)
        (fun h => ⟨h.1, rep_withInvariant.mpr ⟨h.2, hinv'⟩⟩)
    · simp [hres, Covers] at h
    · simp [Covers]

/-- A completed comparison preserves the invariant at both return states. -/
theorem finalWithInvariant {Inv : M.S → Prop}
    {setPcInv : ∀ s p, Inv (M.setPc s p) ↔ Inv s}
    {keep outs : List Reg} {I : Isa Img DomT} {zone : Nat}
    {s left right : M.S} {rightMem : Mem}
    (h : FinalFrom (M := withInvariant M Inv setPcInv) keep I outs zone s left right rightMem) :
    Inv left ∧ Inv right := by
  obtain ⟨_, _, _, _, _, ⟨_, hl⟩, ⟨_, hr⟩⟩ := h
  exact ⟨hl, hr⟩

end NoCompiler.Generic.Rel
