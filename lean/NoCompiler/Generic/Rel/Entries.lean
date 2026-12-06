import NoCompiler.Rel.Replacement.Checker.Gen

/-! Represent related concrete entry states in the shared Gen checker. -/
namespace NoCompiler.Generic.Rel

open NoCompiler.Rel
open NoCompiler.Rel.Gen

variable {Img DomT : Type} {M : Mach Img DomT}

/-- Shared slots refer to the left entry. Other slots refer to the right entry's own values. -/
def relatedRightEntry (X : Cert) (shared : List Nat) (entry : Word) : Side :=
  { X.rightEntry entry with regs := fun r => if r ∈ shared then .var r else .hv true r }

/-- The usual left-entry registers and split memories, with each entry's own local slots. -/
def relatedEnv (X : Cert) (s t : M.S) : Env :=
  startEnv (M := M) (splitEnv X s t) s t

structure RelatedEntry (X : Cert) (shared : List Nat) (entry : Word) (s t : M.S) : Prop where
  pc : M.pc t = entry
  live : M.live t
  xinit : M.xinit t
  registers : ∀ r ∈ shared, Gen.regN t r = Gen.regN s r
  memory : X.entryMemR = 0 → M.mem t = M.mem s

private theorem relatedEnv_leftMemory (X : Cert) (s t : M.S) :
    (relatedEnv X s t).m 0 = M.mem s :=
  splitEnv_m0 X s t

private theorem relatedEnv_rightMemory {X : Cert} {shared : List Nat} {entry : Word}
    {s t : M.S} (h : RelatedEntry X shared entry s t) :
    (relatedEnv X s t).m X.entryMemR = M.mem t := by
  change (splitEnv X s t).m X.entryMemR = M.mem t
  by_cases hz : X.entryMemR = 0
  · rw [hz, splitEnv_m0, h.memory hz]
  · simp [splitEnv, hz]

theorem relatedLeft_rep (ra : Nat) (X : Cert) (s t : M.S) (entry : Word)
    (hpc : M.pc s = entry) (hlive : M.live s) (hinit : M.xinit s) :
    Rep M ra (relatedEnv X s t) (entrySide entry) s := by
  refine ⟨hpc, hlive, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp [Gen.get, entrySide, relatedEnv, startEnv, splitEnv, Gen.regN, hr]
  · intro k _ hb
    simp [Gen.get, entrySide, Tm.isB] at hb
  · exact (relatedEnv_leftMemory X s t).symm
  · apply M.xrep_init _ _ _ hinit
    intro r hr
    refine ⟨(fun _ h => by cases h), ?_⟩
    simp [entrySide, relatedEnv, startEnv, splitEnv, Gen.regN, hr, show ¬r < 32 by omega]

theorem relatedRight_rep (ra : Nat) {X : Cert} {shared : List Nat} {entry : Word}
    {s t : M.S} (h : RelatedEntry X shared entry s t) :
    Rep M ra (relatedEnv X s t) (relatedRightEntry X shared entry) t := by
  have regs (r : Nat) : ((relatedRightEntry X shared entry).regs r).W (relatedEnv X s t) = Gen.regN t r := by
    by_cases hr : r ∈ shared
    · simp [relatedRightEntry, hr, relatedEnv, startEnv, splitEnv, ← h.registers r hr]
    · simp [relatedRightEntry, hr, relatedEnv, startEnv]
  refine ⟨h.pc, h.live, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [Gen.get, regs, Gen.regN, ite_eq_left hr]
  · intro k _ hb
    by_cases hk : 32 + k ∈ shared <;> simp [Gen.get, relatedRightEntry, hk, Tm.isB] at hb
  · exact (relatedEnv_rightMemory h).symm
  · apply M.xrep_init _ _ _ h.xinit
    intro r hr
    refine ⟨?_, ?_⟩
    · intro word hw
      by_cases hm : r ∈ shared <;> simp [relatedRightEntry, hm] at hw
    · rw [regs, Gen.regN, ite_eq_right (by omega), ite_eq_left hr]

/-- Verify the entry segment under agreement on the declared slots, then verify the same cuts. -/
def checkRelated (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (keep : List Reg)
    (cL : Img) (DL : DomT) (eL : Word) (cR : Img) (DR : DomT) (eR : Word)
    (X : Cert) (shared : List Nat) : Bool :=
  checkWithFrom I dec keep cL DL cR DR X (entrySide eL) (relatedRightEntry X shared eR)

/-- Related entries with a checked extension of the facts available at each segment end. -/
def checkRelatedUsing (I : Isa Img DomT) (dec : Path → Tm → Option Bool)
    (extend : Side → Side → Path → Path) (keep : List Reg)
    (cL : Img) (DL : DomT) (eL : Word) (cR : Img) (DR : DomT) (eR : Word)
    (X : Cert) (shared : List Nat) : Bool :=
  checkWithUsing I dec extend keep cL DL cR DR X (entrySide eL) (relatedRightEntry X shared eR)

theorem checkRelatedUsing_sound {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
    {Inv : Env → Prop} {extend : Side → Side → Path → Path}
    {keep : List Reg} {cL cR : Img} {DL DR : DomT} {eL eR : Word}
    {X : Cert} {shared : List Nat} {s t l r : M.S}
    (hI : Sym M I) (hdec : DecSound dec)
    (hc : checkRelatedUsing I dec extend keep cL DL eL cR DR eR X shared = true)
    (extendSound : ∀ ρ a b path, Inv ρ → path.Holds ρ → (extend a b path).Holds ρ)
    (preserve : ∀ (C : Cut) cr a b path (ρ : Env) (uL uR : M.S),
      C ∈ X.cuts → Inv ρ → path.Holds ρ → checkCut I dec C cr a b path = true →
      Inv (startEnv (M := M) (ρ.cutUsing (pin C cr a b) (C.memories a b)) uL uR))
    (hpc : M.pc s = eL) (hlive : M.live s) (hinit : M.xinit s)
    (hr : RelatedEntry X shared eR s t)
    (hretL : ¬ M.inDom DL (M.retPc (M.reg s I.ra)))
    (hretR : ¬ M.inDom DR (M.retPc (M.reg s I.ra)))
    (hretOk : M.retOk (M.reg s I.ra))
    (pre : ∀ fact ∈ X.pre, fact.B (relatedEnv X s t) = true)
    (initial : Inv (relatedEnv X s t))
    (runL : Core.Run (M.step cL) (M.inD DL) s l)
    (runR : Core.Run (M.step cR) (M.inD DR) t r) :
    FinalFrom keep I X.outs X.zone s l r (M.mem t) := by
  have regs (n : Nat) (hn : n < 32) : (relatedEnv X s t).w n = M.reg s n := by
    simp [relatedEnv, startEnv, splitEnv, Gen.regN, hn]
  have hra := regs I.ra hI.ra_lt
  have hctx : Ctx I (relatedEnv X s t) s DL DR X.entryMemR (M.mem t) :=
    ⟨hra ▸ hretL, hra ▸ hretR, hra ▸ hretOk, regs, rfl,
     fun _ => ⟨relatedEnv_leftMemory X s t, relatedEnv_rightMemory hr⟩⟩
  exact checkWith_sound_using hI hdec hc extendSound preserve hctx
    (relatedLeft_rep I.ra X s t eL hpc hlive hinit) (relatedRight_rep I.ra hr)
    rfl rfl (factsPath_holds pre) initial runL runR

theorem checkRelated_sound {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
    {keep : List Reg} {cL cR : Img} {DL DR : DomT} {eL eR : Word}
    {X : Cert} {shared : List Nat} {s t l r : M.S}
    (hI : Sym M I) (hdec : DecSound dec)
    (hc : checkRelated I dec keep cL DL eL cR DR eR X shared = true)
    (hpc : M.pc s = eL) (hlive : M.live s) (hinit : M.xinit s)
    (hr : RelatedEntry X shared eR s t)
    (hretL : ¬ M.inDom DL (M.retPc (M.reg s I.ra)))
    (hretR : ¬ M.inDom DR (M.retPc (M.reg s I.ra)))
    (hretOk : M.retOk (M.reg s I.ra))
    (pre : ∀ fact ∈ X.pre, fact.B (relatedEnv X s t) = true)
    (runL : Core.Run (M.step cL) (M.inD DL) s l)
    (runR : Core.Run (M.step cR) (M.inD DR) t r) :
    FinalFrom keep I X.outs X.zone s l r (M.mem t) :=
  checkRelatedUsing_sound (Inv := fun _ => True) (extend := fun _ _ path => path)
    hI hdec hc (fun _ _ _ _ _ hp => hp) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    hpc hlive hinit hr hretL hretR hretOk pre trivial runL runR

/-- The replacement-region contract for a certificate with related concrete entries. -/
def relatedRegionContract (keep : List Reg) (I : Isa Img DomT) (X : Cert)
    (DL DR : DomT) (eL eR : Word) (shared : List Nat) (PreR : M.S → Prop) :
    Core.RegionContract M.S where
  Rin s t :=
    M.pc s = eL ∧ M.live s ∧ M.xinit s ∧
    ¬ M.inDom DL (M.retPc (M.reg s I.ra)) ∧ ¬ M.inDom DR (M.retPc (M.reg s I.ra)) ∧
    M.retOk (M.reg s I.ra) ∧ RelatedEntry X shared eR s t ∧
    (∀ fact ∈ X.pre, fact.B (relatedEnv X s t) = true) ∧ PreR t
  Rout s t l r := FinalFrom keep I X.outs X.zone s l r (M.mem t)

/-- A checked related-entry certificate supplies partial refinement, and the caller supplies
    candidate totality under its unary precondition. -/
theorem regionRefines_of_checkRelated
    {I : Isa Img DomT} {dec : Path → Tm → Option Bool} {keep : List Reg}
    {cL cR : Img} {DL DR : DomT} {eL eR : Word} {X : Cert} {shared : List Nat}
    {PreR : M.S → Prop} (hI : Sym M I) (hdec : DecSound dec)
    (hck : checkRelated I dec keep cL DL eL cR DR eR X shared = true)
    (totR : ∀ t, PreR t → Core.Exec (M.step cR) (M.inD DR) (fun _ => True) t) :
    Core.RegionRefines (M.step cL) (M.step cR) (M.inD DL) (M.inD DR)
      (relatedRegionContract keep I X DL DR eL eR shared PreR) := by
  rintro s t ⟨hpc, hlive, hinit, hretL, hretR, hretOk, hentry, hpre, htotal⟩
  exact ⟨fun _ _ _ _ hl hr =>
    checkRelated_sound hI hdec hck hpc hlive hinit hentry hretL hretR hretOk hpre hl hr,
    fun _ => totR t htotal⟩

end NoCompiler.Generic.Rel
