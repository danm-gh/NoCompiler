import NoCompiler.Rel.TypeGuided
import NoCompiler.Armv7em.Rel.Main
import NoCompiler.Armv7em.Sound.Main

/-!
# Thumb-2 typed facts at cuts: the adapter to the shared view

docs/rel/type-guided.md. The Thumb-2 instance of the shared type-guided layer
(`Rel/TypeView.lean`, `Rel/TypeGuided.lean`). The adapter is thin:

* `tyView`: a Thumb-2 point type (`Armv7em.Ty`) as a `TyView` of width 32 (`int32(e)` is `e`
  modulo `2^32`; the relational checker holds the registers zero-extended). The signature's
  constraint over its parameters is added, as for AArch64.
* `tyView_holds`: the typed invariant `Holds` at a state gives the view's content.
* `viewAt`: the view at a pc (points are found by their mixed-width offsets).

The rest is shared: `checkU` is `Gen.checkWithU` on the Thumb-2 instance, `checkWithU_sound'`
proves it under `PreU` (the certificate's entry facts and `Gen.UniFromG`), and the facts are
checked against the views by `Gen.uniOkG`.
-/
namespace NoCompiler.Armv7em.Rel
open NoCompiler
open NoCompiler.Rel
open NoCompiler.Typed (Constr Val)

/-- The view of a point type of `f`. -/
def tyView (f : Fn) (S : Ty) : TyView where
  width := 32
  regs := S.regs.map fun p => (p.1.val, p.2)
  -- the signature's constraint over its parameters holds throughout (they are never rebound)
  facts := S.facts ++ (if f.sig.pre.vars.all (f.sig.params.contains ·) then [f.sig.pre] else [])
  ent := f.regVar.map fun p => (p.1.val, p.2)

theorem genRegN_reg4 (prof : Profile) (s : State) (r : Reg4) (hr : r ≠ Reg4.pc) :
    Rel.Gen.regN (M := mach prof) s r.val = (s.reg r).zeroExtend 64 := by
  have h15 : r.val < 15 := by
    have := r.isLt
    rcases Nat.lt_or_ge r.val 15 with h | h
    · exact h
    · exact absurd (Fin.ext (by simp [Reg4.pc]; omega)) hr
  have h32 : r.val < 32 := by omega
  simp only [Rel.Gen.regN, h32, ↓reduceIte]
  exact regN_reg4 s r h15

theorem toNat_zeroExtend32 (x : Word32) : (x.zeroExtend 64).toNat = x.toNat := by
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

/-- The typed invariant at a state gives the view's content over the entry registers (`E.s0`)
    and the registers of the state. -/
theorem tyView_holds {prof : Profile} {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (sf : StructFacts f) (hnoPc : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc) (hpre : f.sig.pre.holds E.ιp)
    (h : Holds f E S s ι) :
    (tyView f S).Holds (Rel.Gen.regN (M := mach prof) E.s0) (Rel.Gen.regN (M := mach prof) s) ι where
  facts c hc := by
    rcases List.mem_append.1 hc with hc | hc
    · exact h.facts c hc
    · split at hc
      · rename_i hv
        simp only [List.mem_singleton] at hc
        subst hc
        unfold Constr.holds at hpre ⊢
        rw [Armv7em.Constr.eval_congr_vars _ (fun x hx => ?_)]
        · exact hpre
        · have hx' : x ∈ f.sig.params := by
            have := List.all_eq_true.1 hv x hx
            simpa using this
          rw [h.prot x (List.mem_append_left _ hx')]
          exact entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx'
      · cases hc
  regs p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := h.regs q hq
    unfold HasInt32 at this
    unfold HasIntW
    dsimp only [tyView]
    rw [genRegN_reg4 prof s q.1 (hnoPc q hq), toNat_zeroExtend32]
    exact this
  ent p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hprot : q.2 ∈ f.protectedVars := List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩)
    rw [h.prot q.2 hprot, entryVal_reg sf.regVarNodup E.ιp E.s0 hq,
      genRegN_reg4 prof E.s0 q.1 (sf.noPc q hq), toNat_zeroExtend32]
    rfl
  caps c hc := by simp [tyView] at hc
  sep c hc := by simp [tyView] at hc

/-- The index of the point of `f` at `pc`. -/
def pointAt (f : Fn) (pc : Word) : Option Nat :=
  (List.range f.size).find? fun k => (f.pcOf k).zeroExtend 64 == pc

/-- The view of the type at `pc`, if `pc` is a point of `f`. -/
def viewAt (f : Fn) (pc : Word) : Option TyView :=
  match pointAt f pc with
  | some k => (f.tyAt k).map (tyView f)
  | none => none

theorem viewAt_some {f : Fn} {pc : Word} {V : TyView} (h : viewAt f pc = some V) :
    ∃ k S, k < f.size ∧ (f.pcOf k).zeroExtend 64 = pc ∧ f.tyAt k = some S ∧ V = tyView f S := by
  unfold viewAt at h
  split at h
  · rename_i k hk
    unfold pointAt at hk
    have hmem := List.mem_of_find?_eq_some hk
    have hpc := List.find?_some hk
    cases hS : f.tyAt k with
    | none => rw [hS] at h; cases h
    | some S =>
      rw [hS] at h; cases h
      exact ⟨k, S, List.mem_range.1 hmem, by simpa using hpc, hS, rfl⟩
  · cases h

/-- Every cut's unary facts follow from the types at its points. -/
def uniOkWith (fL fR : Fn) (X : Cert) : Bool :=
  Rel.Gen.uniOkG (viewAt fL) (viewAt fR) X

/-- The Thumb-2 checker with the cuts' unary facts assumed (`Gen.checkWithU`). -/
def checkU (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32) (cR : Code) (DR : Dom32)
    (eR : Addr32) (X : Cert) : Bool :=
  Rel.Gen.checkWithU (isa prof) (decArithWith (refutesT X.table X.search)) keepRegs
    cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X

/-- The same, with the table's refutations checked apart (`TableOk`). -/
def checkUV (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32) (cR : Code) (DR : Dom32)
    (eR : Addr32) (X : Cert) : Bool :=
  Rel.Gen.checkWithU (isa prof) (decArithWith (refutesV X.table)) keepRegs
    cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X

/-- The entry condition with the cuts' unary facts holding on the runs. -/
def PreU (prof : Profile) (cL : Code) (DL : Dom32) (cR : Code) (DR : Dom32) (eR : Addr32)
    (X : Cert) (s : State) : Prop :=
  Pre prof X s ∧ Rel.Gen.UniFromG (M := mach prof) X cL DL cR DR s (s.setPc eR)

private theorem pow32_lt_pow64' : (2 ^ 32 : Nat) < 2 ^ 64 := by decide

theorem checkWithU_sound' {prof : Profile} {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : Rel.Gen.checkWithU (isa prof) dec keepRegs cL DL (eL.zeroExtend 64) cR DR
      (eR.zeroExtend 64) X = true) :
    PartialEquiv prof cL DL eL cR DR eR (PreU prof cL DL cR DR eR X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre, huni⟩ hrL hrR
  apply final_eq hent.spNoWrap
  have hpc' : (mach prof).pc s = eL.zeroExtend 64 := congrArg (BitVec.zeroExtend 64) hpc
  have hretOk : (mach prof).retOk ((mach prof).reg s (isa prof).ra) := by
    dsimp only [mach, isa, retOk32]
    rw [regN_reg4 s Reg4.lr (by decide)]
    refine ⟨?_, ?_⟩
    · have hlt := (s.reg Reg4.lr).isLt
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans hlt pow32_lt_pow64')]
      exact hent.lrNotExc
    · simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (0 : Nat) < 64 by decide,
        decide_true, Bool.true_and, hent.lrThumb]
  have hretL : ¬ (mach prof).inDom DL ((mach prof).retPc ((mach prof).reg s (isa prof).ra)) := by
    intro ⟨_, hmem⟩
    dsimp only [mach, isa] at hmem
    rw [regN_reg4 s Reg4.lr (by decide), returnPc_eq] at hmem
    exact hent.retL hmem
  have hretR : ¬ (mach prof).inDom DR ((mach prof).retPc ((mach prof).reg s (isa prof).ra)) := by
    intro ⟨_, hmem⟩
    dsimp only [mach, isa] at hmem
    rw [regN_reg4 s Reg4.lr (by decide), returnPc_eq] at hmem
    exact hent.retR hmem
  have heR : (mach prof).pcValid (eR.zeroExtend 64) := by
    have := eR.isLt
    simp [mach, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans this pow32_lt_pow64')]
    exact this
  have hset : (mach prof).setPc s (eR.zeroExtend 64) = s.setPc eR := by simp [mach]
  have hrL' : Core.Run ((mach prof).step cL) ((mach prof).inD DL) s sL := by
    rw [← inD_eq_mach prof DL]; exact hrL
  have hrR' : Core.Run ((mach prof).step cR) ((mach prof).inD DR)
      ((mach prof).setPc s (eR.zeroExtend 64)) sR := by
    rw [← inD_eq_mach prof DR, hset]; exact hrR
  exact Rel.Gen.checkWithU_sound (M := mach prof) (sym_sound prof) hdec h s sL sR
    hpc' hent.live hretL hretR hretOk hpre (hset ▸ huni) hrL' hrR' hent.itClear heR

theorem checkU_sound {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : checkU prof cL DL eL cR DR eR X = true) :
    PartialEquiv prof cL DL eL cR DR eR (PreU prof cL DL cR DR eR X) (obsOf X) :=
  checkWithU_sound' (decArithWith_sound (refutesT_sound X.table X.search)) h

theorem checkUV_sound {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : checkUV prof cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    PartialEquiv prof cL DL eL cR DR eR (PreU prof cL DL cR DR eR X) (obsOf X) :=
  checkWithU_sound' (decArithWith_sound (refutesV_sound ht)) h

end NoCompiler.Armv7em.Rel
