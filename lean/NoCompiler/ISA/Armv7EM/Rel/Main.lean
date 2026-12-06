import NoCompiler.Rel.Checker.TypedPointView
import NoCompiler.Rel.Checker.TypeGuided
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Point
import NoCompiler.ISA.Armv7EM.Rel.Sound
import NoCompiler.ISA.Armv7EM.Rel.Spec
import NoCompiler.ISA.Armv7EM.Typed.Sem
import NoCompiler.Rel.Checker.Soundness

/-!
# The ARMv7E-M / Thumb-2 relational theorems

* `sym_sound` (in `Sound.lean`): the ARMv7E-M symbolic step represents `Armv7em.Step prof c Perm32.top`
  (`Rel.Gen.Sym`).
* `check` / `checkV`: shared `Rel.Gen.checkWith` instantiated with `Armv7em.Rel.isa prof` and
  AAPCS32 callee-saved registers (`r4..r11`, `sp`).
* `check_sound` / `checkV_sound`: an accepted certificate proves `Armv7em.Rel.PartialEquiv`.
* `equiv_of_exec` / `equiv_of_meets`: lifts `PartialEquiv` with both sides' unary termination and
  permission-checked safety (`Armv7em.Exec` / `Armv7em.Meets`) to total equivalence via
  `Core.equiv_of_exec`.
-/
namespace NoCompiler.Armv7em.Rel

open NoCompiler
open NoCompiler.Rel

/-- AAPCS32 callee-saved registers embedded into the shared 0..31 `NoCompiler.Reg` numbering. -/
def keepRegs : List NoCompiler.Reg :=
  preservedRegs.map fun r => ⟨r.val, by omega⟩

/-- The ARMv7E-M relational checker: the shared `Rel.Gen.checkWith` with the ARMv7E-M symbolic step
    for architectural profile `prof`, path + Presburger arithmetic decision procedure, and AAPCS32
    callee-saved registers checked at every return. -/
def check (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) : Bool :=
  Rel.Gen.checkWith (isa prof) (decArithWith (refutesT X.table X.search)) keepRegs
    cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X

/-- The same, with the table's refutations checked apart (`TableOk`). -/
def checkV (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) : Bool :=
  Rel.Gen.checkWith (isa prof) (decArithWith (refutesV X.table)) keepRegs
    cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X

/-- Certificate entry facts on an ARMv7E-M entry state (`var r` is zero-extended core register
    `r0..r14`, `mvar 0` is `embedMem s.mem`). -/
def Pre (prof : Profile) (X : Cert) (s : State) : Prop :=
  Rel.Gen.Pre (M := mach prof) X s

/-- Observation specification induced by a relational certificate `X`. -/
def obsOf (X : Cert) : Obs :=
  ⟨X.outs.filterMap fun r => if h : r.val < 15 then some ⟨r.val, by omega⟩ else none, X.zone⟩

theorem zeroExtend_inj32 {x y : Word32} (h : x.zeroExtend 64 = y.zeroExtend 64) : x = y := by
  have := congrArg (BitVec.truncate 32) h
  simpa [truncate_zeroExtend_eq] using this

private theorem pow32_lt_pow64 : (2 ^ 32 : Nat) < 2 ^ 64 := by decide

theorem regN_reg4 (s : State) (r : Reg4) (hr : r.val < 15) :
    regN s r.val = (s.reg r).zeroExtend 64 := by
  have hne : r ≠ Reg4.pc := fun e => by subst e; simp at hr
  simp only [regN, hr, ↓reduceDIte, State.reg, hne, ↓reduceIte]

theorem inD_eq_mach (prof : Profile) (D : Dom32) :
    InD D = (mach prof).inD D := by
  funext s
  apply propext
  constructor
  · intro ⟨hm, hl⟩
    have hlt : (s.pc.zeroExtend 64).toNat < 2 ^ 32 := by
      have := s.pc.isLt
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans this pow32_lt_pow64)]
      exact this
    exact ⟨⟨hlt, by simpa [mach, truncate_zeroExtend_eq] using hm⟩, hl⟩
  · intro ⟨⟨_, hm⟩, hl⟩
    exact ⟨by simpa [mach, truncate_zeroExtend_eq] using hm, hl⟩

theorem returnPc_eq (lr : Word32) :
    (retPc32 (lr.zeroExtend 64)).truncate 32 = returnPc lr := by
  unfold retPc32 returnPc
  have hm1 : (0xFFFFFFFE#32 : Word32) = ~~~(1#32) := by decide
  have hm2 : (0xFFFFFFFE#64 : Word) = (~~~(1#32)).setWidth 64 := by decide
  rw [hm1, hm2]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, show i < 64 by omega, decide_true, Bool.true_and]

private theorem zone_mem_stack {sp x : Addr32} {z : Nat} (hz : z ≤ sp.toNat)
    (h : (zoneRegion (sp.zeroExtend 64) z).mem (x.zeroExtend 64)) :
    (Shared.Region.mk (sp - BitVec.ofNat 32 z) z).mem x := by
  have hsp := sp.isLt
  have hx := x.isLt
  have hsp64 : sp.toNat < 2 ^ 64 := Nat.lt_trans hsp (by decide)
  have hx64 : x.toNat < 2 ^ 64 := Nat.lt_trans hx (by decide)
  have hz64 : z < 2 ^ 64 := by omega
  have hb64 : (sp.zeroExtend 64 - BitVec.ofNat 64 z).toNat = sp.toNat - z := by
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hsp64, Nat.mod_eq_of_lt hz64]
    omega
  have hb32 : (sp - BitVec.ofNat 32 z).toNat = sp.toNat - z := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z < 2 ^ 32 by omega)]
    omega
  unfold zoneRegion Shared.Region.mem at h
  unfold Shared.Region.mem
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx64, hb64] at h
  simp only [BitVec.toNat_sub, hb32]
  omega

theorem final_eq {prof : Profile} {X : Cert} {s sL sR : State} (hsp : X.zone ≤ (s.reg Reg4.sp).toNat)
    (h : Rel.Gen.Final (M := mach prof) keepRegs (isa prof) X.outs X.zone s sL sR) :
    (obsOf X).Eq s sL sR := by
  obtain ⟨hpc, hL, hR, hregs, hmem, hxL, hxR⟩ := h
  refine ⟨zeroExtend_inj32 hpc, hL.trans hR.symm, hxL, hxR, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.1 hr with hrOut | hrPres
    · simp only [obsOf, List.mem_filterMap] at hrOut
      obtain ⟨q, hq, hqEq⟩ := hrOut
      by_cases hq15 : q.val < 15
      · simp only [hq15, ↓reduceDIte, Option.some.injEq] at hqEq
        subst hqEq
        have heq := hregs q (List.mem_append_left _ hq)
        have heq' : regN sL q.val = regN sR q.val := heq
        rw [regN_reg4 sL ⟨q.val, by omega⟩ hq15, regN_reg4 sR ⟨q.val, by omega⟩ hq15] at heq'
        exact zeroExtend_inj32 heq'
      · simp [hq15] at hqEq
    · have hr15 : r.val < 15 := by
        simp only [preservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hrPres
        rcases hrPres with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hq : (⟨r.val, by omega⟩ : NoCompiler.Reg) ∈ keepRegs :=
        List.mem_map.2 ⟨r, hrPres, rfl⟩
      have heq := hregs ⟨r.val, by omega⟩ (List.mem_append_right _ hq)
      simp only [mach, regN_reg4 _ r hr15] at heq
      exact zeroExtend_inj32 heq
  · intro x hx
    have hnotz : ¬ (zoneRegion ((mach prof).reg s (isa prof).sp) X.zone).mem (x.zeroExtend 64) := by
      intro hz
      have hregSp : (mach prof).reg s (isa prof).sp = (s.reg Reg4.sp).zeroExtend 64 := rfl
      rw [hregSp] at hz
      exact hx (zone_mem_stack hsp hz)
    have hm := hmem (x.zeroExtend 64) hnotz
    have hxlt : (x.zeroExtend 64).toNat < 2 ^ 32 := by
      have := x.isLt
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans this (by decide : 2 ^ 32 < 2 ^ 64))]
      exact this
    simp only [mach, embedMem, hxlt, ↓reduceIte, truncate_zeroExtend_eq] at hm
    exact hm

theorem checkWith_sound {prof : Profile} {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : Rel.Gen.checkWith (isa prof) dec keepRegs cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X = true) :
    PartialEquiv prof cL DL eL cR DR eR (Pre prof X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  apply final_eq hent.spNoWrap
  have hpc' : (mach prof).pc s = eL.zeroExtend 64 := congrArg (BitVec.zeroExtend 64) hpc
  have hretOk : (mach prof).retOk ((mach prof).reg s (isa prof).ra) := by
    dsimp only [mach, isa, retOk32]
    rw [regN_reg4 s Reg4.lr (by decide)]
    refine ⟨?_, ?_⟩
    · have hlt := (s.reg Reg4.lr).isLt
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans hlt pow32_lt_pow64)]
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
    simp [mach, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans this pow32_lt_pow64)]
    exact this
  have hrL' : Core.Run ((mach prof).step cL) ((mach prof).inD DL) s sL := by
    rw [← inD_eq_mach prof DL]; exact hrL
  have hrR' : Core.Run ((mach prof).step cR) ((mach prof).inD DR) ((mach prof).setPc s (eR.zeroExtend 64)) sR := by
    have hset : (mach prof).setPc s (eR.zeroExtend 64) = s.setPc eR := by simp [mach]
    rw [← inD_eq_mach prof DR, hset]; exact hrR
  exact Rel.Gen.checkWith_sound (M := mach prof) (sym_sound prof) hdec h s sL sR
    hpc' hent.live hretL hretR hretOk hpre hrL' hrR' hent.itClear heR

/-- **Soundness**: an accepted ARMv7E-M relational certificate proves `PartialEquiv` on all entry
    states satisfying `RelEntry` and the certificate's entry facts `Pre`. -/
theorem check_sound {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : check prof cL DL eL cR DR eR X = true) :
    PartialEquiv prof cL DL eL cR DR eR (Pre prof X) (obsOf X) :=
  checkWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

/-- Soundness for `checkV` with separately checked refutation table `TableOk`. -/
theorem checkV_sound {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    (h : checkV prof cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    PartialEquiv prof cL DL eL cR DR eR (Pre prof X) (obsOf X) :=
  checkWith_sound (decArithWith_sound (refutesV_sound ht)) h

/-! ## Lifting partial equivalence with unary termination / permission-checked safety -/

private theorem perm32_le_top (P : Perm32) : P.le Perm32.top :=
  ⟨fun x _ => Perm32.top_readable x, fun x _ => Perm32.top_writable x⟩

/-- **Total equivalence from unary `Exec` on both sides.** Combines permission-checked terminating
    executions `Exec prof cL PL DL QL s` and `Exec prof cR PR DR QR (s.setPc eR)` with
    `PartialEquiv` via `Core.equiv_of_exec`. -/
theorem equiv_of_exec {prof : Profile} {cL cR : Code} {PL PR : Perm32} {DL DR : Dom32}
    {eL eR : Addr32} {pre : State → Prop} {o : Obs} {QL QR : State → State → Prop}
    (hpe : PartialEquiv prof cL DL eL cR DR eR pre o)
    (s : State)
    (xL : Exec prof cL PL DL (QL s) s)
    (xR : Exec prof cR PR DR (QR (s.setPc eR)) (s.setPc eR))
    (hpc : s.pc = eL) (hent : RelEntry DL DR o.zone s) (hpre : pre s) :
    (∃ sL sR, Run prof cL DL s sL ∧ Run prof cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run prof cL DL s sL → QL s sL) ∧
    (∀ sR, Run prof cR DR (s.setPc eR) sR → QR (s.setPc eR) sR) ∧
    (∀ sL sR, Run prof cL DL s sL → Run prof cR DR (s.setPc eR) sR → o.Eq s sL sR) :=
  Core.equiv_of_exec
    (stepL := Step prof cL Perm32.top) (stepR := Step prof cR Perm32.top)
    (stepL' := Step prof cL PL) (stepR' := Step prof cR PR)
    (inL := InD DL) (inR := InD DR)
    (pre := fun s => s.pc = eL ∧ RelEntry DL DR o.zone s ∧ pre s) (obs := o.Eq)
    (enterL := fun s => s) (enterR := fun s => s.setPc eR)
    (QL := QL) (QR := fun s s' => QR (s.setPc eR) s')
    (fun _ _ h => Step.mono (perm32_le_top PL) h) (fun _ _ _ h1 h2 => Step.restrict h1 h2)
    (fun _ _ h => Step.mono (perm32_le_top PR) h) (fun _ _ _ h1 h2 => Step.restrict h1 h2)
    hpe s xL xR ⟨hpc, hent, hpre⟩

/-- **Total equivalence from `Armv7em.Meets` on both sides** (e.g. from `Armv7em.Fn.check_sound`). -/
theorem equiv_of_meets {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32}
    {TL TR : TokEnv32} {σL σR : Typed.Sig} {pre : State → Prop} {o : Obs}
    (hL : Meets prof cL DL eL TL σL) (hR : Meets prof cR DR eR TR σR)
    (hpe : PartialEquiv prof cL DL eL cR DR eR pre o)
    (s : State) (a b : Typed.Val × TokFp32)
    (heL : Entry DL eL s) (hpL : (Sig32.spec σL TL).pre a s)
    (hkL : Protected cL ((Sig32.spec σL TL).perm a s))
    (heR : Entry DR eR (s.setPc eR)) (hpR : (Sig32.spec σR TR).pre b (s.setPc eR))
    (hkR : Protected cR ((Sig32.spec σR TR).perm b (s.setPc eR)))
    (hsp : o.zone ≤ (s.reg Reg4.sp).toNat) (hpre : pre s) :
    (∃ sL sR, Run prof cL DL s sL ∧ Run prof cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run prof cL DL s sL → (Sig32.spec σL TL).Done a s sL) ∧
    (∀ sR, Run prof cR DR (s.setPc eR) sR → (Sig32.spec σR TR).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run prof cL DL s sL → Run prof cR DR (s.setPc eR) sR → o.Eq s sL sR) := by
  have xL := hL a s heL hpL hkL
  have xR := hR b (s.setPc eR) heR hpR hkR
  have hent : RelEntry DL DR o.zone s :=
    ⟨heL.live, heL.itClear, heL.lrThumb, heL.lrNotExc, heL.retOutside,
      by simpa [State.setPc, State.reg] using heR.retOutside, hsp⟩
  exact equiv_of_exec hpe s xL xR heL.pc hent hpre

end NoCompiler.Armv7em.Rel

namespace NoCompiler.Armv7em.Rel
open NoCompiler
open NoCompiler.Rel
open NoCompiler.Typed (Constr Val)

/-- The view of a point type of `f`. -/
def tyView (f : Fn) (S : Ty) : TyView :=
  TyView.ofTyped 32 (·.val) S.toTy f.regVar (TyView.parameterFacts f.sig.params f.sig.pre)

private theorem reg4_lt15 {r : Reg4} (hr : r ≠ Reg4.pc) : r.val < 15 := by
  have := r.isLt
  rcases Nat.lt_or_ge r.val 15 with h | h
  · exact h
  · exact absurd (Fin.ext (by simp; omega)) hr

theorem genRegN_reg4 (prof : Profile) (s : State) (r : Reg4) (hr : r ≠ Reg4.pc) :
    Rel.Gen.regN (M := mach prof) s r.val = (s.reg r).zeroExtend 64 := by
  have h15 : r.val < 15 := reg4_lt15 hr
  have h32 : r.val < 32 := by omega
  simp only [Rel.Gen.regN, h32, ↓reduceIte]
  exact regN_reg4 s r h15

theorem toNat_zeroExtend32 (x : Word32) : (x.zeroExtend 64).toNat = x.toNat := by
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

/-- The typed invariant at a state gives the view's content over any entry register map `w`
    agreeing with `E.s0` on non-PC registers and the registers of the state. -/
theorem tyView_holds_of {prof : Profile} {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    {w : Nat → Word}
    (hw : ∀ r : Reg4, r ≠ Reg4.pc → (w r.val).toNat = (E.s0.reg r).toNat)
    (sf : StructFacts f) (hnoPc : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc) (hpre : f.sig.pre.holds E.ιp)
    (h : Holds f E S s ι) :
    (tyView f S).Holds w (Rel.Gen.regN (M := mach prof) s) ι := by
  apply TyView.ofTyped_holds (read := s.reg) h.regs
    (fun p hp => by rw [genRegN_reg4 prof s p.1 (hnoPc p hp), toNat_zeroExtend32])
    h.facts
  · apply TyView.parameterFacts_hold hpre
    intro x hx
    rw [h.prot x (List.mem_append_left _ hx)]
    exact entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx
  · intro p hp
    have hprot : p.2 ∈ f.protectedVars := List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    rw [h.prot p.2 hprot, entryVal_reg sf.regVarNodup E.ιp E.s0 hp, hw p.1 (sf.noPc p hp)]
    rfl

/-- The typed invariant at a state gives the view's content over the entry registers (`E.s0`)
    and the registers of the state. -/
theorem tyView_holds {prof : Profile} {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    (sf : StructFacts f) (hnoPc : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc) (hpre : f.sig.pre.holds E.ιp)
    (h : Holds f E S s ι) :
    (tyView f S).Holds (Rel.Gen.regN (M := mach prof) E.s0) (Rel.Gen.regN (M := mach prof) s) ι :=
  tyView_holds_of
    (fun r hr => by rw [genRegN_reg4 prof E.s0 r hr, toNat_zeroExtend32])
    sf hnoPc hpre h

/-- The index of the point of `f` at `pc`. -/
def pointAt (f : Fn) (pc : Word) : Option Nat :=
  (List.range f.size).find? fun k => (f.pcOf k).zeroExtend 64 == pc

/-- The view of the type at `pc`, if `pc` is a point of `f`. -/
def viewAt (f : Fn) : Word → Option TyView :=
  TyView.atIndex (pointAt f) f.tyAt (tyView f)

theorem viewAt_some {f : Fn} {pc : Word} {V : TyView} (h : viewAt f pc = some V) :
    ∃ k S, k < f.size ∧ (f.pcOf k).zeroExtend 64 = pc ∧ f.tyAt k = some S ∧ V = tyView f S := by
  obtain ⟨k, S, found, hS, eq⟩ := TyView.atIndex_some h
  unfold pointAt at found
  exact ⟨k, S, List.mem_range.1 (List.mem_of_find?_eq_some found),
    eq_of_beq (List.find?_some (p := fun k => (f.pcOf k).zeroExtend 64 == pc) found), hS, eq⟩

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

/-! ## Discharging `PointsHold` and `UniFromG` from `Armv7em.Fn.reach_inv` -/

/-- **The point types hold on the runs (leaf functions).** Every live state a run from a typed
    entry reaches at point `k` satisfies the type at `k`. -/
theorem reach_at {prof : Profile} {f : Fn} {c : Code} {D : Dom32}
    (h : f.check prof c = true) (hleaf : f.callees = [])
    (hD : Shared.Dom.sub [(f.entry, f.byteSize)] D)
    {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 u : State}
    (he : Entry D f.entry s0) (hpre : Sig32.Pre f.sig T ιp F s0)
    (hprot : Protected c ((Sig32.spec f.sig T).perm (ιp, F) s0))
    (hs : Core.Steps (Step prof c Perm32.top) (InD D) s0 u)
    (hlive : u.halted = false) {k : Nat} (hk : k < f.size) (hpc : u.pc = f.pcOf k) :
    ∃ S ι, f.tyAt k = some S ∧ Holds f ⟨T, ιp, F, s0⟩ S u ι := by
  have hst : f.structOk = true := by
    unfold Fn.check at h; simp only [Bool.and_eq_true] at h; exact h.1.1
  have sf := structOk_spec hst
  have hin : InD D u := ⟨hD _ (hpc ▸ pcOf_mem sf hk), hlive⟩
  obtain ⟨⟨k', ι⟩, hk', hpc', S, hS, hH⟩ := Fn.reach_inv h hleaf hD he hpre hprot hs hin
  have hkEq : k' = k := by
    have hidx : f.indexOfPc (f.pcOf k') = f.indexOfPc (f.pcOf k) := by
      rw [← hpc', hpc]
    rw [Fn.indexOfPc_pcOf sf hk', Fn.indexOfPc_pcOf sf hk] at hidx
    exact Option.some.inj hidx
  subst hkEq
  exact ⟨S, ι, hS, hH⟩

/-- The views of a checked leaf function hold on its runs (`Rel.Gen.PointsHold`). -/
theorem points_of_typed {prof : Profile} {f : Fn} {c : Code} {D : Dom32}
    (h : f.check prof c = true) (hleaf : f.callees = [])
    (hD : Shared.Dom.sub [(f.entry, f.byteSize)] D)
    {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 : State}
    (he : Entry D f.entry s0) (hpre : Sig32.Pre f.sig T ιp F s0)
    (hprot : Protected c ((Sig32.spec f.sig T).perm (ιp, F) s0))
    {w : Nat → Word}
    (hw : ∀ r : Reg4, r ≠ Reg4.pc → (w r.val).toNat = (s0.reg r).toNat) :
    Rel.Gen.PointsHold (M := mach prof) (viewAt f) c D s0 w := by
  have hst : f.structOk = true := by
    unfold Fn.check at h; simp only [Bool.and_eq_true] at h; exact h.1.1
  have sf := structOk_spec hst
  intro u hs hlive V hv
  obtain ⟨k, S, hk, hpk, hS, rfl⟩ := viewAt_some hv
  have hs' : Core.Steps (Step prof c Perm32.top) (InD D) s0 u := by
    rw [inD_eq_mach prof D]; exact hs
  have hpc : u.pc = f.pcOf k := (zeroExtend_inj32 hpk).symm
  obtain ⟨S', ι, hS', hH⟩ := reach_at h hleaf hD he hpre hprot hs' hlive hk hpc
  rw [hS] at hS'; cases hS'
  have hnoPc : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc := sf.tysNoPc (k, S) (lookup_mem hS)
  exact ⟨ι, tyView_holds_of hw sf hnoPc hpre.2.1 hH⟩

/-- **The cuts' unary facts from two checked leaf functions** (`Rel.Gen.UniFromG`),
    discharging the cut-fact premise of `checkU_sound` / `checkUV_sound`. -/
theorem uniFrom_of_typed {prof : Profile} {fL fR : Fn} {cL cR : Code} {DL DR : Dom32} {X : Cert}
    (hL : fL.check prof cL = true) (hR : fR.check prof cR = true)
    (hnL : fL.callees = []) (hnR : fR.callees = [])
    (hDL : Shared.Dom.sub [(fL.entry, fL.byteSize)] DL)
    (hDR : Shared.Dom.sub [(fR.entry, fR.byteSize)] DR)
    (hu : uniOkWith fL fR X = true)
    {TL TR : TokEnv32} {s : State} {a b : Val × TokFp32}
    (heL : Entry DL fL.entry s) (hpL : (Sig32.spec fL.sig TL).pre a s)
    (hkL : Protected cL ((Sig32.spec fL.sig TL).perm a s))
    (heR : Entry DR fR.entry (s.setPc fR.entry))
    (hpR : (Sig32.spec fR.sig TR).pre b (s.setPc fR.entry))
    (hkR : Protected cR ((Sig32.spec fR.sig TR).perm b (s.setPc fR.entry))) :
    Rel.Gen.UniFromG (M := mach prof) X cL DL cR DR s (s.setPc fR.entry) :=
  Rel.Gen.uniFromG_of_points
    (points_of_typed hL hnL hDL heL hpL hkL
      (fun r hr => by
        rw [show (mach prof).reg s r.val = (s.reg r).zeroExtend 64 from regN_reg4 s r (reg4_lt15 hr),
          toNat_zeroExtend32]))
    (points_of_typed hR hnR hDR heR hpR hkR
      (fun r hr => by
        rw [show (mach prof).reg s r.val = (s.reg r).zeroExtend 64 from regN_reg4 s r (reg4_lt15 hr),
          toNat_zeroExtend32]
        simp [State.setPc, State.reg, hr]))
    hu

/-- **Total equivalence with the cuts' unary facts discharged from the typed leaf functions.**
    Combines `Fn.check_sound` on both sides with `checkU_sound` / `checkUV_sound` via
    `equiv_of_meets` and `uniFrom_of_typed`, eliminating the `Rel.Gen.UniFromG` assumption from
    `PreU`. -/
theorem equiv_of_sigU {prof : Profile} {cL cR : Code} {fL fR : Fn} {TL TR : TokEnv32} {X : Cert}
    (hL : fL.check prof cL = true) (hR : fR.check prof cR = true)
    (hnL : fL.callees = []) (hnR : fR.callees = [])
    (hpe : PartialEquiv prof cL [(fL.entry, fL.byteSize)] fL.entry
      cR [(fR.entry, fR.byteSize)] fR.entry
      (PreU prof cL [(fL.entry, fL.byteSize)] cR [(fR.entry, fR.byteSize)] fR.entry X) (obsOf X))
    (huni : uniOkWith fL fR X = true)
    (s : State) (a b : Val × TokFp32)
    (heL : Entry [(fL.entry, fL.byteSize)] fL.entry s) (hpL : (Sig32.spec fL.sig TL).pre a s)
    (hkL : Protected cL ((Sig32.spec fL.sig TL).perm a s))
    (heR : Entry [(fR.entry, fR.byteSize)] fR.entry (s.setPc fR.entry))
    (hpR : (Sig32.spec fR.sig TR).pre b (s.setPc fR.entry))
    (hkR : Protected cR ((Sig32.spec fR.sig TR).perm b (s.setPc fR.entry)))
    (hsp : (obsOf X).zone ≤ (s.reg Reg4.sp).toNat)
    (hpre : Pre prof X s) :
    (∃ sL sR, Run prof cL [(fL.entry, fL.byteSize)] s sL ∧
      Run prof cR [(fR.entry, fR.byteSize)] (s.setPc fR.entry) sR) ∧
    (∀ sL, Run prof cL [(fL.entry, fL.byteSize)] s sL → (Sig32.spec fL.sig TL).Done a s sL) ∧
    (∀ sR, Run prof cR [(fR.entry, fR.byteSize)] (s.setPc fR.entry) sR →
      (Sig32.spec fR.sig TR).Done b (s.setPc fR.entry) sR) ∧
    (∀ sL sR, Run prof cL [(fL.entry, fL.byteSize)] s sL →
      Run prof cR [(fR.entry, fR.byteSize)] (s.setPc fR.entry) sR → (obsOf X).Eq s sL sR) :=
  equiv_of_meets (Fn.check_sound fL cL TL hL hnL) (Fn.check_sound fR cR TR hR hnR) hpe s a b
    heL hpL hkL heR hpR hkR hsp
    ⟨hpre, uniFrom_of_typed hL hR hnL hnR (fun _ hm => hm) (fun _ hm => hm) huni
      heL hpL hkL heR hpR hkR⟩

/-! ## Call-crossing point invariants for linked programs (`Prog.frameTable`) -/

/-- Find the linked function whose mixed-width code extent contains `pc` (zero-extended 32-bit). -/
def linkedOwner (fs : List Fn) (pc : Word) : Option Fn :=
  if pc.toNat < 2 ^ 32 then
    fs.find? fun f => Shared.Dom.mem [(f.entry, f.byteSize)] (BitVec.ofNat 32 pc.toNat)
  else none

theorem linkedOwner_spec {fs : List Fn} {pc : Word} {f : Fn}
    (lookup : linkedOwner fs pc = some f) :
    pc.toNat < 2 ^ 32 ∧ f ∈ fs ∧
      Shared.Dom.mem [(f.entry, f.byteSize)] (BitVec.ofNat 32 pc.toNat) := by
  unfold linkedOwner at lookup
  split at lookup
  · rename_i hlt
    exact ⟨hlt, List.mem_of_find?_eq_some lookup,
      List.find?_some
        (p := fun g : Fn => Shared.Dom.mem [(g.entry, g.byteSize)] (BitVec.ofNat 32 pc.toNat))
        lookup⟩
  · cases lookup

theorem linkedOwner_agrees {fs : List Fn} {pc : Word} {f g : Fn}
    (lookup : linkedOwner fs pc = some g) (member : f ∈ fs)
    (inside : Shared.Dom.mem [(f.entry, f.byteSize)] (BitVec.ofNat 32 pc.toNat))
    (disjoint : ∀ a ∈ fs, ∀ b ∈ fs, a ≠ b → ∀ p,
      Shared.Dom.mem [(a.entry, a.byteSize)] p →
      ¬ Shared.Dom.mem [(b.entry, b.byteSize)] p) : f = g := by
  obtain ⟨_, found, covers⟩ := linkedOwner_spec lookup
  by_cases equal : f = g
  · exact equal
  · exact False.elim (disjoint f member g found equal _ inside covers)

/-- Linked views keep point facts (and register/parameter facts) while omitting bindings to
    the root activation's entry registers (since callees have their own entry states). -/
def linkedViewAt (owner : Word → Option Fn) (pc : Word) : Option TyView :=
  TyView.linkedView owner viewAt pc

/-- Project the active checked point of a linked execution to `Rel.Gen.PointsHold`.
    The owner table must agree with the active frame wherever it provides a view. -/
theorem points_of_linked {prof : Profile} {c : Code} {D : Dom32} {T : TokEnv32} {s0 : State}
    {owner : Word → Option Fn} {w : Nat → Word}
    (active : ∀ u, Core.Steps (Step prof c Perm32.top) (InD D) s0 u →
      u.halted = false → ∀ f, owner (u.pc.zeroExtend 64) = some f →
        ∃ frame : PointFrame, frame.fn = f ∧ frame.atPoint T u ∧
          f.structOk = true ∧ Sig32.Pre f.sig T frame.parameters frame.loans frame.entryState) :
    Rel.Gen.PointsHold (M := mach prof) (linkedViewAt owner) c D s0 w := by
  intro u steps live V hv
  change linkedViewAt owner (u.pc.zeroExtend 64) = some V at hv
  obtain ⟨f, original, ho, hview, rfl⟩ := TyView.linkedView_some hv
  have steps' : Core.Steps (Step prof c Perm32.top) (InD D) s0 u := by
    rw [inD_eq_mach prof D]; exact steps
  obtain ⟨frame, hf, atPoint, checked, pre⟩ := active u steps' live f ho
  subst f
  obtain ⟨k, S, hk, hpk, hS, rfl⟩ := viewAt_some hview
  obtain ⟨⟨j, ι⟩, hj, hpj, S', hS', holds⟩ := atPoint
  have sf := structOk_spec checked
  have hpc : u.pc = frame.fn.pcOf k := (zeroExtend_inj32 hpk).symm
  have heq : j = k := by
    have hidx : frame.fn.indexOfPc (frame.fn.pcOf j) = frame.fn.indexOfPc (frame.fn.pcOf k) := by
      rw [← hpj, hpc]
    rw [Fn.indexOfPc_pcOf sf hj, Fn.indexOfPc_pcOf sf hk] at hidx
    exact Option.some.inj hidx
  subst j
  rw [hS] at hS'
  cases hS'
  have hnoPc : ∀ p ∈ S.regs, p.1 ≠ Reg4.pc := sf.tysNoPc (k, S) (lookup_mem hS)
  have h := tyView_holds (prof := prof) sf hnoPc pre.2.1 holds
  exact ⟨ι, h.withoutEntry⟩

/-- The linked prefix and owner certificates discharge `Rel.Gen.PointsHold`. -/
theorem points_of_linked_dispatch {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 : State} {owner : Word → Option Fn} {w : Nat → Word}
    {suspended : PointFrame → List PointFrame → Prop}
    {resume : PointFrame → PointFrame → State → Prop}
    (checked : f.check prof c = true) (entry : Entry D f.entry s0)
    (pre : Sig32.Pre f.sig T ιp F s0)
    (initial : suspended ⟨f, s0, ιp, F, D⟩ [])
    (dispatch : ∀ {a stack s t}, InD D s → Step prof c Perm32.top s t →
      a.atPoint T s → suspended a stack → InD D t →
      ∃ b next, Generic.FrameMove resume a t stack b next ∧ b.atPoint T t ∧ suspended b next)
    (inDomain : ∀ {pc : Addr32} {g}, owner (pc.zeroExtend 64) = some g → D.mem pc)
    (agrees : ∀ {a stack u g}, a.atPoint T u → suspended a stack →
      owner (u.pc.zeroExtend 64) = some g →
      a.fn = g ∧ g.structOk = true ∧ Sig32.Pre g.sig T a.parameters a.loans a.entryState) :
    Rel.Gen.PointsHold (M := mach prof) (linkedViewAt owner) c D s0 w := by
  apply points_of_linked (T := T)
  intro u steps live g lookup
  obtain ⟨frame, stack, point, pending⟩ :=
    reach_linked_points checked entry pre initial dispatch steps ⟨inDomain lookup, live⟩
  obtain ⟨hf, hc, hp⟩ := agrees point pending lookup
  exact ⟨frame, hf, point, hc, hp⟩

/-- A disjoint linked function table supplies owner agreement for `Rel.Gen.PointsHold`. -/
theorem points_of_linked_table {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 : State} {fs : List Fn} {w : Nat → Word}
    {suspended : PointFrame → List PointFrame → Prop}
    {resume : PointFrame → PointFrame → State → Prop}
    (checked : f.check prof c = true) (entry : Entry D f.entry s0)
    (pre : Sig32.Pre f.sig T ιp F s0)
    (initial : suspended ⟨f, s0, ιp, F, D⟩ [])
    (dispatch : ∀ {a stack s t}, InD D s → Step prof c Perm32.top s t →
      a.atPoint T s → suspended a stack → InD D t →
      ∃ b next, Generic.FrameMove resume a t stack b next ∧ b.atPoint T t ∧ suspended b next)
    (covers : ∀ g ∈ fs, Shared.Dom.sub [(g.entry, g.byteSize)] D)
    (disjoint : ∀ a ∈ fs, ∀ b ∈ fs, a ≠ b → ∀ p,
      Shared.Dom.mem [(a.entry, a.byteSize)] p →
      ¬ Shared.Dom.mem [(b.entry, b.byteSize)] p)
    (valid : ∀ {a stack}, suspended a stack → a.fn ∈ fs ∧ a.fn.structOk = true ∧
      Sig32.Pre a.fn.sig T a.parameters a.loans a.entryState) :
    Rel.Gen.PointsHold (M := mach prof) (linkedViewAt (linkedOwner fs)) c D s0 w := by
  have hofNat : ∀ pc : Addr32, BitVec.ofNat 32 (pc.zeroExtend 64).toNat = pc := fun pc => by
    rw [toNat_zeroExtend32]; exact BitVec.eq_of_toNat_eq (by simp)
  apply points_of_linked_dispatch checked entry pre initial dispatch
  · intro pc g lookup
    obtain ⟨_, member, inside⟩ := linkedOwner_spec lookup
    rw [hofNat] at inside
    exact covers g member pc inside
  · intro a stack u g point pending lookup
    obtain ⟨member, structureOk, pre⟩ := valid pending
    obtain ⟨_, hk, hpc, _⟩ := point
    have inside : Shared.Dom.mem [(a.fn.entry, a.fn.byteSize)]
        (BitVec.ofNat 32 (u.pc.zeroExtend 64).toNat) := by
      rw [hofNat, hpc]
      exact pcOf_mem (structOk_spec structureOk) hk
    have h := linkedOwner_agrees lookup member inside disjoint
    subst g
    exact ⟨rfl, structureOk, pre⟩

/-- A checked linked table discharges `Rel.Gen.PointsHold` for a non-leaf root. -/
theorem points_of_checked_table {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 : State} {table : List (Fn × Dom32)} {w : Nat → Word}
    (member : (f, D) ∈ table) (entry : Entry D f.entry s0)
    (pre : Sig32.Pre f.sig T ιp F s0)
    (prot : Protected c ((Sig32.spec f.sig T).perm (ιp, F) s0))
    (bodies : ∀ g d, (g, d) ∈ table → g.check prof c = true)
    (doms : ∀ g d, (g, d) ∈ table → Shared.Dom.sub [(g.entry, g.byteSize)] d)
    (links : ∀ g d, (g, d) ∈ table → g.CalleesWith prof c d T (linkedTarget table))
    (covers : ∀ g ∈ table.map Prod.fst, Shared.Dom.sub [(g.entry, g.byteSize)] D)
    (disjoint : ∀ a ∈ table.map Prod.fst, ∀ b ∈ table.map Prod.fst, a ≠ b → ∀ pc,
      Shared.Dom.mem [(a.entry, a.byteSize)] pc →
      ¬ Shared.Dom.mem [(b.entry, b.byteSize)] pc) :
    Rel.Gen.PointsHold (M := mach prof) (linkedViewAt (linkedOwner (table.map Prod.fst))) c D s0 w := by
  apply points_of_linked_table
    (suspended := fun a stack => a.Ready T c table ∧ PointStack T c table D a stack)
    (resume := fun _ caller u => caller.atPoint T u) (bodies f D member) entry pre
  · exact ⟨⟨member, entry, pre, prot⟩, .root fun _ h => h.1⟩
  · intro a stack u v _ step point pending inside
    exact checkedStackStep bodies doms links point step inside pending.1 pending.2
  · exact covers
  · exact disjoint
  · intro a stack pending
    have checked := bodies _ _ pending.1.member
    unfold Fn.check at checked
    simp only [Bool.and_eq_true] at checked
    exact ⟨List.mem_map.2 ⟨_, pending.1.member, rfl⟩, checked.1.1, pending.1.pre⟩

/-- The closed program checker supplies the bodies, domains, and linked call transitions for
    `Rel.Gen.PointsHold` across calls and returns. -/
theorem points_of_closed_program {prof : Profile} {f : Fn} {c : Code} {D : Dom32} {T : TokEnv32}
    {ιp : Val} {F : TokFp32} {s0 : State} {fs : List Fn} {w : Nat → Word}
    (checked : Prog.check prof c [] fs = true)
    (member : (f, D) ∈ Prog.frameTable [] fs) (entry : Entry D f.entry s0)
    (pre : Sig32.Pre f.sig T ιp F s0)
    (prot : Protected c ((Sig32.spec f.sig T).perm (ιp, F) s0))
    (covers : ∀ g ∈ (Prog.frameTable [] fs).map Prod.fst, Shared.Dom.sub [(g.entry, g.byteSize)] D)
    (disjoint : ∀ a ∈ (Prog.frameTable [] fs).map Prod.fst,
      ∀ b ∈ (Prog.frameTable [] fs).map Prod.fst, a ≠ b → ∀ pc,
      Shared.Dom.mem [(a.entry, a.byteSize)] pc →
      ¬ Shared.Dom.mem [(b.entry, b.byteSize)] pc) :
    Rel.Gen.PointsHold (M := mach prof)
      (linkedViewAt (linkedOwner ((Prog.frameTable [] fs).map Prod.fst))) c D s0 w := by
  obtain ⟨bodies, doms, links⟩ := Prog.closed_frameTable_sound (T := T) checked
  exact points_of_checked_table member entry pre prot bodies doms links covers disjoint

/-- Discharge `Rel.Gen.UniFromG` for two checked closed multi-function programs. -/
theorem uniFrom_of_closed_program {prof : Profile} {fL fR : Fn} {cL cR : Code}
    {DL DR : Dom32} {fsL fsR : List Fn} {X : Cert}
    (checkedL : Prog.check prof cL [] fsL = true)
    (checkedR : Prog.check prof cR [] fsR = true)
    (memL : (fL, DL) ∈ Prog.frameTable [] fsL)
    (memR : (fR, DR) ∈ Prog.frameTable [] fsR)
    (coversL : ∀ g ∈ (Prog.frameTable [] fsL).map Prod.fst, Shared.Dom.sub [(g.entry, g.byteSize)] DL)
    (coversR : ∀ g ∈ (Prog.frameTable [] fsR).map Prod.fst, Shared.Dom.sub [(g.entry, g.byteSize)] DR)
    (disjointL : ∀ a ∈ (Prog.frameTable [] fsL).map Prod.fst,
      ∀ b ∈ (Prog.frameTable [] fsL).map Prod.fst, a ≠ b → ∀ pc,
      Shared.Dom.mem [(a.entry, a.byteSize)] pc →
      ¬ Shared.Dom.mem [(b.entry, b.byteSize)] pc)
    (disjointR : ∀ a ∈ (Prog.frameTable [] fsR).map Prod.fst,
      ∀ b ∈ (Prog.frameTable [] fsR).map Prod.fst, a ≠ b → ∀ pc,
      Shared.Dom.mem [(a.entry, a.byteSize)] pc →
      ¬ Shared.Dom.mem [(b.entry, b.byteSize)] pc)
    (hu : Rel.Gen.uniOkG
      (linkedViewAt (linkedOwner ((Prog.frameTable [] fsL).map Prod.fst)))
      (linkedViewAt (linkedOwner ((Prog.frameTable [] fsR).map Prod.fst))) X = true)
    {TL TR : TokEnv32} {s : State} {a b : Val × TokFp32}
    (heL : Entry DL fL.entry s) (hpL : (Sig32.spec fL.sig TL).pre a s)
    (hkL : Protected cL ((Sig32.spec fL.sig TL).perm a s))
    (heR : Entry DR fR.entry (s.setPc fR.entry))
    (hpR : (Sig32.spec fR.sig TR).pre b (s.setPc fR.entry))
    (hkR : Protected cR ((Sig32.spec fR.sig TR).perm b (s.setPc fR.entry))) :
    Rel.Gen.UniFromG (M := mach prof) X cL DL cR DR s (s.setPc fR.entry) :=
  Rel.Gen.uniFromG_of_points
    (points_of_closed_program checkedL memL heL hpL hkL coversL disjointL)
    (points_of_closed_program checkedR memR heR hpR hkR coversR disjointR)
    hu

end NoCompiler.Armv7em.Rel
