import NoCompiler.Armv7em.Rel.Sound
import NoCompiler.Armv7em.Rel.Spec
import NoCompiler.Armv7em.Sem
import NoCompiler.Rel.Main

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

private theorem zeroExtend_inj32 {x y : Word32} (h : x.zeroExtend 64 = y.zeroExtend 64) : x = y := by
  have := congrArg (BitVec.truncate 32) h
  simpa [truncate_zeroExtend_eq] using this

private theorem pow32_lt_pow64 : (2 ^ 32 : Nat) < 2 ^ 64 := by decide

private theorem regN_reg4 (s : State) (r : Reg4) (hr : r.val < 15) :
    regN s r.val = (s.reg r).zeroExtend 64 := by
  have hne : r ≠ Reg4.pc := fun e => by subst e; simp at hr
  simp only [regN, hr, ↓reduceDIte, State.reg, hne, ↓reduceIte]

private theorem inD_eq_mach (prof : Profile) (D : Dom32) :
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

private theorem returnPc_eq (lr : Word32) :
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
