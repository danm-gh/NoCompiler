import NoCompiler.Rel.TypeGuided
import NoCompiler.A64.Sound.Entry
import NoCompiler.A64.Rel.SigPre

/-!
# The AArch64 typed checker's point type as a `TyView`

docs/rel/type-guided.md §2. The relational checker reads from an AArch64 point type `Ty` what
`Rel.TyView` describes: the registers that hold `int(e)` (in the relational numbering: x0–x30 are
0–30, sp is 31, as `regN`), the facts, and the entry registers' variables. `tyView_holds`: the
typed invariant `Holds` at a state gives the view's `Holds` over the entry and current registers,
so `TyView.entails_sound` turns an entailed fact into a fact about the state.

Capabilities are not in this view yet (milestone 3 of type-guided checking).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel NoCompiler.Typed Arm64

/-- What the relational checker reads from the point type `S` of `f`. -/
def tyView (f : Fn) (S : Ty) : TyView where
  regs := S.regs.map fun p => (p.1.val, p.2)
  -- the signature's constraint over its parameters holds throughout (they are never rebound);
  -- the point types do not repeat it
  facts := S.facts ++ (if f.sig.pre.vars.all (f.sig.params.contains ·) then [f.sig.pre] else [])
  ent := f.regVar.map fun p => (p.1.val, p.2)

theorem regN_val (s : Arm64.State) (r : Reg) : regN s r.val = A64.reg s r := by
  simp [regN, r.isLt]

/-- The typed invariant at a state gives the view's content over the entry registers (`s0`) and
    the registers of the state. -/
theorem tyView_holds {f : Fn} {T : TokEnv} {ιp : Val} {F : TokFp} {s0 s : Arm64.State} {S : Ty}
    {ι : Val} {w h' : Nat → Word} (hw : ∀ r : NoCompiler.Reg, w r.val = A64.reg s0 r)
    (hh : ∀ r : NoCompiler.Reg, h' r.val = A64.reg s r) (hn : f.protectedVars.Nodup)
    (hpre : f.sig.pre.holds ιp) (h : Holds f (f.env T ιp F s0) S s ι) :
    (tyView f S).Holds w h' ι where
  facts c hc := by
    rcases List.mem_append.1 hc with hc | hc
    · exact h.facts c hc
    · split at hc
      · rename_i hv
        simp only [List.mem_singleton] at hc
        subst hc
        unfold Constr.holds at hpre ⊢
        rw [Constr.eval_congr _ (fun x hx => ?_)]
        · exact hpre
        · have hx' : x ∈ f.sig.params := by
            have := List.all_eq_true.1 hv x hx
            simpa using this
          rw [h.prot x (param_protected hx')]
          exact entryVal_param hn ιp s0 hx'
      · cases hc
  regs p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rw [hh]; exact h.regs q hq
  ent p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hprot : q.2 ∈ f.protectedVars := by
      unfold Fn.protectedVars
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))
    rw [h.prot q.2 hprot, hw]
    exact entryVal_reg hn ιp s0 hq
  caps c hc := by simp [tyView] at hc
  sep c hc := by simp [tyView] at hc

/-! ## Typed facts at cuts -/

/-- The view of the type at `pc`, if `pc` is a point of `f`. -/
def viewAt (f : Fn) (pc : Word) : Option TyView :=
  let k := (pc - f.entry).toNat / 4
  if k < f.size && f.pcOf k == pc then (f.tyAt k).map (tyView f) else none

/-- The type at `pc` entails each fact. -/
def uniCheck (side : Bool) (f : Fn) (pc : Word) (fs : List Tm) : Bool :=
  fs.isEmpty || match viewAt f pc with
    | some V => V.entailsAll side fs
    | none => false

/-- Every cut's unary facts follow from the types at its points. -/
def uniOkWith (fL fR : Fn) (X : Rel.Cert) : Bool :=
  X.cuts.all fun C => (C.retL || uniCheck false fL C.pcL C.uniL) && uniCheck true fR C.pcR C.uniR

/-- The AArch64 checker with the cuts' unary facts assumed (`Gen.checkWithU`). -/
def checkU (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) : Bool :=
  Rel.Gen.checkWithU isa (decArithWith (refutesT X.table X.search)) preservedRegs cL DL eL cR DR eR X

/-- The same, with the table's refutations checked apart (`TableOk`). -/
def checkUV (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) : Bool :=
  Rel.Gen.checkWithU isa (decArithWith (refutesV X.table)) preservedRegs cL DL eL cR DR eR X

/-- The entry condition with the cuts' unary facts holding on the runs. -/
def PreU (cL : Code) (DL : Dom) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) (s : Arm64.State) :
    Prop :=
  Pre X s ∧ Rel.Gen.UniFromG (M := mach) X cL DL cR DR s (s.setPC eR)

theorem checkWithU_sound' {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Rel.Cert}
    (h : Rel.Gen.checkWithU isa dec preservedRegs cL DL eL cR DR eR X = true) :
    PartialEquiv cL DL eL cR DR eR (PreU cL DL cR DR eR X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre, huni⟩ hrL hrR
  apply final_eq
  have e : mach.reg s isa.ra = reg s Reg.x30 := regN_reg s Reg.x30
  exact Rel.Gen.checkWithU_sound (M := mach) sym_sound hdec h s sL sR hpc hent.live
    (e ▸ hent.retL) (e ▸ hent.retR) (e ▸ hent.retAligned) hpre huni hrL hrR trivial trivial

theorem checkU_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Rel.Cert}
    (h : checkU cL DL eL cR DR eR X = true) :
    PartialEquiv cL DL eL cR DR eR (PreU cL DL cR DR eR X) (obsOf X) :=
  checkWithU_sound' (decArithWith_sound (refutesT_sound X.table X.search)) h

theorem checkUV_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Rel.Cert}
    (h : checkUV cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    PartialEquiv cL DL eL cR DR eR (PreU cL DL cR DR eR X) (obsOf X) :=
  checkWithU_sound' (decArithWith_sound (refutesV_sound ht)) h

end NoCompiler.A64.Rel
