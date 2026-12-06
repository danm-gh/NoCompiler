import NoCompiler.A64.Rel.Lowered
import NoCompiler.Generic.Rel.Entries
import NoCompiler.A64.Rel.Spec
import NoCompiler.A64.Sem
import NoCompiler.A64.Ext.Lemmas
import NoCompiler.Rel.Main

/-!
# The AArch64 relational theorems

* `sym_sound`: the AArch64 symbolic step represents `A64.Step c Perm.top` (`Gen.Sym`).
* `check_sound`: an accepted certificate proves `A64.Rel.PartialEquiv` (A64/Rel/Spec.lean).
* `equiv_of_meets`: with both functions' `A64.Meets`, total equivalence.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-- Fetch the AArch64 instruction and run its shared symbolic lowering. -/
def sym (c : Code) (ld : LdOp → Tm → Tm → Tm) (pc : Word) (σ : Side) : Res :=
  match instrAt c pc with
  | some i => symViaLowering ld (.inl i) σ
  | none =>
    match extAt c pc with
    | some i => symViaLowering ld (.inr i) σ
    | none => .dead

def isa : Rel.Gen.Isa := { inDom := fun D p => decide (D.mem p), sym, ra := 30, sp := 31 }

/-- Ordinary AArch64 execution is represented by the exact shared lowering. -/
theorem sym_sound : Rel.Gen.Sym mach isa where
  ra_lt := by decide
  sp_lt := by decide
  inDom_iff := fun _ _ => decide_eq_true_iff
  cutOk_sound := fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  sound := by
    intro c ld ρ σ s s' p hld hr hp _ hu step
    have hpc : s.pc = p := Rep.pcEq hr hp
    cases step with
    | @exec i hrun hi _ hrun' =>
      show Cov ρ (exec i s) (sym c ld p σ)
      unfold sym
      rw [← hpc, hi]
      exact symViaLowering_sound hld hu hr (by
        change Lower.execute i s = some (exec i s)
        simp [Lower.execute, hrun, hrun'])
    | @ext i hrun hi _ _ =>
      show Cov ρ (Ext.exec i s) (sym c ld p σ)
      unfold sym
      rw [← hpc, instrAt_none_of_extAt hi, hi]
      exact symViaLowering_sound hld hu hr (by
        change Lower.executeExt i s = some (Ext.exec i s)
        simp [Lower.executeExt, hrun])
    | @svc _ _ hi _ _ =>
      show Cov ρ _ (sym c ld p σ)
      unfold sym
      rw [← hpc, hi]
      exact trivial

/-! ## The checker -/

/-- The AArch64 relational checker: the generic one with the AArch64 symbolic step, conditions
    decided by the path and Presburger arithmetic, and AAPCS64's callee-saved registers compared
    at the return. -/
def check (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  Rel.Gen.checkWith isa (decArithWith (refutesT X.table X.search)) preservedRegs cL DL eL cR DR eR X

/-- The same, with the table's refutations checked apart (`TableOk`). -/
def checkV (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert) : Bool :=
  Rel.Gen.checkWith isa (decArithWith (refutesV X.table)) preservedRegs cL DL eL cR DR eR X

/-- The certificate's entry facts on an AArch64 entry state (`var r` is register `r`, x0..x30
    and sp, `mvar 0` the memory). -/
def Pre (X : Cert) (s : Arm64.State) : Prop := Rel.Gen.Pre (M := mach) X s

def obsOf (X : Cert) : Obs := ⟨X.outs, X.zone⟩

theorem regN_reg (s : Arm64.State) (r : NoCompiler.Reg) : regN s r.val = A64.reg s r := by
  simp [regN, r.isLt]

theorem final_eq {X : Cert} {s sL sR : Arm64.State}
    (h : Rel.Gen.Final (M := mach) preservedRegs isa X.outs X.zone s sL sR) :
    (obsOf X).Eq s sL sR := by
  obtain ⟨hpc, hL, hR, hregs, hmem, _⟩ := h
  refine ⟨hpc, hL.trans hR.symm, fun r hr => ?_, fun x hx => ?_⟩
  · have := hregs r hr
    simp only [mach, regN_reg] at this
    exact this
  · have e : zoneRegion (mach.reg s isa.sp) X.zone = Spec.stackRegion s X.zone := by
      have e : regN s isa.sp = reg s Reg.sp := regN_reg s Reg.sp
      simp only [zoneRegion, Spec.stackRegion, mach, e]
    exact hmem x (by rw [e]; exact hx)

theorem checkWith_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {cL cR : Code}
    {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : Rel.Gen.checkWith isa dec preservedRegs cL DL eL cR DR eR X = true) :
    PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X) := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  apply final_eq
  have e : mach.reg s isa.ra = reg s Reg.x30 := regN_reg s Reg.x30
  exact Rel.Gen.checkWith_sound (M := mach) sym_sound hdec h s sL sR hpc hent.live
    (e ▸ hent.retL) (e ▸ hent.retR) (e ▸ hent.retAligned) hpre hrL hrR trivial trivial

/-- **Soundness**: an accepted certificate proves partial equivalence on the entry states where
    its entry facts hold. -/
theorem check_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : check cL DL eL cR DR eR X = true) : PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X) :=
  checkWith_sound (decArithWith_sound (refutesT_sound X.table X.search)) h

theorem check_sound_fromEntries {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (checked : check cL DL eL cR DR eR X = true)
    {s t l r : Arm64.State} {ρ : Env}
    (ctx : Rel.Gen.Ctx (M := mach) isa ρ s DL DR X.entryMemR (A64.mem t))
    (left : Rel.Gen.Rep mach isa.ra ρ (entrySide eL) s)
    (right : Rel.Gen.Rep mach isa.ra ρ (X.rightEntry eR) t)
    (pre : (factsPath X.pre).Holds ρ)
    (runL : Run cL DL s l) (runR : Run cR DR t r) :
    Rel.Gen.FinalFrom (M := mach) preservedRegs isa X.outs X.zone s l r (A64.mem t) :=
  Rel.Gen.checkWith_sound_fromEntries (M := mach) sym_sound
    (decArithWith_sound (refutesT_sound X.table X.search)) checked ctx left right rfl rfl pre runL runR

theorem checkV_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    (h : checkV cL DL eL cR DR eR X = true) (ht : TableOk X.table) :
    PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X) :=
  checkWith_sound (decArithWith_sound (refutesV_sound ht)) h

/-- Check independent entries that agree on the specified registers. -/
def checkRelatedV (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Cert) (shared : List Nat) : Bool :=
  Generic.Rel.checkRelated isa (decArithWith (refutesV X.table)) preservedRegs
    cL DL eL cR DR eR X shared

theorem checkRelatedV_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    {shared : List Nat} {s t l r : Arm64.State}
    (checked : checkRelatedV cL DL eL cR DR eR X shared = true) (table : TableOk X.table)
    (pc : s.pc = eL) (live : s.status = .Running)
    (entry : Generic.Rel.RelatedEntry (M := mach) X shared eR s t)
    (retL : ¬ DL.mem (regN s 30)) (retR : ¬ DR.mem (regN s 30))
    (retAligned : aligned (regN s 30) 4)
    (pre : ∀ fact ∈ X.pre, fact.B (Generic.Rel.relatedEnv (M := mach) X s t) = true)
    (runL : Run cL DL s l) (runR : Run cR DR t r) :
    Rel.Gen.FinalFrom (M := mach) preservedRegs isa X.outs X.zone s l r (A64.mem t) :=
  Generic.Rel.checkRelated_sound sym_sound (decArithWith_sound (refutesV_sound table)) checked
    pc live trivial entry retL retR retAligned pre runL runR

/-! ## With the unary guarantees -/

theorem instrOk_mono {P Q : Perm} (hle : P.le Q) {i : Arm64.Instr} {s : Arm64.State}
    (h : InstrOk P i s) : InstrOk Q i s := by
  unfold InstrOk at h ⊢
  revert h
  cases access i s with
  | none => exact id
  | pure => exact id
  | rd a n => exact Shared.Perm.canRead_mono hle
  | wr a n => exact Shared.Perm.canWrite_mono hle

theorem sysOk_mono {P Q : Perm} (hle : P.le Q) {s : Arm64.State} (h : sysEnv.Ok P s) :
    sysEnv.Ok Q s := by
  obtain ⟨c, hc, hn, hok⟩ := h
  refine ⟨c, hc, hn, fun x hx => ?_⟩
  have := hok x hx
  split at this
  · rw [if_pos ‹_›]; exact hle.write _ this
  · rw [if_neg ‹_›]; exact hle.read _ this

theorem step_top {c : Code} {P : Perm} {s s' : Arm64.State} (h : A64.Step c P s s') :
    A64.Step c Perm.top s s' := by
  cases h with
  | exec h1 h2 h3 h4 => exact .exec h1 h2 (instrOk_mono (Shared.Perm.le_top P) h3) h4
  | ext h1 h2 h3 h4 => exact .ext h1 h2 (ExtOk.mono (Shared.Perm.le_top P) h3) h4
  | svc h1 h2 h3 h4 => exact .svc h1 h2 (sysOk_mono (Shared.Perm.le_top P) h3) h4

/-- A state that steps under `P` steps the same way under every permission: the machine is
    deterministic and the permission only adds a condition. -/
theorem step_restrict {c : Code} {P : Perm} {s s₁ s' : Arm64.State} (h1 : A64.Step c P s s₁)
    (h2 : A64.Step c Perm.top s s') : A64.Step c P s s' := by
  cases h1 with
  | exec a1 a2 a3 a4 =>
    obtain ⟨rfl, _, _⟩ := Step.upstream a2 a3 h2
    exact .exec a1 a2 a3 a4
  | ext a1 a2 a3 a4 =>
    obtain ⟨rfl, _, _⟩ := Step.extension a2 h2
    exact .ext a1 a2 a3 a4
  | svc a1 a2 a3 _ =>
    cases h2 with
    | exec _ b2 b3 _ =>
      rw [a2] at b2; cases b2
      unfold InstrOk at b3; rw [access_svc] at b3; exact b3.elim
    | ext _ b2 _ _ => rw [extAt_none_of_instrAt a2] at b2; cases b2
    | svc _ _ _ b4 => exact .svc a1 a2 a3 b4

/-- **Total equivalence.** Two functions that meet their signatures (`A64.Meets`, e.g. from the
    type checker), partially equivalent: from a state that enters both and satisfies both
    signatures' entry conditions, both runs finish, meet their signatures, and every pair of
    finished runs is observably equal. -/
theorem equiv_of_meets {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : Typed.TokEnv}
    {σL σR : Typed.Sig} {pre : Arm64.State → Prop} {o : Obs}
    (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hpe : PartialEquiv cL DL eL cR DR eR pre o)
    (s : Arm64.State) (a b : Typed.Val × Typed.TokFp)
    (heL : Entry DL eL s) (hpL : (Sig.spec σL T).pre a s)
    (hmL : Mapped ((Sig.spec σL T).perm a s) s.mem)
    (heR : Entry DR eR (s.setPC eR)) (hpR : (Sig.spec σR T).pre b (s.setPC eR))
    (hmR : Mapped ((Sig.spec σR T).perm b (s.setPC eR)) (s.setPC eR).mem)
    (hkL : Protected cL ((Sig.spec σL T).perm a s))
    (hkR : Protected cR ((Sig.spec σR T).perm b (s.setPC eR))) (hpre : pre s) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPC eR) sR) ∧
    (∀ sL, Run cL DL s sL → (Sig.spec σL T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPC eR) sR → (Sig.spec σR T).Done b (s.setPC eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPC eR) sR → o.Eq s sL sR) := by
  have xL := hL a s heL hpL hmL hkL
  have xR := hR b _ heR hpR hmR hkR
  have hent : RelEntry DL DR s :=
    ⟨heL.live, heL.ret, by simpa [A64.reg, State.setPC] using heR.ret, heL.retAligned⟩
  exact Core.equiv_of_exec (stepL := A64.Step cL Perm.top) (stepR := A64.Step cR Perm.top)
    (stepL' := A64.Step cL ((Sig.spec σL T).perm a s)) (stepR' := A64.Step cR ((Sig.spec σR T).perm b (s.setPC eR)))
    (inL := A64.InD DL) (inR := A64.InD DR)
    (pre := fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s) (obs := o.Eq)
    (enterL := fun s => s) (enterR := fun s => s.setPC eR)
    (QL := fun s s' => (Sig.spec σL T).Done a s s') (QR := fun s s' => (Sig.spec σR T).Done b (s.setPC eR) s')
    (fun _ _ h => step_top h) (fun _ _ _ h1 h2 => step_restrict h1 h2)
    (fun _ _ h => step_top h) (fun _ _ _ h1 h2 => step_restrict h1 h2)
    hpe s xL xR ⟨heL.pc, hent, hpre⟩

end NoCompiler.A64.Rel
