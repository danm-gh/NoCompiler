import NoCompiler.A64.Rel.DagStep
import NoCompiler.Rel.RegionPair

/-!
# Runs and the theorem of the AArch64 shared-graph checker (`dagA_sound`)

A run of the machine from a state the general checker's side represents, agreeing with the side
here, follows the instructions `dRun` follows: each step follows its symbolic
formula (`cov_dagFormula`), or a jump, or the return. At the return the registers and memory are the
side's values (`dRun_spec`). Both sides' final memories agree outside the stack zone wherever a
store went (`memAgree_sound`).
-/
namespace NoCompiler.A64.Rel.Dag
open NoCompiler NoCompiler.Rel Arm64
open NoCompiler.Rel.Dag (Lin insT sumT carryW wrOf memOf eval_const eval_atom eval_add eval_scale
  eval_sub eval_isConst)

/-- At the return: the pc is the entry's x30, the registers and memory are the side's. -/
def FinalOk (V : Nat → Word) (s0 : Arm64.State) (σ : ASide) (sf : Arm64.State) : Prop :=
  sf.pc = regN s0 30 ∧ sf.status = .Running ∧ (∀ r < 32, regN sf r = (σ.regs r).eval V) ∧
    A64.mem sf = memOf V σ.stores (mOf s0)

/-- The native symbolic formulas used by the graph checker. -/
private def dagFormula : Arm64.Instr → Bool
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield ..
  | .b .. | .br .. | .ret .. | .bl .. | .nop
  | .logicalShift .. | .addSubShift .. | .addSubCarry .. | .extr .. | .condSelect ..
  | .dataProc3 .. | .ldr .. | .str .. | .ldp .. | .stp .. => true
  | _ => false

private theorem dagFormula_of_dStep {ds ds' : DS} {R : List DRegion} {pc : Word}
    {σ σ' : ASide} {i : Arm64.Instr} (h : dStep ds R pc σ i = some (ds', σ')) :
    dagFormula i = true := by
  cases i <;> first | rfl | simp only [dStep, reduceCtorEq] at h

private theorem cov_dagFormula {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side}
    {s : Arm64.State} {p : Word} (C : Ctx ld ρ σ s p) (i : Arm64.Instr) (hs : (exec i s).status = .Running)
    (used : dagFormula i = true) :
    Cov ρ (exec i s) (step1 ld p i σ) := by
  cases i
  case adr => exact cov_adr C _ _ _
  case addSubImm => exact cov_addSubImm C _ _ _ _ _ _
  case logicalImm => exact cov_logicalImm C _ _ _ _ _
  case moveWide => exact cov_moveWide C _ _ _ _ _
  case bitfield => exact cov_bitfield C _ _ _ _ _ _
  case b => exact cov_b C _
  case br => exact cov_br C _
  case ret => exact cov_ret C _
  case bl => exact cov_bl C _
  case nop => exact cov_nop C
  case logicalShift => exact cov_logicalShift C _ _ _ _ _ _ _
  case addSubShift => exact cov_addSubShift C _ _ _ _ _ _ _
  case addSubCarry => exact cov_addSubCarry C _ _ _ _ _
  case extr => exact cov_extr C _ _ _ _ _
  case condSelect => exact cov_condSelect C _ _ _ _ _ _
  case dataProc3 => exact cov_dataProc3 C _ _ _ _ _ _
  case ldr => exact cov_ldr C _ _ _ _ _ hs
  case str => exact cov_str C _ _ _ hs
  case ldp => exact cov_ldp C _ _ _ _ _ hs
  case stp => exact cov_stp C _ _ _ _ hs
  all_goals exact False.elim (Bool.noConfusion used)

section
variable (s0 : Arm64.State) {F : Array Atom} {B : Array Nat} (hw : wfTab F B = true)
  {R : List DRegion} (hR : RegionsOk R s0)
include hw hR

local notation "VV" => avals (eOf s0) (mOf s0) F
local notation "ρ0" => Rel.Gen.entryEnv (M := mach) s0

theorem eOf_eq (r : Nat) (hr : r < 32) : eOf s0 r = regN s0 r := by
  simp [eOf, Rel.Gen.entryEnv, Rel.Gen.regN, hr, mach]

theorem final_of_rep {σ : ASide} {σt : Side} {s : Arm64.State} (hr : Rep ρ0 σt s)
    (ha : Agree VV ρ0 σ σt) : (∀ r < 32, regN s r = (σ.regs r).eval VV) ∧
      A64.mem s = memOf VV σ.stores (mOf s0) := by
  refine ⟨fun r hr' => ?_, ?_⟩
  · rw [ha.1 r hr']; exact hr.2.2.1 r hr'
  · rw [← ha.2.2]; exact hr.2.2.2.2.1

theorem dRun_spec (c : Code) (D : Dom) :
    ∀ (fuel : Nat) (ds : DS) (σ : ASide) (pc : Word) (dsF : DS) (σF : ASide),
      dRun c D R 30 fuel ds σ pc = some (dsF, σF) →
      DSle ds dsF ∧ (Within dsF F B → F[30]? = some (.entry 30) →
        aligned (regN s0 30) 4 → ¬ D.mem (regN s0 30) →
        ∀ n s sf σt, Rep ρ0 σt s → Agree VV ρ0 σ σt → σt.pc = some pc →
          Core.Run.N (A64.Step c Perm.top) (A64.InD D) n s sf → FinalOk VV s0 σF sf) := by
  have hra : (Rel.Gen.entryEnv (M := mach) s0).w 30 = regN s0 30 := eOf_eq s0 hw hR 30 (by decide)
  have hv30 : F[30]? = some (.entry 30) → VV 30 = regN s0 30 := fun hent => by
    rw [avals_spec (eOf s0) (mOf s0) hw hent]; exact eOf_eq s0 hw hR 30 (by decide)
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [dRun] at h
  | succ fuel ih =>
    intro ds σ pc dsF σF h
    unfold dRun at h
    split at h
    · rename_i hD
      split at h
      · cases h
      · rename_i i hi
        -- the machine's step from a state at pc is the instruction's execution
        have hstep : i ≠ .system false 0#16 → ∀ n s sf σt, Rep ρ0 σt s → σt.pc = some pc →
            Core.Run.N (A64.Step c Perm.top) (A64.InD D) n s sf →
            ∃ m, A64.Step c Perm.top s (exec i s) ∧ (exec i s).status = .Running ∧
              Core.Run.N (A64.Step c Perm.top) (A64.InD D) m (exec i s) sf := by
          intro hns n s sf σt hr hpc hrun
          have hspc : s.pc = pc := hr.pcEq hpc
          cases hrun with
          | done hf => exact absurd (by rw [A64.InD, hspc]; exact ⟨hD, hr.2.1⟩) hf
          | step _ hst hrun' =>
            cases hst with
            | exec hs hi' hok hx =>
              rw [hspc, hi] at hi'; cases hi'
              exact ⟨_, .exec hs (by rw [hspc]; exact hi) hok hx, hx, hrun'⟩
            | ext _ hx _ _ => rw [hspc, extAt_none_of_instrAt hi] at hx; cases hx
            | svc _ hx _ _ => rw [hspc, hi] at hx; cases hx; exact absurd rfl hns
        split at h
        · -- the return
          rename_i hret
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨DSle.refl _, fun hF hent hal hout n s sf σt hr ha hpc hrun => ?_⟩
          obtain ⟨m, _, hx, hrun'⟩ := hstep (by rintro rfl; simp [isRet] at hret) n s sf σt hr hpc hrun
          have hgo : ∀ rn, (σ.get rn == Lin.atom 30) = true → exec i s = s.setPC (s.readReg64 rn) →
              FinalOk VV s0 σ sf := by
            intro rn hg he
            have hv : s.readReg64 rn = regN s0 30 := by
              rw [← rd64_W hr rn, ← ha.get rn, beq_iff_eq.1 hg, eval_atom, hv30 hent]
            rw [he, hv] at hrun'
            have := hrun'.final (by simp [A64.InD, State.setPC]; exact fun h => absurd h hout)
            subst this
            obtain ⟨h1, h2⟩ := final_of_rep s0 hw hR hr ha
            rw [he, hv] at hx
            exact ⟨rfl, hx, fun r hr' => by rw [← h1 r hr']; simp [regN, State.setPC, A64.reg],
              by rw [← h2]; rfl⟩
          cases i with
          | ret rn => exact hgo rn hret rfl
          | br rn => exact hgo rn hret rfl
          | _ => simp [isRet] at hret
        · split at h
          · -- a jump
            rename_i σ' pc' hj
            obtain ⟨hp', hrest⟩ := ih ds σ' pc' dsF σF h
            refine ⟨hp', fun hF hent hal hout n s sf σt hr ha hpc hrun => ?_⟩
            obtain ⟨m, _, hx, hrun'⟩ := hstep (by rintro rfl; simp [dJump] at hj) n s sf σt hr hpc hrun
            have hspc : s.pc = pc := hr.pcEq hpc
            cases i with
            | b off =>
              simp only [dJump, Option.some.injEq, Prod.mk.injEq] at hj
              obtain ⟨rfl, rfl⟩ := hj
              have hcov := cov_dagFormula (ld := tld) ⟨fun _ _ _ => rfl, hr, hspc, rfl⟩ _ hx rfl
              simp only [step1, Cov, Rel.Gen.Covers] at hcov
              exact hrest hF hent hal hout m _ sf _ hcov (ha.pc _) rfl hrun'
            | bl off =>
              simp only [dJump, Option.some.injEq, Prod.mk.injEq] at hj
              obtain ⟨rfl, rfl⟩ := hj
              have hcov := cov_dagFormula (ld := tld) ⟨fun _ _ _ => rfl, hr, hspc, rfl⟩ _ hx rfl
              simp only [step1, Cov, Rel.Gen.Covers] at hcov
              exact hrest hF hent hal hout m _ sf _ hcov ((ha.set (by simp) _).pc _) rfl hrun'
            | ret rn =>
              simp only [dJump] at hj
              split at hj
              · rename_i hc
                simp only [Option.some.injEq, Prod.mk.injEq] at hj
                obtain ⟨rfl, rfl⟩ := hj
                have hv : s.readReg64 rn = (σ.get rn).c := by
                  rw [← rd64_W hr rn, ← ha.get rn, eval_isConst hc]
                have hr1 : Rep ρ0 { σt with pc := some (σ.get rn).c } (exec (.ret rn) s) := by
                  show Rep ρ0 _ (s.setPC (s.readReg64 rn)); rw [hv]; exact rep_setPC hr _
                exact hrest hF hent hal hout m _ sf _ hr1 (ha.pc _) rfl hrun'
              · cases hj
            | br rn =>
              simp only [dJump] at hj
              split at hj
              · rename_i hc
                simp only [Option.some.injEq, Prod.mk.injEq] at hj
                obtain ⟨rfl, rfl⟩ := hj
                have hv : s.readReg64 rn = (σ.get rn).c := by
                  rw [← rd64_W hr rn, ← ha.get rn, eval_isConst hc]
                have hr1 : Rep ρ0 { σt with pc := some (σ.get rn).c } (exec (.br rn) s) := by
                  show Rep ρ0 _ (s.setPC (s.readReg64 rn)); rw [hv]; exact rep_setPC hr _
                exact hrest hF hent hal hout m _ sf _ hr1 (ha.pc _) rfl hrun'
              · cases hj
            | _ => simp [dJump] at hj
          · split at h
            · -- one instruction
              rename_i ds' σ' hs
              obtain ⟨hp, hag⟩ := dStep_agree s0 hw hR hs
              obtain ⟨hp', hrest⟩ := ih ds' σ' (pc + 4) dsF σF h
              refine ⟨hp.trans hp', fun hF hent hal hout n s sf σt hr ha hpc hrun => ?_⟩
              obtain ⟨m, _, hx, hrun'⟩ := hstep (by rintro rfl; simp [dStep] at hs) n s sf σt hr hpc hrun
              obtain ⟨σt', hs1, hpc1, ha1⟩ := hag (Within.of_le hp' hF) σt ha
              have hcov := cov_dagFormula (ld := tld) ⟨fun _ _ _ => rfl, hr, hr.pcEq hpc, rfl⟩ i hx
                (dagFormula_of_dStep hs)
              simp only [hs1, Cov, Rel.Gen.Covers] at hcov
              exact hrest hF hent hal hout m _ sf σt' hcov ha1 hpc1 hrun'
            · cases h
    · cases h

end

/-! ## The memory outside the stack -/

theorem memOf_none (V : Nat → Word) (m0 : Mem) (x : Word) :
    ∀ st : List (Lin × Nat × Lin), (∀ p ∈ st, p.2.1 ≤ (x - p.1.eval V).toNat) → memOf V st m0 x = m0 x
  | [], _ => rfl
  | (a, w, y) :: rest, h => by
    simp only [memOf]
    rw [writeLE_other _ _ _ _ _ (h (a, w, y) (by simp))]
    exact memOf_none V m0 x rest (fun p hp => h p (by simp [hp]))

section
variable (s0 : Arm64.State) {F : Array Atom} {B : Array Nat} (hw : wfTab F B = true)
  {R : List DRegion} (hR : RegionsOk R s0)
include hw hR

local notation "VV" => avals (eOf s0) (mOf s0) F

theorem memOf_outside (zone : Nat) (m : Mem) {x : Word} (hx : ¬ (Spec.stackRegion s0 zone).mem x) :
    ∀ st, memOf VV st m x = memOf VV (outside F zone st) m x
  | [] => rfl
  | (a, w, y) :: rest => by
    have ih := memOf_outside zone m hx rest
    simp only [outside, List.filter_cons]
    split
    · simp only [memOf]
      exact NoCompiler.Rel.Dag.writeLE_congr ih _ _ _
    · rename_i hk
      simp only [memOf]
      rw [writeLE_other]
      · exact ih
      · split at hk
        · rename_i k hb
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hk
          have ea := baseOf_eval (eOf s0) (mOf s0) hw (Prefix.refl F) hb
          simp only [Spec.stackRegion, Shared.Region.mem, Nat.not_lt] at hx
          rw [ea]
          have hsp : eOf s0 31 = A64.reg s0 Reg.sp := by
            rw [eOf_eq s0 hw hR 31 (by decide)]; rfl
          rw [hsp, NoCompiler.Rel.Dag.stack_diff x (A64.reg s0 Reg.sp) k (BitVec.ofNat 64 zone),
            BitVec.toNat_sub]
          have h1 := (x - (A64.reg s0 Reg.sp - BitVec.ofNat 64 zone)).isLt
          have h2 := (k + BitVec.ofNat 64 zone).isLt
          omega
        · simp at hk

theorem memAgree_sound {zone : Nat} {stL stR : List (Lin × Nat × Lin)}
    (h : memAgree F R zone stL stR = true) (m : Mem) {x : Word}
    (hx : ¬ (Spec.stackRegion s0 zone).mem x) : memOf VV stL m x = memOf VV stR m x := by
  unfold memAgree at h
  rw [List.all_eq_true] at h
  by_cases hc : ∃ p ∈ outside F zone stL ++ outside F zone stR, (x - p.1.eval VV).toNat < p.2.1
  · obtain ⟨⟨a, w, y⟩, hp, hlt⟩ := hc
    have hh := h _ hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hh
    obtain ⟨hw8, hrd⟩ := hh
    have hw8' : w ≤ 8 := by rcases hw8 with rfl | rfl <;> omega
    split at hrd
    · rename_i r1 r2 h1 h2
      have e := beq_iff_eq.1 hrd; subst e
      have := readFoot_spec s0 hw hR (Prefix.refl F) a w hw8' m stL r1 h1 _ hlt
      have := readFoot_spec s0 hw hR (Prefix.refl F) a w hw8' m stR r1 h2 _ hlt
      rw [NoCompiler.add_ofNat_sub] at *
      simp_all
    · cases hrd
  · have hn : ∀ st (hs : ∀ p ∈ outside F zone st, p ∈ outside F zone stL ++ outside F zone stR),
        memOf VV (outside F zone st) m x = m x := by
      intro st hs
      apply memOf_none
      intro p hp
      exact Nat.le_of_not_lt fun hl => hc ⟨p, hs p hp, hl⟩
    rw [memOf_outside s0 hw hR zone m hx stL, memOf_outside s0 hw hR zone m hx stR,
      hn stL (fun p hp => List.mem_append_left _ hp), hn stR (fun p hp => List.mem_append_right _ hp)]

end

/-! ## The theorem -/

/-- Evaluate the checked graph against two separate backing memories. -/
def EntryValuesAgree (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (C : DAGCert) (s t : Arm64.State) : Prop :=
  match dagRunA cL DL eL cR DR eR C false with
  | none => False
  | some (ds, _, _) => avals (eOf s) (mOf s) ds.tab = avals (eOf t) (mOf t) ds.tab

/-- Evaluate graph agreement for concrete states, for example in tests. -/
def checkEntryValues (cL : Code) (DL : Dom) (eL : Word) (cR : Code)
    (DR : Dom) (eR : Word) (C : DAGCert) (s t : Arm64.State) : Bool :=
  match dagRunA cL DL eL cR DR eR C false with
  | none => false
  | some (ds, _, _) => (List.range ds.tab.size).all fun i =>
    avals (eOf s) (mOf s) ds.tab i == avals (eOf t) (mOf t) ds.tab i

theorem checkEntryValues_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word}
    {C : DAGCert} {s t : Arm64.State}
    (h : checkEntryValues cL DL eL cR DR eR C s t = true) :
    EntryValuesAgree cL DL eL cR DR eR C s t := by
  unfold checkEntryValues at h
  unfold EntryValuesAgree
  split at h
  · cases h
  · rename_i ds _ _ _
    apply funext
    intro i
    by_cases hi : i < ds.tab.size
    · exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    · rw [avals, avals]
      simp [hi]

/-- Interpret the accepted shared graph against each run's own entry. -/
theorem dagA_sound_effects {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DAGCert}
    (h : dagCheckA cL DL eL cR DR eR C = true) {s t l r : Arm64.State}
    (pcL : s.pc = eL) (pcR : t.pc = eR)
    (entryL : Rel.RelEntry DL DR s) (entryR : Rel.RelEntry DL DR t)
    (preL : RegionsOk C.regions s) (preR : RegionsOk C.regions t)
    (hrL : Rel.Run cL DL s l) (hrR : Rel.Run cR DR t r) :
    ∃ ds σL σR, dagRunA cL DL eL cR DR eR C false = some (ds, σL, σR) ∧
      wfTab ds.tab ds.bnd = true ∧
      (∀ r ∈ C.outs ++ preservedRegs, σL.regs r.val = σR.regs r.val) ∧
      memAgree ds.tab C.regions C.zone σL.stores σR.stores = true ∧
      FinalOk (avals (eOf s) (mOf s) ds.tab) s σL l ∧
      FinalOk (avals (eOf t) (mOf t) ds.tab) t σR r := by
  obtain ⟨nL, hnL⟩ := hrL.toN
  obtain ⟨nR, hnR⟩ := hrR.toN
  unfold dagCheckA at h
  split at h
  · cases h
  · rename_i ds σL σR hrun
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hw, houts⟩, hmem⟩ := h
    have runs := hrun
    unfold dagRunA at hrun
    simp only [bind, Option.bind] at hrun
    split at hrun
    · cases hrun
    · rename_i p1 hL
      obtain ⟨ds1, σL'⟩ := p1
      simp only at hrun
      split at hrun
      · cases hrun
      · rename_i p2 hR'
        obtain ⟨ds2, σR'⟩ := p2
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        obtain ⟨hpL, hsL⟩ := dRun_spec s hw preL cL DL C.fuel _ _ _ _ _ hL
        obtain ⟨hpR, hsR⟩ := dRun_spec t hw preR cR DR C.fuel _ _ _ _ _ hR'
        have hWR : Within ds2 ds2.tab ds2.bnd := ⟨Prefix.refl _, Prefix.refl _⟩
        have hWL : Within ds1 ds2.tab ds2.bnd := Within.of_le hpR hWR
        have hW0 := Within.of_le hpL hWL
        have hentry : ∀ r < 32, ds2.tab[r]? = some (.entry r) := by
          intro r hr
          apply hW0.1
          simp [entryTab, hr]
        have h30 := hentry 30 (by decide)
        have hag (initial : Arm64.State) (e' : Word) :
            Agree (avals (eOf initial) (mOf initial) ds2.tab)
              (Rel.Gen.entryEnv (M := mach) initial) entrySide (Rel.entrySide e') := by
          unfold Agree
          refine ⟨fun r hr => ?_, fun c hc => ?_, ?_⟩
          · simp only [entrySide, hr, if_true, eval_atom, Rel.entrySide, Tm.W_var]
            rw [avals_spec (eOf initial) (mOf initial) hw (hentry r hr)]; rfl
          · simp [entrySide] at hc
          · simp [Rel.entrySide, memOf, entrySide]
        have hraL : regN s 30 = A64.reg s Reg.x30 := regN_reg s Reg.x30
        have hraR : regN t 30 = A64.reg t Reg.x30 := regN_reg t Reg.x30
        have repL := Rel.Gen.entrySide_rep (M := mach) 30 s eL pcL entryL.live trivial
        have repR := Rel.Gen.entrySide_rep (M := mach) 30 t eR pcR entryR.live trivial
        obtain ⟨fL1, fL2, fL3, fL4⟩ := hsL hWL h30 (by rw [hraL]; exact entryL.retAligned)
          (by rw [hraL]; exact entryL.retL) nL s l _ repL (hag s eL) rfl hnL
        obtain ⟨fR1, fR2, fR3, fR4⟩ := hsR hWR h30 (by rw [hraR]; exact entryR.retAligned)
          (by rw [hraR]; exact entryR.retR) nR t r _ repR (hag t eR) rfl hnR
        exact ⟨ds2, σL', σR', runs, hw, houts, hmem, ⟨fL1, fL2, fL3, fL4⟩,
          ⟨fR1, fR2, fR3, fR4⟩⟩

theorem dagA_sound_independentMemory {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DAGCert}
    (h : dagCheckA cL DL eL cR DR eR C = true) {s t l r : Arm64.State}
    (pcL : s.pc = eL) (pcR : t.pc = eR)
    (entryL : Rel.RelEntry DL DR s) (entryR : Rel.RelEntry DL DR t)
    (preL : RegionsOk C.regions s) (preR : RegionsOk C.regions t)
    (agree : EntryValuesAgree cL DL eL cR DR eR C s t)
    (sameReturn : regN s 30 = regN t 30)
    (hrL : Rel.Run cL DL s l) (hrR : Rel.Run cR DR t r) :
    l.pc = r.pc ∧ l.status = r.status ∧
    (∀ reg ∈ C.outs ++ preservedRegs, A64.reg l reg = A64.reg r reg) ∧
    (∀ x, ¬ (Spec.stackRegion s C.zone).mem x → A64.mem s x = A64.mem t x →
      A64.mem l x = A64.mem r x) := by
  obtain ⟨ds, σL, σR, runs, hw, outs, writes, fL, fR⟩ :=
    dagA_sound_effects h pcL pcR entryL entryR preL preR hrL hrR
  have values : avals (eOf s) (mOf s) ds.tab = avals (eOf t) (mOf t) ds.tab := by
    simpa only [EntryValuesAgree, runs] using agree
  refine ⟨fL.1.trans (sameReturn.trans fR.1.symm), fL.2.1.trans fR.2.1.symm, ?_, ?_⟩
  · intro reg hr
    rw [← regN_reg, ← regN_reg, fL.2.2.1 reg.val reg.isLt, fR.2.2.1 reg.val reg.isLt,
      values, outs reg hr]
  · intro x hx initial
    rw [fL.2.2.2, fR.2.2.2, ← values, memAgree_sound s hw preL writes (mOf s) hx]
    change memOf _ σR.stores (mOf s) x = memOf _ σR.stores (mOf t) x
    induction σR.stores with
    | nil => exact initial
    | cons store rest ih => exact NoCompiler.Rel.Dag.writeLE_congr ih _ _ _

/-- **Soundness of the AArch64 shared-graph checker on a common entry.** -/
theorem dagA_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DAGCert}
    (h : dagCheckA cL DL eL cR DR eR C = true) :
    PartialEquiv cL DL eL cR DR eR (RegionsOk C.regions) ⟨C.outs, C.zone⟩ := by
  intro s l r ⟨pc, entry, pre⟩ left right
  have agrees : EntryValuesAgree cL DL eL cR DR eR C s (s.setPC eR) := by
    unfold EntryValuesAgree
    unfold dagCheckA at h
    split at h
    · cases h
    · rename_i ds sl sr runs
      rw [runs]
      have regs : eOf s = eOf (s.setPC eR) := by cases s; rfl
      have mem : mOf s = mOf (s.setPC eR) := by cases s; rfl
      simp only [← regs, ← mem]
  have entryR : Rel.RelEntry DL DR (s.setPC eR) :=
    ⟨entry.live, entry.retL, entry.retR, entry.retAligned⟩
  obtain ⟨ret, status, regs, mem⟩ := dagA_sound_independentMemory h (t := s.setPC eR)
    pc rfl entry entryR pre pre agrees rfl left right
  exact ⟨ret, status, regs, fun x hx => mem x hx rfl⟩

/-- Check only the scalar dependencies of an observation. A load may
use a different base address in each concrete interpretation. -/
def atomAgrees (T : Array Atom) (scalarRegs : List Nat) (windows : Rel.RegionPair.ReadWindows) :
    Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, i =>
    match T[i]? with
    | none => false
    | some (.entry reg) => scalarRegs.contains reg
    | some (.init op addr) =>
      match baseOf T addr with
      | none => false
      | some (base, offset) => Rel.RegionPair.windowFits windows base offset op
    | some a => a.refs.all (atomAgrees T scalarRegs windows fuel)

theorem atomAgrees_sound {T : Array Atom} {B : Array Nat} (hw : wfTab T B = true)
    {scalarRegs : List Nat} {windows : Rel.RegionPair.ReadWindows} {s t : Arm64.State}
    (registers : ∀ reg ∈ scalarRegs, eOf s reg = eOf t reg)
    (memory : ∀ w ∈ windows, BytesAgree (mOf s) (mOf t) (eOf s w.1) (eOf t w.1) w.2) :
    ∀ fuel i, atomAgrees T scalarRegs windows fuel i = true →
      avals (eOf s) (mOf s) T i = avals (eOf t) (mOf t) T i := by
  intro fuel
  induction fuel with
  | zero => intro i h; simp [atomAgrees] at h
  | succ fuel ih =>
    intro i h
    unfold atomAgrees at h
    split at h
    · cases h
    · rename_i reg found
      rw [avals_spec _ _ hw found, avals_spec _ _ hw found]
      exact registers reg (List.contains_iff_mem.mp h)
    · rename_i op addr found
      split at h
      · cases h
      · rename_i base offset relative
        rw [avals_spec _ _ hw found, avals_spec _ _ hw found]
        simp only [aeval, baseOf_eval (eOf s) (mOf s) hw (Prefix.refl T) relative,
          baseOf_eval (eOf t) (mOf t) hw (Prefix.refl T) relative]
        exact Rel.RegionPair.windowFits_sound memory h
    · rename_i atom _ _ found
      rw [avals_spec _ _ hw found, avals_spec _ _ hw found]
      have refs := List.all_eq_true.mp h
      rw [Atom.aeval_congr _ _ atom (fun j hj => ih j (refs j hj))]
      cases atom <;> simp_all [aeval]

/-- Reuse the AArch64 DAG checker for region-relative reads. Writes to
each side's private stack may differ. Other writes are rejected. -/
def dagCheckARegions (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom)
    (eR : Word) (C : DAGCert) (scalarRegs : List Nat) (windows : Rel.RegionPair.ReadWindows) : Bool :=
  dagCheckA cL DL eL cR DR eR C &&
    match dagRunA cL DL eL cR DR eR C false with
    | none => false
    | some (ds, σL, σR) =>
      ((outside ds.tab C.zone σL.stores).isEmpty && (outside ds.tab C.zone σR.stores).isEmpty) &&
        C.outs.all fun r => (σL.regs r.val).refs.all (atomAgrees ds.tab scalarRegs windows ds.tab.size)

theorem dagCheckARegions_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DAGCert}
    {scalarRegs : List Nat} {windows : Rel.RegionPair.ReadWindows}
    (checked : dagCheckARegions cL DL eL cR DR eR C scalarRegs windows = true)
    {s t l r : Arm64.State} (pcL : s.pc = eL) (pcR : t.pc = eR)
    (entryL : Rel.RelEntry DL DR s) (entryR : Rel.RelEntry DL DR t)
    (preL : RegionsOk C.regions s) (preR : RegionsOk C.regions t)
    (registers : ∀ reg ∈ scalarRegs, eOf s reg = eOf t reg)
    (memory : ∀ w ∈ windows, BytesAgree (mOf s) (mOf t) (eOf s w.1) (eOf t w.1) w.2)
    (runL : Rel.Run cL DL s l) (runR : Rel.Run cR DR t r) :
    (l.pc = regN s 30 ∧ l.status = .Running) ∧
    (r.pc = regN t 30 ∧ r.status = .Running) ∧
    (∀ reg ∈ C.outs, A64.reg l reg = A64.reg r reg) ∧
    (∀ x, ¬ (Spec.stackRegion s C.zone).mem x → A64.mem l x = A64.mem s x) ∧
    (∀ x, ¬ (Spec.stackRegion t C.zone).mem x → A64.mem r x = A64.mem t x) := by
  obtain ⟨original, regionCheck⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨ds, σL, σR, runs, wf, outs, _, fL, fR⟩ :=
    dagA_sound_effects original pcL pcR entryL entryR preL preR runL runR
  simp only [runs, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at regionCheck
  obtain ⟨⟨frameL, frameR⟩, values⟩ := regionCheck
  refine ⟨⟨fL.1, fL.2.1⟩, ⟨fR.1, fR.2.1⟩, ?_, ?_, ?_⟩
  · intro reg member
    rw [← regN_reg, ← regN_reg, fL.2.2.1 reg.val reg.isLt, fR.2.2.1 reg.val reg.isLt,
      ← outs reg (List.mem_append_left _ member)]
    apply NoCompiler.Rel.Dag.Lin.eval_congr
    intro atom listed
    exact atomAgrees_sound wf registers memory _ _ (values reg member atom listed)
  · intro x hx
    rw [fL.2.2.2, memOf_outside s wf preL C.zone (mOf s) hx, frameL]
    rfl
  · intro x hx
    rw [fR.2.2.2, memOf_outside t wf preR C.zone (mOf t) hx, frameR]
    rfl

end NoCompiler.A64.Rel.Dag
