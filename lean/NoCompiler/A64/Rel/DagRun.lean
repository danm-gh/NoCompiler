import NoCompiler.A64.Rel.DagStep

/-!
# Runs and the theorem of the AArch64 shared-graph checker (`dagA_sound`)

A run of the machine from a state the general checker's side represents, agreeing with the side
here, follows the instructions `dRun` follows: each step is the general checker's symbolic
step (`sym_sound`), or a jump, or the return. At the return the registers and memory are the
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
            obtain ⟨m, hst, hx, hrun'⟩ := hstep (by rintro rfl; simp [dJump] at hj) n s sf σt hr hpc hrun
            have hspc : s.pc = pc := hr.pcEq hpc
            cases i with
            | b off =>
              simp only [dJump, Option.some.injEq, Prod.mk.injEq] at hj
              obtain ⟨rfl, rfl⟩ := hj
              have hcov := sym_sound.sound c tld ρ0 σt s _ pc (fun _ _ _ => rfl) hr hpc
                (hra.symm ▸ hal) rfl hst
              simp only [isa, sym, hi, step1, Rel.Gen.Covers] at hcov
              exact hrest hF hent hal hout m _ sf _ hcov (ha.pc _) rfl hrun'
            | bl off =>
              simp only [dJump, Option.some.injEq, Prod.mk.injEq] at hj
              obtain ⟨rfl, rfl⟩ := hj
              have hcov := sym_sound.sound c tld ρ0 σt s _ pc (fun _ _ _ => rfl) hr hpc
                (hra.symm ▸ hal) rfl hst
              simp only [isa, sym, hi, step1, Rel.Gen.Covers] at hcov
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
              obtain ⟨m, hst, _, hrun'⟩ := hstep (by rintro rfl; simp [dStep] at hs) n s sf σt hr hpc hrun
              obtain ⟨σt', hs1, hpc1, ha1⟩ := hag (Within.of_le hp' hF) σt ha
              have hcov := sym_sound.sound c tld ρ0 σt s _ pc (fun _ _ _ => rfl) hr hpc
                (hra.symm ▸ hal) rfl hst
              simp only [isa, sym, hi, hs1, Rel.Gen.Covers] at hcov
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
          simp only [Spec.stackRegion, Region.mem, Nat.not_lt] at hx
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

/-- **Soundness of the AArch64 shared-graph checker.** -/
theorem dagA_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DAGCert}
    (h : dagCheckA cL DL eL cR DR eR C = true) :
    PartialEquiv cL DL eL cR DR eR (RegionsOk C.regions) ⟨C.outs, C.zone⟩ := by
  intro s sL sR ⟨hpc, hent, hpre⟩ hrL hrR
  obtain ⟨nL, hnL⟩ := hrL.toN
  obtain ⟨nR, hnR⟩ := hrR.toN
  unfold dagCheckA at h
  split at h
  · cases h
  · rename_i ds σL σR hrun
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hw, houts⟩, hmem⟩ := h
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
        obtain ⟨hpL, hsL⟩ := dRun_spec s hw hpre cL DL C.fuel _ _ _ _ _ hL
        obtain ⟨hpR, hsR⟩ := dRun_spec s hw hpre cR DR C.fuel _ _ _ _ _ hR'
        have hWR : Within ds2 ds2.tab ds2.bnd := ⟨Prefix.refl _, Prefix.refl _⟩
        have hWL : Within ds1 ds2.tab ds2.bnd := Within.of_le hpR hWR
        have hW0 := Within.of_le hpL hWL
        have hentry : ∀ r < 32, ds2.tab[r]? = some (.entry r) := by
          intro r hr
          apply hW0.1
          simp [entryTab, hr]
        have h30 := hentry 30 (by decide)
        have hra : regN s 30 = A64.reg s Reg.x30 := regN_reg s Reg.x30
        have hal : aligned (regN s 30) 4 := by rw [hra]; exact hent.retAligned
        -- the entry sides agree
        have hag : ∀ s' : Arm64.State, Rel.Gen.entryEnv (M := mach) s' = Rel.Gen.entryEnv (M := mach) s →
            ∀ e', Agree (avals (eOf s) (mOf s) ds2.tab) (Rel.Gen.entryEnv (M := mach) s') entrySide
              (Rel.entrySide e') := by
          intro s' hs' e'
          rw [hs']
          unfold Agree
          refine ⟨fun r hr => ?_, fun c hc => ?_, ?_⟩
          · simp only [entrySide, hr, if_true, eval_atom, Rel.entrySide, Tm.W_var]
            rw [avals_spec (eOf s) (mOf s) hw (hentry r hr)]; rfl
          · simp [entrySide] at hc
          · simp [Rel.entrySide, memOf, entrySide]
        have repL := Rel.Gen.entrySide_rep (M := mach) 30 s eL hpc hent.live
        have hsetR : Rel.Gen.entryEnv (M := mach) (s.setPC eR) = Rel.Gen.entryEnv (M := mach) s := by
          have : Rel.Gen.regN (M := mach) (s.setPC eR) = Rel.Gen.regN (M := mach) s := by
            funext r; simp [Rel.Gen.regN, mach.setPc_reg]; rfl
          simp only [Rel.Gen.entryEnv, this]; rfl
        have repR := Rel.Gen.entrySide_rep (M := mach) 30 (s.setPC eR) eR rfl hent.live
        rw [hsetR] at repR
        obtain ⟨fL1, fL2, fL3, fL4⟩ := hsL hWL h30 hal (by rw [hra]; exact hent.retL) nL s sL _ repL
          (hag s rfl eL) rfl hnL
        obtain ⟨fR1, fR2, fR3, fR4⟩ := hsR hWR h30 hal (by rw [hra]; exact hent.retR) nR (s.setPC eR) sR _
          repR (hag s rfl eR) rfl hnR
        refine ⟨by rw [fL1, fR1], by rw [fL2, fR2], fun r hr => ?_, fun x hx => ?_⟩
        · rw [← regN_reg, ← regN_reg, fL3 r.val r.isLt, fR3 r.val r.isLt, houts r hr]
        · show A64.mem sL x = A64.mem sR x
          rw [fL4, fR4]
          exact memAgree_sound s hw hpre hmem (mOf s) hx

end NoCompiler.A64.Rel.Dag
