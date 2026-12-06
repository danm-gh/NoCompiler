import NoCompiler.Rel.Symbolic.DagNNorm
import NoCompiler.Rel.Composition.RegionPair

/-!
# Soundness of the normalizing shared-graph checker: the runs (`dagN_sound`)

Part 5: loads, one instruction, a run of one side, the memory outside the stack, and the
theorem. The structure follows `Rel/DagSound.lean`; values are taken in the final table `F`, and
the normalizers' results come from `norm_ok` (Rel/DagNNorm.lean), which needs every atom of `F`
within its claimed bound (`bounds_hold`, from the input bounds of the precondition).
-/
namespace NoCompiler.Rel.DagN
open NoCompiler NoCompiler.Rel
open NoCompiler.Rel.Dag (sumT DSide inRegion RegionsOk isRet regionOf eval_const eval_atom
  eval_add eval_scale eval_sub eval_isConst memOf DRep DSide.get_set DSide.set_stores DRep.set
  writeLE_congr stack_diff)

set_option linter.unusedSectionVars false

local notation "L" => NoCompiler.Rel.Dag.Lin

theorem baseOf_evalP (s0 : State) {T F : Tab} {B : Inputs} (hw : wfTabN F B = true) (hT : Prefix T F)
    {a : L} {r : Nat} {k : Word} (h : baseOf T a = some (r, k)) :
    a.eval (vals s0 F) = regN s0 r + k :=
  Dag.baseOfWith_eval (entryAt_eval s0 hw hT) h

theorem misses_spec (s0 : State) {T F : Tab} {B : Inputs} (hw : wfTabN F B = true) (hT : Prefix T F)
    {R : List NoCompiler.Rel.Dag.Region} (hR : RegionsOk R s0) {a b : L} {n w : Nat} (hn : n ≤ 8)
    (h : misses T R a n b w = true) :
    ∀ i < n, w ≤ (a.eval (vals s0 F) + BitVec.ofNat 64 i - b.eval (vals s0 F)).toNat :=
  Dag.missesWith_spec (entryAt_eval s0 hw hT) hR hn h

theorem dLoad_spec (s0 : State) {F : Tab} {B : Inputs} (hw : wfTabN F B = true) {R : List NoCompiler.Rel.Dag.Region}
    (hR : RegionsOk R s0) (op : LdOp) (a : L) :
    ∀ (st : List (L × Nat × L)) (ds ds' : DS) (x : L), dLoad B ds R op a st = some (ds', x) →
      Prefix ds.tab ds'.tab ∧ (Prefix ds'.tab F →
        x.eval (vals s0 F) = loadVal op (memOf (vals s0 F) st s0.mem) (a.eval (vals s0 F)))
  | [], ds, ds', x, h => by
    simp only [dLoad, Option.some.injEq] at h
    obtain ⟨hp, he⟩ := mkAtom_spec s0 hw ds (.init op a)
    have e1 : ds' = (mkAtom B ds (.init op a)).1 := by rw [h]
    have e2 : x = (mkAtom B ds (.init op a)).2 := by rw [h]
    subst e1; subst e2
    exact ⟨hp, fun hF => by rw [he hF]; rfl⟩
  | (b, w, y) :: rest, ds, ds', x, h => by
    simp only [dLoad] at h
    split at h
    · rename_i hab
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hab
      cases h
      exact ⟨Prefix.refl _, fun _ => by simp only [memOf, loadVal]; rw [read64_writeLE_same]⟩
    · split at h
      · rename_i hm
        obtain ⟨hp, he⟩ := dLoad_spec s0 hw hR op a rest ds ds' x h
        refine ⟨hp, fun hF => ?_⟩
        rw [he hF]
        simp only [memOf]
        apply loadVal_congr
        rw [readLE_writeLE_out]
        intro i hi
        exact misses_spec s0 hw (hp.trans hF) hR (by cases op <;> simp [LdOp.width]) hm i hi
      · cases h

/-! ## Steps -/

section
variable (s0 : State) {F : Tab} {B : Inputs} (hw : wfTabN F B = true)
include hw

theorem rwopN_spec (ds : DS) (op : RWOp) (x y : L) :
    Sem s0 F ds (rwopN B ds op x y) (evalRW op (x.eval (vals s0 F)) (y.eval (vals s0 F))) := by
  unfold rwopN
  split
  · rename_i h; simp only [Bool.and_eq_true] at h
    exact Sem.same fun _ => by rw [eval_const, eval_isConst h.1, eval_isConst h.2]
  · exact mk_sem s0 hw ds _ rfl

theorem uopN_spec (ds : DS) (op : UOp) (x : L) :
    Sem s0 F ds (if x.isConst = true then (ds, .const (evalU op x.c)) else mkAtom B ds (.uop op x))
      (evalU op (x.eval (vals s0 F))) := by
  split
  · rename_i h; exact Sem.same fun _ => by rw [eval_const, eval_isConst h]
  · exact mk_sem s0 hw ds _ rfl

theorem shwN_spec (ds : DS) (op : ShWOp) (x : L) (n : Nat) :
    Sem s0 F ds (if x.isConst = true then (ds, .const (evalShW op x.c n)) else mkAtom B ds (.shw op x n))
      (evalShW op (x.eval (vals s0 F)) n) := by
  split
  · rename_i h; exact Sem.same fun _ => by rw [eval_const, eval_isConst h]
  · exact mk_sem s0 hw ds _ rfl

theorem dShN_spec {C : Ctx} (hB : C.B = B) (hN : NormOK s0 F C.B C.rules C.fuel) (ds : DS) (op : ShOp)
    (x : L) (n : Nat) : Sem s0 F ds (dSh C ds op x n) (evalSh op (x.eval (vals s0 F)) n) := by
  subst hB
  unfold dSh
  split
  · rename_i h; exact Sem.same fun _ => by rw [eval_const, eval_isConst h]
  · split
    · exact Sem.same fun _ => by rw [eval_scale]; simp only [evalSh]; rw [shl_eq]
    · exact hN.hSrl ds x n
    · exact mk_sem s0 hw ds _ rfl

variable {R : List NoCompiler.Rel.Dag.Region} (hR : RegionsOk R s0)
include hR

theorem dStep_spec {C : Ctx} (hB : C.B = B) (hRC : C.R = R) (hN : NormOK s0 F C.B C.rules C.fuel)
    {ds ds' : DS} {pc : Word} {σ σ' : DSide} {i : Instr}
    (h : dStep C ds pc σ i = some (ds', σ')) :
    Prefix ds.tab ds'.tab ∧ (Prefix ds'.tab F → ∀ s s', DRep s0 (vals s0 F) σ s → s.pc = pc →
      exec i s = some s' → DRep s0 (vals s0 F) σ' s' ∧ s'.pc = pc + 4) := by
  have hreg := fun {σ s} (hr : DRep s0 (vals s0 F) σ s) (r : Reg) => hr.2.2.1 r
  cases i with
  | lui rd imm =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Prefix.refl _, fun _ s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    exact ⟨hr.set _ _ _ (by simp) _, by simp [hpc]⟩
  | auipc rd imm =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Prefix.refl _, fun _ s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    exact ⟨hr.set _ _ _ (by simp [hpc]) _, by simp [hpc]⟩
  | iop op rd rs1 imm =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := hN.hRop ds (iopR op) (σ.get rs1) (.const (imm.signExtend 64))
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF, eval_const, ← hreg hr, evalI_iopR]
  | rop op rd rs1 rs2 =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := hN.hRop ds op (σ.get rs1) (σ.get rs2)
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF, ← hreg hr, ← hreg hr]
  | rwop op rd rs1 rs2 =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := rwopN_spec s0 hw ds op (σ.get rs1) (σ.get rs2)
    rw [← hB] at hp he
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF, ← hreg hr, ← hreg hr]
  | addiw rd rs1 imm =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := rwopN_spec s0 hw ds .addw (σ.get rs1) (.const (imm.signExtend 64))
    rw [← hB] at hp he
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF, ← hreg hr, eval_const, sext32_add]
  | uop op rd rs1 =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := uopN_spec s0 hw ds op (σ.get rs1)
    rw [← hB] at hp he
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF, ← hreg hr]
  | shift op rd rs1 sh =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := dShN_spec s0 hw hB hN ds op (σ.get rs1) sh.toNat
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF, ← hreg hr]
  | shiftw op rd rs1 sh =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp, he⟩ := shwN_spec s0 hw ds op (σ.get rs1) sh.toNat
    rw [← hB] at hp he
    refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
    simp only [exec] at hx; cases hx
    refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
    rw [he hF, ← hreg hr]
  | load op rd rs1 off =>
    simp only [dStep] at h
    split at h
    · rename_i r hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hRC, hB] at hl
      obtain ⟨hp, he⟩ := dLoad_spec s0 hw hR op _ _ ds r.1 r.2 hl
      refine ⟨hp, fun hF s s' hr hpc hx => ?_⟩
      simp only [exec] at hx
      split at hx
      · cases hx
        refine ⟨hr.set _ _ _ ?_ _, by simp [hpc]⟩
        rw [he hF, eval_add, eval_const, ← hreg hr, ← hr.2.2.2]; rfl
      · cases hx
    · cases h
  | store op rs1 rs2 off =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Prefix.refl _, fun _ s s' hr hpc hx => ?_⟩
    simp only [exec] at hx
    split at hx
    · cases hx
      obtain ⟨hx0, ht, hr', hm⟩ := hr
      refine ⟨⟨by simp [hx0], by simp [ht], fun r => by simp [hr' r, Dag.DSide.get], ?_⟩, by simp [hpc]⟩
      simp only [State.setPc_mem, State.setMem_mem, memOf, eval_add, eval_const]
      rw [← hr' rs1, ← hr' rs2, hm]; rfl
    · cases hx
  | jal | jalr | branch | ecall | unimp => simp [dStep] at h

theorem dRun_spec {C : Ctx} (hB : C.B = B) (hRC : C.R = R) (hN : NormOK s0 F C.B C.rules C.fuel)
    (c : Code) (D : Dom) (ira : Nat) :
    ∀ (fuel : Nat) (ds : DS) (σ : DSide) (pc : Word) (dsF : DS) (σF : DSide),
      dRun c D C ira fuel ds σ pc = some (dsF, σF) →
      Prefix ds.tab dsF.tab ∧ (Prefix dsF.tab F → (F[ira]?.map (·.1)) = some (.entry 1) →
        aligned (regN s0 1) 4 → ¬ D.mem (regN s0 1) →
        ∀ n s sf, DRep s0 (vals s0 F) σ s → s.pc = pc → RunN c D n s sf →
          DRep s0 (vals s0 F) σF sf ∧ sf.pc = regN s0 1) := by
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
        have hstep : ∀ n s sf, DRep s0 (vals s0 F) σ s → s.pc = pc → RunN c D n s sf →
            ∃ s1 m, exec i s = some s1 ∧ RunN c D m s1 sf ∧ m < n := by
          intro n s sf hr hpc hrun
          cases hrun with
          | done hf =>
            rcases hf with hf | hf
            · exact absurd (hpc ▸ hD) hf
            · exact absurd hr.1 hf
          | step _ hst hrun' =>
            cases hst with
            | exec _ hi' _ hx =>
              rw [hpc, hi] at hi'; cases hi'
              exact ⟨_, _, hx, hrun', by omega⟩
            | sys _ hi' _ _ =>
              rw [hpc, hi] at hi'; cases hi'
              simp [isRet, dStep] at h
        split at h
        · rename_i hret
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨Prefix.refl _, fun hF hira hal hout n s sf hr hpc hrun => ?_⟩
          obtain ⟨s1, m, hx, hrun', _⟩ := hstep n s sf hr hpc hrun
          cases i with
          | jalr rd rs1 off =>
            simp only [isRet, Bool.and_eq_true, beq_iff_eq] at hret
            obtain ⟨hrd, ht⟩ := hret
            cases he : F[ira]? with
            | none => rw [he] at hira; cases hira
            | some e =>
            rw [he] at hira
            simp only [Option.map_some, Option.some.injEq] at hira
            have hra : s.reg rs1 + off.signExtend 64 = regN s0 1 := by
              have := congrArg (Dag.Lin.eval (vals s0 F)) ht
              rw [eval_add, eval_const, eval_atom, vals_spec s0 hw he, hira, ← hr.2.2.1] at this
              simpa [Atom.eval] using this
            have hrd0 : rd = 0 := Fin.ext hrd
            subst hrd0
            simp only [exec, jumpTo, hra, and_not_one_of_aligned hal, if_pos hal] at hx
            cases hx
            have hf : Final D ((s.setReg 0 (s.pc + 4)).setPc (regN s0 1)) := .inl (by simpa using hout)
            have := hrun'.final hf
            subst this
            refine ⟨⟨by simp [hr.1], by simp [hr.2.1], fun r => ?_, by simp [hr.2.2.2]⟩, by simp⟩
            rw [State.setPc_reg, State.reg_setReg]
            by_cases h0 : r = 0
            · simp [h0, Dag.DSide.get]
            · rw [if_neg h0, if_neg h0]; exact hr.2.2.1 r
          | _ => simp [isRet] at hret
        · split at h
          · rename_i ds' σ' hs
            obtain ⟨hp, hst⟩ := dStep_spec s0 hw hR hB hRC hN hs
            obtain ⟨hp', hrest⟩ := ih ds' σ' (pc + 4) dsF σF h
            refine ⟨hp.trans hp', fun hF hira hal hout n s sf hr hpc hrun => ?_⟩
            obtain ⟨s1, m, hx, hrun', _⟩ := hstep n s sf hr hpc hrun
            obtain ⟨hr1, hpc1⟩ := hst (hp'.trans hF) s s1 hr hpc hx
            exact hrest hF hira hal hout m s1 sf hr1 hpc1 hrun'
          · cases h
    · cases h

end

/-! ## The memory outside the stack -/

theorem memOf_outside (s0 : State) {F : Tab} {B : Inputs} (hw : wfTabN F B = true) (zone : Nat) (m : Mem)
    {x : Word} (hx : ¬ (Spec.stackRegion s0 zone).mem x) :
    ∀ st, memOf (vals s0 F) st m x = memOf (vals s0 F) (outside F zone st) m x
  | [] => rfl
  | (a, w, y) :: rest => by
    have ih := memOf_outside s0 hw zone m hx rest
    simp only [outside, List.filter_cons]
    split
    · simp only [memOf]
      exact writeLE_congr ih _ _ _
    · rename_i hk
      simp only [memOf]
      rw [writeLE_other]
      · exact ih
      · split at hk
        · rename_i k hb
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hk
          have ea := baseOf_evalP s0 hw (Prefix.refl F) hb
          simp only [Spec.stackRegion, Shared.Region.mem, Nat.not_lt] at hx
          rw [ea]
          have hsp : regN s0 2 = s0.reg Reg.sp := rfl
          rw [hsp, stack_diff x (s0.reg Reg.sp) k (BitVec.ofNat 64 zone), BitVec.toNat_sub]
          have h1 := (x - (s0.reg Reg.sp - BitVec.ofNat 64 zone)).isLt
          have h2 := (k + BitVec.ofNat 64 zone).isLt
          omega
        · simp at hk

/-! ## The theorem -/

/-- Relate the values of the shared symbolic graph under two concrete entries.
The graph records the reads actually used by the certificate. The backing
memories may differ, including at addresses the graph never reads. -/
def entryTable (cL : Code) (DL : Dom) (eL : Word)
    (cR : Code) (DR : Dom) (eR : Word) (C : DagCertN) : Option Tab :=
  match dRun cL DL C.ctx entryRa C.fuel entryDS.1 { regs := entryDS.2 } eL with
  | none => none
  | some (ds, _) =>
    match dRun cR DR C.ctx entryRa C.fuel ds { regs := entryDS.2 } eR with
    | none => none
    | some (ds, _) => some ds.tab

def EntryValuesAgree (cL : Code) (DL : Dom) (eL : Word)
    (cR : Code) (DR : Dom) (eR : Word) (C : DagCertN) (left right : State) : Prop :=
  match entryTable cL DL eL cR DR eR C with
  | none => False
  | some tab => vals left tab = vals right tab

/-- Check agreement for concrete entries by evaluating the bounded graph. -/
def checkEntryValues (cL : Code) (DL : Dom) (eL : Word)
    (cR : Code) (DR : Dom) (eR : Word) (C : DagCertN) (left right : State) : Bool :=
  match entryTable cL DL eL cR DR eR C with
  | none => false
  | some tab => (List.range tab.size).all fun i => vals left tab i == vals right tab i

theorem checkEntryValues_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word}
    {C : DagCertN} {left right : State}
    (h : checkEntryValues cL DL eL cR DR eR C left right = true) :
    EntryValuesAgree cL DL eL cR DR eR C left right := by
  unfold checkEntryValues at h
  unfold EntryValuesAgree
  split at h
  · cases h
  · rename_i tab ht
    apply funext
    intro i
    by_cases hi : i < tab.size
    · exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    · rw [vals_ge _ (Nat.le_of_not_gt hi), vals_ge _ (Nat.le_of_not_gt hi)]

/-- Apply the existing checker to two executions and interpret the checked
symbolic effects using each execution's own entry valuation. -/
theorem dagN_sound_effects
    {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DagCertN}
    (hrules : ∀ rule ∈ C.rules, rule.Valid) (h : dagCheckN cL DL eL cR DR eR C = true)
    {s t l r : State} (hpcL : s.pc = eL) (hpcR : t.pc = eR)
    (hentL : RelEntry DL DR s) (hentR : RelEntry DL DR t)
    (hpreL : PreN C s) (hpreR : PreN C t)
    (hrL : Run cL DL s l) (hrR : Run cR DR t r) :
    ∃ dsL ds σL σR,
      dRun cL DL C.ctx entryRa C.fuel entryDS.1 { regs := entryDS.2 } eL = some (dsL, σL) ∧
      dRun cR DR C.ctx entryRa C.fuel dsL { regs := entryDS.2 } eR = some (ds, σR) ∧
      wfTabN ds.tab C.inputs = true ∧
      (∀ reg ∈ C.outs, σL.get reg = σR.get reg) ∧
      outside ds.tab C.zone σL.stores = outside ds.tab C.zone σR.stores ∧
      DRep s (vals s ds.tab) σL l ∧ DRep t (vals t ds.tab) σR r ∧
      l.pc = s.reg Reg.ra ∧ r.pc = t.reg Reg.ra := by
  obtain ⟨nL, hnL⟩ := hrL.toN
  obtain ⟨nR, hnR⟩ := hrR.toN
  unfold dagCheckN at h
  split at h
  · cases h
  · rename_i ds1 σL hL
    split at h
    · cases h
    · rename_i ds σR hRun
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hw, hent0⟩, houts⟩, hmem⟩ := h
      simp only [entryOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hent0
      obtain ⟨hira, hregs⟩ := hent0
      have hent_rep (initial : State) (live : initial.exit = none) :
          DRep initial (vals initial ds.tab) { regs := entryDS.2 } initial := by
        refine ⟨live, rfl, fun r => ?_, by simp [memOf]⟩
        by_cases h0 : r = 0
        · subst h0; simp [Dag.DSide.get]
        · have := hregs r.val r.isLt
          simp only [beq_iff_eq, Bool.or_eq_true, show r.val ≠ 0 from fun e => h0 (Fin.ext e), false_or] at this
          simp only [Dag.DSide.get, show r.val ≠ 0 from fun e => h0 (Fin.ext e), if_false]
          revert this
          generalize entryDS.2 r.val = l
          intro this
          obtain ⟨c, t⟩ := l
          simp only at this
          split at this
          · rename_i _ i k
            simp only [Bool.and_eq_true, beq_iff_eq] at this
            obtain ⟨⟨hc, hk⟩, hti⟩ := this
            subst hc; subst hk
            cases he : ds.tab[i]? with
            | none => rw [he] at hti; cases hti
            | some e =>
              rw [he] at hti
              simp only [Option.map_some, Option.some.injEq] at hti
              simp only [Dag.Lin.eval, sumT]
              rw [vals_spec initial hw he, hti]
              simp [Atom.eval, regN, r.isLt]
          · cases this
      have normL := norm_ok s hw (bounds_hold s hw hpreL.2) hrules C.depth
      have normR := norm_ok t hw (bounds_hold t hw hpreR.2) hrules C.depth
      obtain ⟨_, hsL⟩ := dRun_spec s hw hpreL.1 (C := C.ctx) rfl rfl normL cL DL _ C.fuel _ _ _ _ _ hL
      obtain ⟨hpR, hsR⟩ := dRun_spec t hw hpreR.1 (C := C.ctx) rfl rfl normR cR DR _ C.fuel _ _ _ _ _ hRun
      obtain ⟨repL, pcL⟩ := hsL hpR hira hentL.retAligned hentL.retL nL s l
        (hent_rep s hentL.live) hpcL hnL
      obtain ⟨repR, pcR⟩ := hsR (Prefix.refl _) hira hentR.retAligned hentR.retR nR t r
        (hent_rep t hentR.live) hpcR hnR
      exact ⟨ds1, ds, σL, σR, hL, hRun, hw, houts, hmem, repL, repR, pcL, pcR⟩

/-- Run a single checked certificate on separate input memories. The compared
writes outside each stack frame have the same effect on bytes that agreed at
entry. Each run is interpreted against its own backing memory. -/
theorem dagN_sound_independentMemory
    {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DagCertN}
    (hrules : ∀ r ∈ C.rules, r.Valid) (h : dagCheckN cL DL eL cR DR eR C = true)
    {s t l r : State} (hpcL : s.pc = eL) (hpcR : t.pc = eR)
    (hentL : RelEntry DL DR s) (hentR : RelEntry DL DR t)
    (hpreL : PreN C s) (hpreR : PreN C t)
    (agree : EntryValuesAgree cL DL eL cR DR eR C s t)
    (sameTrace : s.trace = t.trace) (sameReturn : s.reg Reg.ra = t.reg Reg.ra)
    (hrL : Run cL DL s l) (hrR : Run cR DR t r) :
    l.pc = r.pc ∧ l.exit = r.exit ∧ l.trace = r.trace ∧
    (∀ reg ∈ C.outs, l.reg reg = r.reg reg) ∧
    (∀ x, ¬ (Spec.stackRegion s C.zone).mem x →
      ¬ (Spec.stackRegion t C.zone).mem x → s.mem x = t.mem x → l.mem x = r.mem x) := by
  obtain ⟨ds1, ds, σL, σR, hL, hRun, hw, houts, hmem, repL, repR, pcL, pcR⟩ :=
    dagN_sound_effects hrules h hpcL hpcR hentL hentR hpreL hpreR hrL hrR
  have values : vals s ds.tab = vals t ds.tab := by
    simpa only [EntryValuesAgree, entryTable, hL, hRun] using agree
  refine ⟨pcL.trans (sameReturn.trans pcR.symm), by rw [repL.1, repR.1],
    repL.2.1.trans (sameTrace.trans repR.2.1.symm), ?_, ?_⟩
  · intro reg hreg
    rw [repL.2.2.1, repR.2.2.1, houts reg hreg, values]
  · intro x outL outR before
    rw [repL.2.2.2, repR.2.2.2, memOf_outside s hw C.zone s.mem outL,
      memOf_outside t hw C.zone t.mem outR σR.stores, hmem, values]
    generalize outside ds.tab C.zone σR.stores = stores
    induction stores with
    | nil => exact before
    | cons store rest ih => exact writeLE_congr ih _ _ _

/-- Readable input windows identified by an entry register and length.
The two executions bind the register to their respective base addresses. -/
abbrev ReadWindows := RegionPair.ReadWindows

def WindowsAgree (windows : ReadWindows) (s t : State) : Prop :=
  ∀ w ∈ windows, BytesAgree s.mem t.mem (regN s w.1) (regN t w.1) w.2

/-- Check agreement only for atoms needed as values. An initial load uses
a matching window and consumes the address as an offset, not a scalar. -/
def atomAgrees (T : Tab) (scalarRegs : List Nat) (windows : ReadWindows) :
    Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, i =>
    match T[i]? with
    | none => false
    | some (.entry reg, _) => scalarRegs.contains reg
    | some (.init op addr, _) =>
      match baseOf T addr with
      | none => false
      | some (base, offset) =>
        RegionPair.windowFits windows base offset op
    | some (a, _) => a.refs.all (atomAgrees T scalarRegs windows fuel)

theorem atomAgrees_sound {T : Tab} {B : Inputs} (hw : wfTabN T B = true)
    {scalarRegs : List Nat} {windows : ReadWindows} {s t : State}
    (registers : ∀ reg ∈ scalarRegs, regN s reg = regN t reg)
    (memory : WindowsAgree windows s t) :
    ∀ fuel i, atomAgrees T scalarRegs windows fuel i = true → vals s T i = vals t T i := by
  intro fuel
  induction fuel with
  | zero => intro i h; simp [atomAgrees] at h
  | succ fuel ih =>
    intro i h
    unfold atomAgrees at h
    split at h
    · cases h
    · rename_i reg bound found
      rw [vals_spec s hw found, vals_spec t hw found]
      exact registers reg (List.contains_iff_mem.mp h)
    · rename_i op addr bound found
      split at h
      · cases h
      · rename_i base offset relative
        rw [vals_spec s hw found, vals_spec t hw found]
        simp only [Atom.eval, baseOf_evalP s hw (Prefix.refl T) relative,
          baseOf_evalP t hw (Prefix.refl T) relative]
        exact RegionPair.windowFits_sound memory h
    · rename_i atom bound _ _ found
      rw [vals_spec s hw found, vals_spec t hw found]
      have refs := List.all_eq_true.mp h
      rw [Atom.eval_congr s atom (fun j hj => ih j (refs j hj))]
      cases atom <;> simp_all [Atom.eval]

/-- Use the existing normalized DAG checker with region-relative loads.
This variant checks scalar observations and frames writes within each
caller's private stack zone. It rejects writes to other regions. -/
def dagCheckNRegions (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom)
    (eR : Word) (C : DagCertN) (scalarRegs : List Nat) (windows : ReadWindows) : Bool :=
  dagCheckN cL DL eL cR DR eR C &&
    match dRun cL DL C.ctx entryRa C.fuel entryDS.1 { regs := entryDS.2 } eL with
    | none => false
    | some (dsL, σL) =>
      match dRun cR DR C.ctx entryRa C.fuel dsL { regs := entryDS.2 } eR with
      | none => false
      | some (ds, _) =>
        (outside ds.tab C.zone σL.stores).isEmpty &&
          C.outs.all fun r => (σL.get r).refs.all (atomAgrees ds.tab scalarRegs windows ds.tab.size)

theorem dagCheckNRegions_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DagCertN}
    {scalarRegs : List Nat} {windows : ReadWindows}
    (rules : ∀ rule ∈ C.rules, rule.Valid)
    (checked : dagCheckNRegions cL DL eL cR DR eR C scalarRegs windows = true)
    {s t l r : State} (pcL : s.pc = eL) (pcR : t.pc = eR)
    (entryL : RelEntry DL DR s) (entryR : RelEntry DL DR t)
    (preL : PreN C s) (preR : PreN C t)
    (registers : ∀ reg ∈ scalarRegs, regN s reg = regN t reg)
    (memory : WindowsAgree windows s t)
    (runL : Run cL DL s l) (runR : Run cR DR t r) :
    (l.pc = s.reg Reg.ra ∧ l.exit = none ∧ l.trace = s.trace) ∧
    (r.pc = t.reg Reg.ra ∧ r.exit = none ∧ r.trace = t.trace) ∧
    (∀ reg ∈ C.outs, l.reg reg = r.reg reg) ∧
    (∀ x, ¬ (Spec.stackRegion s C.zone).mem x → l.mem x = s.mem x) ∧
    (∀ x, ¬ (Spec.stackRegion t C.zone).mem x → r.mem x = t.mem x) := by
  obtain ⟨original, regionCheck⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨dsL, ds, σL, σR, left, right, wf, outs, writes, repL, repR, pcOutL, pcOutR⟩ :=
    dagN_sound_effects rules original pcL pcR entryL entryR preL preR runL runR
  simp only [left, right, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at regionCheck
  obtain ⟨frame, values⟩ := regionCheck
  refine ⟨⟨pcOutL, repL.1, repL.2.1⟩, ⟨pcOutR, repR.1, repR.2.1⟩, ?_, ?_, ?_⟩
  · intro reg member
    rw [repL.2.2.1, repR.2.2.1, ← outs reg member]
    apply Dag.Lin.eval_congr
    intro atom listed
    exact atomAgrees_sound wf registers memory _ _ (values reg member atom listed)
  · intro x outsideStack
    rw [repL.2.2.2, memOf_outside s wf C.zone s.mem outsideStack, frame]
    rfl
  · intro x outsideStack
    rw [repR.2.2.2, memOf_outside t wf C.zone t.mem outsideStack, ← writes, frame]
    rfl

private theorem vals_setPc (s : State) (pc : Word) (tab : Tab) (i : Nat) :
    vals (s.setPc pc) tab i = vals s tab i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [vals, vals]
    split
    · rename_i hi
      have evals (v : Nat → Word) :
          tab[i].1.eval (s.setPc pc) v = tab[i].1.eval s v := by
        cases tab[i].1 <;> rfl
      rw [evals]
      congr 1
      funext j
      split
      · exact ih j (by assumption)
      · rfl
    · rfl

/-- The original common-entry guarantee is the diagonal instance. -/
theorem dagN_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DagCertN}
    (hrules : ∀ r ∈ C.rules, r.Valid) (h : dagCheckN cL DL eL cR DR eR C = true) :
    PartialEquiv cL DL eL cR DR eR (PreN C) ⟨C.outs, C.zone⟩ := by
  intro s l r pc entry pre left right
  have agrees : EntryValuesAgree cL DL eL cR DR eR C s (s.setPc eR) := by
    unfold EntryValuesAgree entryTable
    unfold dagCheckN at h
    split at h
    · cases h
    · rename_i ds σ runL
      rw [runL]
      split at h
      · cases h
      · rename_i ds' σ' runR
        simp only [runR]
        -- The symbolic table depends only on registers and memory, which setPc preserves.
        exact funext fun i => (vals_setPc s eR ds'.tab i).symm
  have entryR : RelEntry DL DR (s.setPc eR) :=
    ⟨entry.live, entry.retL, entry.retR, entry.retAligned⟩
  obtain ⟨ret, exit, trace, regs, mem⟩ :=
    dagN_sound_independentMemory hrules h (t := s.setPc eR) pc rfl entry entryR pre pre agrees rfl rfl left right
  exact ⟨ret, exit, trace, regs, fun x hx => mem x hx hx rfl⟩

end NoCompiler.Rel.DagN
