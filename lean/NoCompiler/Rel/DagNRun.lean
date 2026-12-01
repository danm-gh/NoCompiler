import NoCompiler.Rel.DagNNorm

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
  regionOf_spec shift_diff base_diff base_diff' toNat_add_ofNat lin_one writeLE_congr stack_diff)

set_option linter.unusedSectionVars false

local notation "L" => NoCompiler.Rel.Dag.Lin

theorem baseOf_evalP (s0 : State) {T F : Tab} {B : Inputs} (hw : wfTabN F B = true) (hT : Prefix T F)
    {a : L} {r : Nat} {k : Word} (h : baseOf T a = some (r, k)) : a.eval (vals s0 F) = regN s0 r + k := by
  unfold baseOf at h
  split at h
  · rename_i i k' ht
    split at h
    · rename_i hk
      split at h
      · rename_i e he
        cases h
        simp only [Dag.Lin.eval, ht, sumT, hk]
        rw [vals_spec s0 hw (hT _ _ he)]
        simp [Atom.eval, BitVec.add_comm]
      · cases h
    · cases h
  · cases h

theorem misses_spec (s0 : State) {T F : Tab} {B : Inputs} (hw : wfTabN F B = true) (hT : Prefix T F)
    {R : List NoCompiler.Rel.Dag.Region} (hR : RegionsOk R s0) {a b : L} {n w : Nat} (hn : n ≤ 8)
    (h : misses T R a n b w = true) :
    ∀ i < n, w ≤ (a.eval (vals s0 F) + BitVec.ofNat 64 i - b.eval (vals s0 F)).toNat := by
  intro i hi
  have hi64 : i < 2 ^ 64 := by omega
  unfold misses at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    obtain ⟨ht, hall⟩ := h
    simp only [Dag.Lin.eval, ht]
    rw [shift_diff, toNat_add_ofNat _ hi64]
    exact hall i hi
  · split at h
    · rename_i ra ka rb kb hA hB
      split at h
      · rename_i i' j' hi' hj'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        obtain ⟨hne, hwr⟩ := h
        obtain ⟨hi1, hr1, hk1⟩ := regionOf_spec hi'
        obtain ⟨hj1, hr2, hk2⟩ := regionOf_spec hj'
        rw [NoCompiler.Rel.Dag.wrOf_eq hi1, NoCompiler.Rel.Dag.wrOf_eq hj1] at hwr
        have ea := baseOf_evalP s0 hw hT hA
        have eb := baseOf_evalP s0 hw hT hB
        apply Nat.le_of_not_lt
        intro hlt
        apply hR i' j' hi1 hj1 hne hwr (a.eval (vals s0 F) + BitVec.ofNat 64 i)
        · unfold inRegion
          rw [ea, hr1, base_diff, toNat_add_ofNat _ hi64]
          have := (ka - R[i'].2.1).isLt
          omega
        · unfold inRegion
          rw [hr2, base_diff' _ _ kb, ← eb, BitVec.toNat_add]
          have := (kb - R[j'].2.1).isLt
          omega
      · cases h
    · cases h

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
          simp only [Spec.stackRegion, Region.mem, Nat.not_lt] at hx
          rw [ea]
          have hsp : regN s0 2 = s0.reg Reg.sp := rfl
          rw [hsp, stack_diff x (s0.reg Reg.sp) k (BitVec.ofNat 64 zone), BitVec.toNat_sub]
          have h1 := (x - (s0.reg Reg.sp - BitVec.ofNat 64 zone)).isLt
          have h2 := (k + BitVec.ofNat 64 zone).isLt
          omega
        · simp at hk

/-! ## The theorem -/

/-- The normalizing checker is sound: given that the certificate's rules are valid, an accepted
    pair is partially equivalent on entry states where the declared regions are disjoint and the
    declared input words are within their bounds. -/
theorem dagN_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {C : DagCertN}
    (hrules : ∀ r ∈ C.rules, r.Valid) (h : dagCheckN cL DL eL cR DR eR C = true) :
    PartialEquiv cL DL eL cR DR eR (PreN C) ⟨C.outs, C.zone⟩ := by
  intro s sL sR hpc hent hpre hrL hrR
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
      have hb := bounds_hold s hw hpre.2
      have hN := norm_ok s hw hb hrules C.depth
      have hent_rep : ∀ s' : State, s'.exit = none → s'.trace = s.trace → (∀ r, s'.reg r = s.reg r) →
          s'.mem = s.mem → DRep s (vals s ds.tab) { regs := entryDS.2 } s' := by
        intro s' hx ht hr hm
        refine ⟨hx, ht, fun r => ?_, by simp [hm, memOf]⟩
        rw [hr r]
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
              rw [vals_spec s hw he, hti]
              simp [Atom.eval, regN, r.isLt]
          · cases this
      have hal := hent.retAligned
      obtain ⟨hpL, hsL⟩ := dRun_spec s hw hpre.1 (C := C.ctx) rfl rfl hN cL DL _ C.fuel _ _ _ _ _ hL
      obtain ⟨hpR, hsR⟩ := dRun_spec s hw hpre.1 (C := C.ctx) rfl rfl hN cR DR _ C.fuel _ _ _ _ _ hRun
      have hraL : regN s 1 = s.reg Reg.ra := rfl
      have hal' : aligned (regN s 1) 4 := by rw [hraL]; exact hal
      have hoL : ¬ DL.mem (regN s 1) := by rw [hraL]; exact hent.retL
      have hoR : ¬ DR.mem (regN s 1) := by rw [hraL]; exact hent.retR
      obtain ⟨repL, pcL⟩ := hsL hpR hira hal' hoL nL s sL
        (hent_rep s hent.live rfl (fun _ => rfl) rfl) hpc hnL
      obtain ⟨repR, pcR⟩ := hsR (Prefix.refl _) hira hal'
        hoR nR (s.setPc eR) sR
        (hent_rep _ hent.live rfl (fun _ => rfl) rfl) rfl hnR
      refine ⟨by rw [pcL, pcR], by rw [repL.1, repR.1], by rw [repL.2.1, repR.2.1], ?_, ?_⟩
      · intro r hr
        rw [repL.2.2.1, repR.2.2.1, houts r hr]
      · intro x hx
        rw [repL.2.2.2, repR.2.2.2, memOf_outside s hw C.zone s.mem hx,
          memOf_outside s hw C.zone s.mem hx σR.stores, hmem]

end NoCompiler.Rel.DagN
