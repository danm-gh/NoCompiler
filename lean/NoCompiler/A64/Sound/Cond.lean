import NoCompiler.A64.Sound.Step

/-
Conditional branches after a subtraction (`subs`, `cmp`): what each condition code says about
the operands, as unsigned or signed comparisons of their representatives (`urepT`, `srepT`).
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-! ### The flags of a subtraction -/

theorem toInt_not64 (y : Word) : (~~~y).toInt = -y.toInt - 1 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond (x := y), BitVec.toNat_not]
  have := y.isLt
  split <;> split <;> omega

/-- C after `x − y`: no borrow, `y ≤ x` unsigned. -/
theorem sub_c (x y : Word) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, BitVec.msb_eq_decide]
  congr 1
  apply propext
  simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not]
  omega

/-- N ≠ V after `x − y`: `x < y` signed. -/
theorem sub_nv (x y : Word) :
    ((AddWithCarry64 x (~~~y) true).2.n != (AddWithCarry64 x (~~~y) true).2.v) =
      decide (x.toInt < y.toInt) := by
  simp only [AddWithCarry64]
  have hb : ∀ a b : Bool, (a != (b != a)) = b := by decide
  rw [hb, BitVec.msb_eq_toInt]
  congr 1
  apply propext
  have h1 : (1#65 : BitVec 65).toInt = 1 := by decide
  simp only [ite_true]
  rw [BitVec.toInt_add, BitVec.toInt_add, h1, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), toInt_not64]
  have := x.toInt_lt; have := x.le_toInt; have := y.toInt_lt; have := y.le_toInt
  simp only [Nat.reducePow] at *
  have e1 : (-y.toInt - 1 + x.toInt).bmod 36893488147419103232 = -y.toInt - 1 + x.toInt :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e1]
  have e2 : (1 + (-y.toInt - 1 + x.toInt)).bmod 36893488147419103232 = 1 + (-y.toInt - 1 + x.toInt) :=
    Int.bmod_eq_of_le (by omega) (by omega)
  rw [e2]
  omega

/-- Z after `x − y`: `x = y`. -/
theorem sub_z (x y : Word) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  rw [awc_z, awc_sub]
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ 0#64 := fun e => h (by bv_omega)
    simp [h, this]

theorem toInt_inj {x y : Word} : x.toInt = y.toInt ↔ x = y :=
  ⟨fun h => BitVec.eq_of_toInt_eq h, fun h => h ▸ rfl⟩

/-! ### Representatives -/

theorem urepT_sound {ι : Val} {x : Var} {w : Word} {e : IExpr} (hw : HasInt ι w e)
    (hx : ι x = w.toNat) :
    (∀ d ∈ (Fn.urepT x e).2, d.holds ι) ∧ (Fn.urepT x e).1.eval ι = w.toNat := by
  refine ⟨fun d hd => ?_, by simp [Fn.urepT, hx]⟩
  have := w.isLt
  unfold HasInt at hw
  simp only [Fn.urepT, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    simp [Constr.holds, Constr.eval, Constr.lt, Constr.eqMod, hx] <;> omega

theorem toInt_hasInt {ι : Val} {w : Word} {e : IExpr} (hw : HasInt ι w e) :
    (e.eval ι - w.toInt) % 2 ^ 64 = 0 := by
  unfold HasInt at hw
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem srepT_sound {ι : Val} {x : Var} {w : Word} {e : IExpr} (hw : HasInt ι w e)
    (hx : ι x = w.toInt) :
    (∀ d ∈ (Fn.srepT x e).2, d.holds ι) ∧ (Fn.srepT x e).1.eval ι = w.toInt := by
  have hc := toInt_hasInt hw
  have := w.toInt_lt; have := w.le_toInt
  try simp only [Nat.reducePow] at *
  refine ⟨fun d hd => ?_, by simp [Fn.srepT, hx]⟩
  simp only [Fn.srepT, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    simp [Constr.holds, Constr.eval, Constr.lt, Constr.eqMod, hx] <;> omega

/-! ### The condition codes -/

/-- With `condInfo`'s facts true under a valuation that gives the fresh variables the operands'
    representatives, its fact holds exactly when the condition does. -/
theorem condInfo_sound {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hst : f.structOk = true) (hE : E.CapsOk f) (h : Holds f E S s ι) {fl : Flags}
    (hfl : S.flags = some fl) {cond : CondCode} {ds : List Constr} {p : Constr}
    (hc : Fn.condInfo (f.freshAt S) fl cond = some (ds, p)) :
    ∃ ι', (∀ y < f.fresh, ι' y = ι y) ∧ Holds f E S s ι' ∧ (∀ d ∈ ds, d.holds ι') ∧
      (ConditionHolds cond s.pstate = true ↔ p.holds ι') := by
  obtain ⟨hs, -, -, hpf, -⟩ := structOk_spec hst
  have hfo := h.flags; rw [hfl] at hfo
  obtain ⟨wa, wb, ha, hb, hp⟩ := hfo
  generalize hxdef : f.freshAt S = x at hc
  have hxm : S.maxVar < x := by rw [← hxdef]; unfold Fn.freshAt; omega
  have hxf : f.fresh ≤ x := by rw [← hxdef]; unfold Fn.freshAt; omega
  -- the valuation with the two representatives
  let val (va vb : Int) : Val := setVal (setVal ι x va) (x + 1) vb
  have hval : ∀ va vb, Holds f E S s (val va vb) := fun va vb =>
    ((h.fresh hxm hxf hpf va).fresh (by omega) (by omega) hpf vb)
  have hlow : ∀ va vb, ∀ y < f.fresh, val va vb y = ι y := fun va vb y hy => by
    have h1 : y ≠ x := by omega
    have h2 : y ≠ x + 1 := by omega
    simp [val, setVal, h1, h2]
  have hvx : ∀ va vb, val va vb x = va := fun va vb => by simp [val, setVal]
  have hvx1 : ∀ va vb, val va vb (x + 1) = vb := fun va vb => by simp [val, setVal]
  have hmv : ∀ (va vb : Int) (e : IExpr), e.maxVar ≤ S.maxVar → e.eval (val va vb) = e.eval ι :=
    fun va vb e he => IExpr.eval_congr_max (fun y hy => by
      have h1 : y ≠ x := by omega
      have h2 : y ≠ x + 1 := by omega
      simp [val, setVal, h1, h2])
  have hfa := (Ty.le_maxVar_flags hfl).1
  have hfb := (Ty.le_maxVar_flags hfl).2
  have hav : ∀ va vb, HasInt (val va vb) wa fl.a := fun va vb => ha.of_eq (hmv va vb _ hfa).symm
  have hbv : ∀ va vb, HasInt (val va vb) wb fl.b := fun va vb => hb.of_eq (hmv va vb _ hfb).symm
  -- equality and its negation: no representatives needed
  have heq : (eqZ fl).holds ι ↔ s.pstate.z = true := by
    have := flagZ_iff (s := s) ⟨wa, wb, ha, hb, hp⟩; unfold eqZ; exact this.symm
  have hU0 := urepT_sound (x := x) (hav wa.toNat wb.toNat) (hvx _ _)
  have hU1 := urepT_sound (x := x + 1) (hbv wa.toNat wb.toNat) (hvx1 _ _)
  have hS0 := srepT_sound (x := x) (hav wa.toInt wb.toInt) (hvx _ _)
  have hS1 := srepT_sound (x := x + 1) (hbv wa.toInt wb.toInt) (hvx1 _ _)
  have hna := wa.isLt; have hnb := wb.isLt
  have htn : wa = wb ↔ wa.toNat = wb.toNat :=
    ⟨fun e => e ▸ rfl, fun e => BitVec.eq_of_toNat_eq e⟩
  have hti : wa = wb ↔ wa.toInt = wb.toInt := toInt_inj.symm
  -- the facts of an unsigned or a signed comparison, and what is left: the condition
  have uds : ∀ d ∈ (Fn.urepT x fl.a).2 ++ (Fn.urepT (x + 1) fl.b).2,
      d.holds (val wa.toNat wb.toNat) := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · exact hU0.1 d hd
    · exact hU1.1 d hd
  have sds : ∀ d ∈ (Fn.srepT x fl.a).2 ++ (Fn.srepT (x + 1) fl.b).2,
      d.holds (val wa.toInt wb.toInt) := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · exact hS0.1 d hd
    · exact hS1.1 d hd
  cases cond <;> simp only [Fn.condInfo] at hc
  case EQ =>
    cases hc
    exact ⟨ι, fun _ _ => rfl, h, by simp, by simp only [ConditionHolds]; exact heq.symm⟩
  case NE =>
    cases hc
    refine ⟨ι, fun _ _ => rfl, h, by simp, ?_⟩
    have := heq; simp only [Constr.holds] at this
    simp only [ConditionHolds, Constr.holds, Constr.eval]
    cases hz : s.pstate.z <;> simp_all
  all_goals
    cases hsub : fl.sub <;> simp only [hsub, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hc
    all_goals
      rw [hsub] at hp; simp only [ite_true] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
  case CS =>
    refine ⟨_, hlow _ _, hval _ _, uds, ?_⟩
    simp only [ConditionHolds, hp, sub_c, Constr.holds, Constr.eval, hU0.2, hU1.2, decide_eq_true_eq]
    omega
  case CC =>
    refine ⟨_, hlow _ _, hval _ _, uds, ?_⟩
    simp only [ConditionHolds, hp, sub_c, Constr.holds, Constr.eval, Constr.lt, hU0.2, hU1.2,
      decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  case HI =>
    refine ⟨_, hlow _ _, hval _ _, uds, ?_⟩
    simp only [ConditionHolds, hp, sub_c, sub_z, Constr.holds, Constr.eval, Constr.lt, hU0.2, hU1.2,
      decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, htn]
    omega
  case LS =>
    refine ⟨_, hlow _ _, hval _ _, uds, ?_⟩
    simp only [ConditionHolds, hp, sub_c, sub_z, Constr.holds, Constr.eval, hU0.2, hU1.2]
    by_cases h1 : wb.toNat ≤ wa.toNat <;> by_cases h2 : wa = wb <;>
      simp [h1, h2] <;> (try rw [htn] at h2) <;> omega
  case GE =>
    refine ⟨_, hlow _ _, hval _ _, sds, ?_⟩
    have hnv := sub_nv wa wb
    simp only [ConditionHolds, hp, Constr.holds, Constr.eval, hS0.2, hS1.2, decide_eq_true_eq]
    revert hnv
    cases (AddWithCarry64 wa (~~~wb) true).2.n <;> cases (AddWithCarry64 wa (~~~wb) true).2.v <;>
      simp <;> omega
  case LT =>
    refine ⟨_, hlow _ _, hval _ _, sds, ?_⟩
    have hnv := sub_nv wa wb
    simp only [ConditionHolds, hp, Constr.holds, Constr.eval, Constr.lt, hS0.2, hS1.2,
      decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit]
    revert hnv
    cases (AddWithCarry64 wa (~~~wb) true).2.n <;> cases (AddWithCarry64 wa (~~~wb) true).2.v <;>
      simp <;> omega
  case GT =>
    refine ⟨_, hlow _ _, hval _ _, sds, ?_⟩
    have hnv := sub_nv wa wb
    simp only [ConditionHolds, hp, sub_z, Constr.holds, Constr.eval, Constr.lt, hS0.2, hS1.2,
      decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit, hti]
    revert hnv
    cases (AddWithCarry64 wa (~~~wb) true).2.n <;> cases (AddWithCarry64 wa (~~~wb) true).2.v <;>
      simp <;> omega
  case LE =>
    refine ⟨_, hlow _ _, hval _ _, sds, ?_⟩
    have hnv := sub_nv wa wb
    simp only [ConditionHolds, hp, sub_z, Constr.holds, Constr.eval, hS0.2, hS1.2,
      decide_eq_true_eq, hti]
    revert hnv
    cases (AddWithCarry64 wa (~~~wb) true).2.n <;> cases (AddWithCarry64 wa (~~~wb) true).2.v <;>
      simp <;> omega

theorem bCond_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k j : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {cond : CondCode}
    {off : Word} {fl : Flags} {ds : List Constr} {p : Constr} (hfl : S.flags = some fl)
    (hj : f.target k off = some j) (hp : Fn.condInfo (f.freshAt S) fl cond = some (ds, p)) :
    InstrOk P (.bCond cond off) s ∧ (exec (.bCond cond off) s).status = .Running ∧
      Lands f E (exec (.bCond cond off) s) ι
        [(j, S.addFacts (ds ++ [p])), (k + 1, S.addFacts (ds ++ [.not p]))] := by
  obtain ⟨htj, -⟩ := target_sound hj
  obtain ⟨ι', hlow, h', hds, hcp⟩ := condInfo_sound C.struct C.caps h hfl hp
  rw [exec_bCond]
  refine ⟨trivial, by split <;> exact h.run, ?_⟩
  by_cases hc : ConditionHolds cond s.pstate = true
  · simp only [hc, ↓reduceIte]
    refine ⟨_, List.mem_cons_self .., by simp [State.setPC, hpc, htj], ι',
      (h'.addFacts fun d hd => ?_).setPC _, hlow⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact hds d hd
    · simp only [List.mem_singleton] at hd; subst hd; exact hcp.1 hc
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
      by simp [State.advancePC, hpc, pcOf_succ], ι', (h'.addFacts fun d hd => ?_).advancePC, hlow⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact hds d hd
    · simp only [List.mem_singleton] at hd; subst hd
      have := mt hcp.2 hc; simpa [Constr.holds, Constr.eval] using this

end NoCompiler.A64
