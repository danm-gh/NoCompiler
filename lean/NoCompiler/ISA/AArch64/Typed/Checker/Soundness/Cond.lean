import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Step

/-
Conditional branches after a subtraction (`subs`, `cmp`, at 64 or 32 bits): what each condition
code says about the operands, as unsigned or signed comparisons of their representatives
(`urepT`, `srepT`) at the flags' width. The width enters only through `flag_core`.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-- With `condInfo`'s facts true under a valuation that gives the fresh variables the operands'
    representatives, its fact holds exactly when the condition does. -/
theorem condInfo_sound {f : Fn} {E : Env} {S : Ty} {s : Arm64.State} {ι : Val}
    (hst : f.structOk = true) (h : Holds f E S s ι) {fl : Flags}
    (hfl : S.flags = some fl) {cond : CondCode} {ds : List Constr} {p : Constr}
    (hc : Fn.condInfo (f.freshAt S) fl cond = some (ds, p)) :
    ∃ ι', (∀ y < f.fresh, ι' y = ι y) ∧ (∀ z, f.freshAt S + 1 < z → ι' z = ι z) ∧
      Holds f E S s ι' ∧ (∀ d ∈ ds, d.holds ι') ∧
      (ConditionHolds cond s.pstate = true ↔ p.holds ι') := by
  obtain ⟨-, -, -, hpf, -⟩ := structOk_spec hst
  have hfo := h.flags; rw [hfl] at hfo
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
  have hhigh : ∀ va vb, ∀ z, x + 1 < z → val va vb z = ι z := fun va vb z hz => by
    have h1 : z ≠ x := fun e => by
      rw [e] at hz; exact Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_succ_self _) hz)
    have h2 : z ≠ x + 1 := fun e => by rw [e] at hz; exact Nat.lt_irrefl _ hz
    simp [val, setVal, h1, h2]
  have hvx : ∀ va vb, val va vb x = va := fun va vb => by simp [val, setVal]
  have hvx1 : ∀ va vb, val va vb (x + 1) = vb := fun va vb => by simp [val, setVal]
  have hmv : ∀ (va vb : Int) (e : IExpr), e.maxVar ≤ S.maxVar → e.eval (val va vb) = e.eval ι :=
    fun va vb e he => IExpr.eval_congr_max (fun y hy => by
      have h1 : y ≠ x := by omega
      have h2 : y ≠ x + 1 := by omega
      simp [val, setVal, h1, h2])
  have hfa := fun va vb => hmv va vb _ (Ty.le_maxVar_flags hfl).1
  have hfb := fun va vb => hmv va vb _ (Ty.le_maxVar_flags hfl).2
  have heq : (eqZ fl).holds ι ↔ s.pstate.z = true := (flagZ_iff hfo).symm
  cases cond <;> simp only [Fn.condInfo] at hc
  case EQ =>
    cases hc
    exact ⟨ι, fun _ _ => rfl, fun _ _ => rfl, h, by simp, by simp only [ConditionHolds]; exact heq.symm⟩
  case NE =>
    cases hc
    refine ⟨ι, fun _ _ => rfl, fun _ _ => rfl, h, by simp, ?_⟩
    have := heq; simp only [Constr.holds] at this
    simp only [ConditionHolds, Constr.holds, Constr.eval]
    cases hz : s.pstate.z <;> simp_all
  all_goals
    cases hsub : fl.sub <;> simp only [hsub, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hc
  -- after a subtraction
  all_goals try (
    obtain ⟨ua, ub, sa, sb, ua0, ua1, ua2, ub0, ub1, ub2, sa0, sa1, sa2, sb0, sb1, sb2,
      hcf, hzf, hnv, hus⟩ := flag_core hfo hsub
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    first
    | (refine ⟨val ua ub, hlow _ _, hhigh _ _, hval _ _, fun d hd => ?_, ?_⟩
       · simp only [urepT, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
           or_false] at hd
         rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_sub, IExpr.eval_add,
             IExpr.eval_lit, IExpr.eval_var, hvx, hvx1, hfa, hfb, decide_eq_true_eq] <;> omega
       all_goals try simp only [ConditionHolds, Constr.holds, Constr.eval, Constr.lt, urepT,
         IExpr.eval_var, IExpr.eval_add, IExpr.eval_lit, hvx, hvx1, Bool.and_eq_true,
         Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
       all_goals
         revert hcf hzf
         cases s.pstate.c <;> cases s.pstate.z <;> simp <;> omega)
    | (refine ⟨val sa sb, hlow _ _, hhigh _ _, hval _ _, fun d hd => ?_, ?_⟩
       · simp only [srepT, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
           or_false] at hd
         rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_sub, IExpr.eval_add,
             IExpr.eval_lit, IExpr.eval_var, hvx, hvx1, hfa, hfb, decide_eq_true_eq] <;> omega
       all_goals try simp only [ConditionHolds, Constr.holds, Constr.eval, Constr.lt, srepT,
         IExpr.eval_var, IExpr.eval_add, IExpr.eval_lit, hvx, hvx1, Bool.and_eq_true,
         Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
       all_goals
         revert hnv hzf
         cases s.pstate.n <;> cases s.pstate.v <;> cases s.pstate.z <;> simp <;> omega))
  -- after an addition
  all_goals (
    obtain ⟨ua, ub, sa, sb, ua0, ua1, ua2, ub0, ub1, ub2, sa0, sa1, sa2, sb0, sb1, sb2,
      hcf, hzf, hzs, hnv⟩ := flag_core_add hfo hsub
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    first
    | (refine ⟨val ua ub, hlow _ _, hhigh _ _, hval _ _, fun d hd => ?_, ?_⟩
       · simp only [urepT, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
           or_false] at hd
         rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_sub, IExpr.eval_add,
             IExpr.eval_lit, IExpr.eval_var, hvx, hvx1, hfa, hfb, decide_eq_true_eq] <;> omega
       all_goals try simp only [ConditionHolds, Constr.holds, Constr.eval, Constr.lt, urepT,
         IExpr.eval_var, IExpr.eval_add, IExpr.eval_lit, hvx, hvx1, Bool.and_eq_true,
         Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
       all_goals
         revert hcf hzf
         cases s.pstate.c <;> cases s.pstate.z <;> simp <;> omega)
    | (refine ⟨val sa sb, hlow _ _, hhigh _ _, hval _ _, fun d hd => ?_, ?_⟩
       · simp only [srepT, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
           or_false] at hd
         rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_sub, IExpr.eval_add,
             IExpr.eval_lit, IExpr.eval_var, hvx, hvx1, hfa, hfb, decide_eq_true_eq] <;> omega
       all_goals try simp only [ConditionHolds, Constr.holds, Constr.eval, Constr.lt, srepT,
         IExpr.eval_var, IExpr.eval_add, IExpr.eval_lit, hvx, hvx1, Bool.and_eq_true,
         Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
       all_goals
         revert hnv hzs
         cases s.pstate.n <;> cases s.pstate.v <;> cases s.pstate.z <;> simp <;> omega))

theorem bCond_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k j : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {cond : CondCode}
    {off : Word} {fl : Flags} {ds : List Constr} {p : Constr} (hfl : S.flags = some fl)
    (hj : f.target k off = some j) (hp : Fn.condInfo (f.freshAt S) fl cond = some (ds, p)) :
    InstrOk P (.bCond cond off) s ∧ (exec (.bCond cond off) s).status = .Running ∧
      Lands f E (exec (.bCond cond off) s) ι
        [(j, S.addFacts (ds ++ [p])), (k + 1, S.addFacts (ds ++ [.not p]))] := by
  obtain ⟨htj, -⟩ := target_sound hj
  obtain ⟨ι', hlow, -, h', hds, hcp⟩ := condInfo_sound C.struct h hfl hp
  obtain ⟨hok, hbranch⟩ := Lower.checked_bCond s h.run P cond off
  rw [hbranch]
  refine ⟨hok, by split <;> exact h.run, ?_⟩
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
