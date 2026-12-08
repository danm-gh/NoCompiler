import NoCompiler.Typed.Checker.Soundness.ArithFacts

/-
Soundness of `Fn.arith2Mul` (NoCompiler/Typed/ArithExt.lean): products of operands with
entailed ranges (between the corner products), and `or`/`ori` with a constant whose bits are
all set from some `k` up.
-/
namespace NoCompiler.Typed

variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val}

theorem mul_between {t l u c : Int} (h1 : l ≤ t) (h2 : t ≤ u) :
    min (l * c) (u * c) ≤ t * c ∧ t * c ≤ max (l * c) (u * c) := by
  rcases Int.le_total 0 c with hc | hc
  · have := Int.mul_le_mul_of_nonneg_right h1 hc
    have := Int.mul_le_mul_of_nonneg_right h2 hc
    omega
  · have := Int.mul_le_mul_of_nonpos_right h1 hc
    have := Int.mul_le_mul_of_nonpos_right h2 hc
    omega

/-- A product lies between the corner products of its factors' ranges. -/
theorem corners {a b l1 u1 l2 u2 : Int} (ha : l1 ≤ a ∧ a ≤ u1) (hb : l2 ≤ b ∧ b ≤ u2) :
    min (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2)) ≤ a * b ∧
    a * b ≤ max (max (l1 * l2) (l1 * u2)) (max (u1 * l2) (u1 * u2)) := by
  have h1 := mul_between (c := b) ha.1 ha.2
  have h2 := mul_between (c := l1) hb.1 hb.2
  have h3 := mul_between (c := u1) hb.1 hb.2
  rw [Int.mul_comm l2 l1, Int.mul_comm u2 l1, Int.mul_comm b l1] at h2
  rw [Int.mul_comm l2 u1, Int.mul_comm u2 u1, Int.mul_comm b u1] at h3
  omega

theorem mul_self_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem hasInt_mulVal {ι ι' : Val} {a b : Word} {e1 e2 : IExpr} {x : Var} (h1 : HasInt ι a e1)
    (h2 : HasInt ι b e2) (hx : ι' x = e1.eval ι * e2.eval ι) : HasInt ι' (a * b) (.var x) := by
  unfold HasInt at *
  rw [BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul, c64,
    Int.emod_emod_of_dvd _ (Int.dvd_refl _), IExpr.eval_var, hx, Int.mul_emod, h1, h2,
    ← Int.mul_emod]

/-- `w ||| c` with `c = 2^64 − 2^k`: the low `k` bits of `w`, plus `c`. -/
theorem or_high (w c : Word) (k : Nat) (hc : c.toNat + 2 ^ k = 2 ^ 64) :
    (w ||| c).toNat = w.toNat % 2 ^ k + c.toNat := by
  have h1 : w ||| c = (w &&& ~~~c) ||| c := by
    ext i; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
    cases w[i] <;> cases c[i] <;> rfl
  have h2 : (w &&& ~~~c) &&& c = 0#64 := by
    ext i; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases w[i] <;> cases c[i] <;> rfl
  rw [h1, ← BitVec.add_eq_or_of_and_eq_zero _ _ h2, BitVec.toNat_add, BitVec.toNat_and,
    BitVec.toNat_not]
  have hk : 2 ^ 64 - 1 - c.toNat = 2 ^ k - 1 := by omega
  rw [hk, Nat.and_two_pow_sub_one_eq_mod]
  have := Nat.mod_lt w.toNat (Nat.two_pow_pos k)
  rw [Nat.mod_eq_of_lt (by omega)]

theorem Fn.orHigh_sound (hprot : ∀ x ∈ f.protectedVars, x < f.fresh) {S S' : STy} {s : State}
    {ι : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F) {rd : Reg} (hrd : rd ≠ 2) {e : IExpr}
    {w wc : Word} (hre : HasInt ι w e) (hem : e.maxVar ≤ S.maxVar) {cu : Nat}
    (hc : wc.toNat = cu) (ha : Fn.orHigh S rd (f.freshAt S) e cu = some S') :
    ∃ ι', (∀ y : Nat, y < f.fresh → ι' y = ι y) ∧
      Inv f T P s0 ι0 S' ((s.setReg rd (w ||| wc)).setPc (s.pc + 4)) ι' F ∧
      ((s.setReg rd (w ||| wc)).setPc (s.pc + 4)).pc = s.pc + 4 := by
  unfold Fn.orHigh at ha
  split at ha
  · rename_i k hk
    simp only [Option.some.injEq] at ha; subst ha
    have hk' := List.find?_some hk
    have hmem := List.mem_of_find?_eq_some hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk'
    simp only [List.mem_range] at hmem
    obtain ⟨-, hk2⟩ := hk'
    let vs : List Int := [((w.toNat % 2 ^ k : Nat) : Int)]
    refine hI.fresh4 hprot hrd vs _ _ _ ?_
      (lowFacts_holds (by omega) (hre.of_eq (Fn.eval_setFrom_old hem ι vs).symm)
        (by simp [vs, setFrom_x]))
    unfold HasInt
    have ho := or_high w wc k (by omega)
    have hwl := Nat.mod_lt w.toNat (Nat.two_pow_pos k)
    have hp : ((2 ^ k : Nat) : Int) = 2 ^ k := by norm_cast
    simp only [IExpr.eval_add, IExpr.eval_var, IExpr.eval_lit, vs, setFrom_x, ho]
    push_cast
    omega
  · cases ha

theorem Fn.arith2Mul_sound (hprot : ∀ x ∈ f.protectedVars, x < f.fresh) {S S' : STy} {s s' : State}
    {ι : Val} {F : TokFp} (hI : Inv f T P s0 ι0 S s ι F) {i : Instr} {rd : Reg}
    (hw : writesReg i = some rd) (hrd : rd ≠ 2) (ha : f.arith2Mul S i = some S')
    (hx : exec i s = some s') :
    ∃ ι', (∀ y : Nat, y < f.fresh → ι' y = ι y) ∧ Inv f T P s0 ι0 S' s' ι' F ∧ s'.pc = s.pc + 4 := by
  cases i with
  | rop op rd' a b =>
    simp only [writesReg, Option.some.injEq] at hw; subst hw
    simp only [exec, Option.some.injEq] at hx; subst hx
    cases op
    case mul =>
      simp only [Fn.arith2Mul] at ha
      cases h1 : S.reg a with
      | none => simp [h1] at ha
      | some e1 =>
      cases h2 : S.reg b with
      | none => simp [h1, h2] at ha
      | some e2 =>
        simp only [h1, h2] at ha
        unfold Fn.mulBound at ha
        split at ha
        · rename_i l1 u1 l2 u2 _ _ _ _
          split at ha
          · rename_i hent
            simp only [Option.some.injEq] at ha; subst ha
            simp only [Bool.and_eq_true] at hent
            obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hent
            have c1 := hI.ent g1
            have c2 := hI.ent g2
            have c3 := hI.ent g3
            have c4 := hI.ent g4
            simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit] at c1 c2 c3 c4
            have hb := corners ⟨c1, c2⟩ ⟨c3, c4⟩
            have k1 := STy.reg_hasInt hI.regs h1
            have k2 := STy.reg_hasInt hI.regs h2
            let vs : List Int := [e1.eval ι * e2.eval ι]
            have hv : setFrom ι (f.freshAt S) vs (f.freshAt S) = e1.eval ι * e2.eval ι := by
              simp [vs, setFrom_x]
            refine hI.fresh4 hprot hrd vs (.var (f.freshAt S)) _ (evalR .mul (s.reg a) (s.reg b))
              (hasInt_mulVal k1 k2 hv) (fun p hp => ?_)
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with (rfl | rfl) | hp
            · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                IExpr.eval_lit, hv]; omega
            · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                IExpr.eval_lit, hv]; omega
            · split at hp
              · rename_i heq; subst heq
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
                simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                  IExpr.eval_lit, hv]
                exact mul_self_nonneg' _
              · simp at hp
          · cases ha
        · cases ha
    case or =>
      simp only [Fn.arith2Mul] at ha
      cases h1 : S.reg a with
      | none => simp [h1] at ha
      | some e1 =>
      cases h2 : S.reg b with
      | none => simp [h1, h2] at ha
      | some e2 =>
        obtain ⟨c2, ts2⟩ := e2
        cases ts2 with
        | nil =>
          simp only [h1, h2] at ha
          have hcI := toNat_of_lit (STy.reg_hasInt hI.regs h2)
          exact Fn.orHigh_sound hprot hI hrd (STy.reg_hasInt hI.regs h1) (STy.reg_maxVar' h1)
            (by omega) ha
        | cons t ts =>
          obtain ⟨c1, ts1⟩ := e1
          cases ts1 with
          | cons t' ts' => simp [h1, h2] at ha
          | nil =>
            simp only [h1, h2] at ha
            have hcI := toNat_of_lit (STy.reg_hasInt hI.regs h1)
            have := Fn.orHigh_sound hprot hI hrd (STy.reg_hasInt hI.regs h2) (STy.reg_maxVar' h2)
              (wc := s.reg a) (by omega) ha
            simp only [evalR]
            rw [BitVec.or_comm]
            exact this
    all_goals simp [Fn.arith2Mul] at ha
  | iop op rd' rs imm =>
    simp only [writesReg, Option.some.injEq] at hw; subst hw
    simp only [exec, Option.some.injEq] at hx; subst hx
    cases op
    case ori =>
      simp only [Fn.arith2Mul] at ha
      cases hr : S.reg rs with
      | none => simp [hr] at ha
      | some e =>
        simp only [hr, Option.bind_some] at ha
        exact Fn.orHigh_sound hprot hI hrd (STy.reg_hasInt hI.regs hr) (STy.reg_maxVar' hr) rfl ha
    all_goals simp [Fn.arith2Mul] at ha
  | rwop op rd' a b =>
    simp only [writesReg, Option.some.injEq] at hw; subst hw
    simp only [exec, Option.some.injEq] at hx; subst hx
    cases op
    case mulw =>
      simp only [Fn.arith2Mul] at ha
      cases h1 : S.reg a with
      | none => rcases h2 : S.reg b with _ | ⟨c, _ | _⟩ <;> simp [h1, h2] at ha
      | some e1 =>
      cases h2 : S.reg b with
      | none => obtain ⟨c, _ | _⟩ := e1 <;> simp [h1, h2] at ha
      | some e2 =>
        have hmb : Fn.mulwBound S rd' (f.freshAt S) e1 e2 = some S' := by
          obtain ⟨c1, ts1⟩ := e1
          obtain ⟨c2, ts2⟩ := e2
          cases ts1 <;> cases ts2 <;> simp only [h1, h2] at ha <;> first | cases ha | exact ha
        unfold Fn.mulwBound at hmb
        split at hmb
        · rename_i l1 u1 l2 u2 _ _ _ _
          split at hmb
          · rename_i hent
            simp only [Option.some.injEq] at hmb; subst hmb
            simp only [Bool.and_eq_true] at hent
            obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hent
            have c1 := hI.ent g1
            have c2 := hI.ent g2
            have c3 := hI.ent g3
            have c4 := hI.ent g4
            simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_lit] at c1 c2 c3 c4
            have hb := corners ⟨c1, c2⟩ ⟨c3, c4⟩
            have k1 := STy.reg_hasInt hI.regs h1
            have k2 := STy.reg_hasInt hI.regs h2
            unfold HasInt at k1 k2
            have hm := w32_mul_mod k1 k2
            generalize hz : (s.reg a).setWidth 32 * (s.reg b).setWidth 32 = z at hm
            have hc := BitVec.toInt_eq_toNat_cond z
            have hl := z.isLt
            have hse : (z.signExtend 64).toInt = z.toInt := BitVec.toInt_signExtend_of_le (by omega)
            let vs : List Int := [e1.eval ι * e2.eval ι, z.toInt]
            have hv0 : setFrom ι (f.freshAt S) vs (f.freshAt S) = e1.eval ι * e2.eval ι := by
              simp [vs, setFrom_x]
            have hv1 : setFrom ι (f.freshAt S) vs (f.freshAt S + 1) = z.toInt := by
              simp [vs, setFrom_x1]
            have hval : evalRW .mulw (s.reg a) (s.reg b) = z.signExtend 64 := by
              simp only [evalRW, w32, hz]
            rw [hval]
            refine hI.fresh4 hprot hrd vs (.var (f.freshAt S + 1)) _ (z.signExtend 64) ?_
              (fun p hp => ?_)
            · unfold HasInt
              simp only [IExpr.eval_var, hv1]
              have hc' := BitVec.toInt_eq_toNat_cond (z.signExtend 64)
              have hl' := (z.signExtend 64).isLt
              rw [hse] at hc'
              split at hc <;> split at hc' <;> omega
            · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with ((rfl | rfl) | hp) | (rfl | rfl | rfl)
              · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                  IExpr.eval_lit, hv0]; omega
              · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                  IExpr.eval_lit, hv0]; omega
              · split at hp
                · rename_i heq; subst heq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
                  simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                    IExpr.eval_lit, hv0]
                  exact mul_self_nonneg' _
                · simp at hp
              · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                  IExpr.eval_lit, IExpr.eval_sub, hv0, hv1]
                split at hc <;> omega
              · simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_var,
                  IExpr.eval_lit, hv1]
                split at hc <;> omega
              · simp only [Constr.holds, Constr.eval, Constr.lt, decide_eq_true_eq,
                  IExpr.eval_var, IExpr.eval_lit, IExpr.eval_add, hv1]
                split at hc <;> omega
          · cases hmb
        · cases hmb
    all_goals simp [Fn.arith2Mul] at ha
  | _ => simp [Fn.arith2Mul] at ha

end NoCompiler.Typed
