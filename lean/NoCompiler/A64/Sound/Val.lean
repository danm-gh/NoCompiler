import NoCompiler.A64.Sound.Load

/-!
Lemma 2 for the instructions `valInfo` follows: constants, bitfield moves, `and` with a low
mask, multiply-add by a constant. Each writes one register and goes on; the written word has
the expression and facts `valInfo` gives, with the fresh `x`, `x + 1` set to suitable values.
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-! ### The steps -/

theorem readReg_eq (s : Arm64.State) (w : RegWidth) (r : Arm64.Reg) :
    s.readReg w r = atWidth w (s.readReg64 r) := by
  cases w <;> rfl

theorem atWidth_toNat (w : RegWidth) (v : Word) : (atWidth w v).toNat = v.toNat % 2 ^ wBits w := by
  cases w
  · simp only [atWidth, wBits, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  · simp [atWidth, wBits, Nat.mod_eq_of_lt v.isLt]

theorem exec_moveWide (w : RegWidth) (op : MoveWideOp) (rd : Arm64.Reg) (imm : BitVec 16)
    (hw : Nat) (s : Arm64.State) :
    exec (.moveWide w op rd imm hw) s = (s.writeReg64 rd (mwWord w op (s.readReg64 rd) imm hw)).advancePC := by
  cases w <;> cases op <;> rfl

theorem exec_bitfield (w : RegWidth) (op : BitfieldOp) (rd rn : Arm64.Reg) (immr imms : Nat)
    (s : Arm64.State) :
    exec (.bitfield w op rd rn immr imms) s = (s.writeReg64 rd (atWidth w
      (evalBitfield w op (s.readReg w rd) (s.readReg w rn) immr imms))).advancePC := by
  cases w <;> rfl

theorem exec_logicalImm_and (w : RegWidth) (rd rn : Arm64.Reg) (m : Word) (s : Arm64.State) :
    exec (.logicalImm w .AND rd rn m) s =
      (s.writeReg64 rd (atWidth w (atWidth w (s.readReg64 rn) &&& m))).advancePC := by
  cases w <;> simp [A64.exec, execInstWithSvc, evalLogical, State.writeReg, State.readReg, atWidth,
    State.readReg32]

theorem exec_logicalImm_orr (w : RegWidth) (rd : Arm64.Reg) (m : Word) (s : Arm64.State) :
    exec (.logicalImm w .ORR rd .xzr m) s = (s.writeReg64 rd (atWidth w m)).advancePC := by
  cases w <;> simp [A64.exec, execInstWithSvc, evalLogical, State.writeReg, State.readReg, atWidth,
    State.readReg32, readReg64_xzr]

theorem exec_mvn (rd rm : Arm64.Reg) (s : Arm64.State) :
    exec (.logicalShift .W64 .ORN rd .xzr rm .LSL 0) s =
      (s.writeReg64 rd (~~~ s.readReg64 rm)).advancePC := by
  simp [A64.exec, execInstWithSvc, State.writeReg, State.readReg, evalLogical, shiftVal, shift64,
    readReg64_xzr]

theorem hasInt_not {ι : Val} {v : Word} {e : IExpr} (h : HasInt ι v e) :
    HasInt ι (~~~v) ((IExpr.lit (-1)).sub e) := by
  unfold HasInt at h ⊢
  rw [BitVec.toNat_not, IExpr.eval_sub, IExpr.eval_lit]
  have := v.isLt
  have e1 : ((2 ^ 64 - 1 - v.toNat : Nat) : Int) = 2 ^ 64 - 1 - (v.toNat : Int) := by omega
  rw [e1]
  omega

theorem exec_madd (w : RegWidth) (sub : Bool) (rd rn rm ra : Arm64.Reg) (s : Arm64.State) :
    exec (.dataProc3 w (if sub then .MSUB else .MADD) rd rn rm ra) s =
      (s.writeReg64 rd (atWidth w (if sub then s.readReg64 ra - s.readReg64 rn * s.readReg64 rm
        else s.readReg64 ra + s.readReg64 rn * s.readReg64 rm))).advancePC := by
  cases w <;> cases sub
  all_goals simp [A64.exec, execInstWithSvc, atWidth, State.readReg32, State.writeReg]
  · rw [BitVec.setWidth_add (i := 32) _ _ (by decide), BitVec.setWidth_mul (i := 32) _ _ (by decide)]
  · rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.setWidth_add (i := 32) _ _ (by decide),
      BitVec.setWidth_neg_of_le (w := 32) (by decide), BitVec.setWidth_mul (i := 32) _ _ (by decide)]

end NoCompiler.A64

namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-! ### Facts -/

theorem cong_low {ι : Val} {X : Word} {e : IExpr} {len : Nat} (hlen : len ≤ 64) (hX : HasInt ι X e) :
    (e.eval ι - ((X.toNat % 2 ^ len : Nat) : Int)) % 2 ^ len = 0 := by
  unfold HasInt at hX
  have hd : (2 : Int) ^ len ∣ 2 ^ 64 := ⟨2 ^ (64 - len), by rw [← Int.pow_add]; congr 1; omega⟩
  have h1 : e.eval ι % 2 ^ len = (X.toNat : Int) % 2 ^ len := by
    rw [← Int.emod_emod_of_dvd (e.eval ι) hd, ← hX, Int.emod_emod_of_dvd _ hd]
  push_cast
  rw [Int.sub_emod, h1, Int.emod_emod, Int.sub_self, Int.zero_emod]

theorem lowFacts_holds {ι : Val} {y : Var} {len : Nat} {e : IExpr} {r : Int} (hy : ι y = r)
    (h0 : 0 ≤ r) (h1 : r < 2 ^ len) (h2 : (e.eval ι - r) % 2 ^ len = 0) :
    ∀ d ∈ lowFacts y len e, d.holds ι := by
  intro d hd
  simp only [lowFacts, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_sub, IExpr.eval_lit,
      IExpr.eval_var, hy, decide_eq_true_eq] <;> first | omega | (push_cast; omega) | exact h2 | (push_cast; exact h2)

theorem shrFacts_holds {ι : Val} {u y : Var} {r : Nat} {U Y : Int} (hu : ι u = U) (hy : ι y = Y)
    (h1 : 2 ^ r * Y ≤ U) (h2 : U < 2 ^ r * Y + 2 ^ r) : ∀ d ∈ shrFacts u y r, d.holds ι := by
  intro d hd
  simp only [shrFacts, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;>
    simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_smul, IExpr.eval_lit,
      IExpr.eval_var, hu, hy, decide_eq_true_eq] <;> omega

theorem urepFacts_holds {ι : Val} {x : Var} {M : Nat} {e : IExpr} {U : Int} (hx : ι x = U)
    (h0 : 0 ≤ U) (h1 : U < M) (h2 : (e.eval ι - U) % M = 0) : ∀ d ∈ (urepT M x e).2, d.holds ι := by
  intro d hd
  simp only [urepT, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_sub, IExpr.eval_lit,
      IExpr.eval_var, hx, decide_eq_true_eq] <;> first | omega | (push_cast; omega) | exact h2 | (push_cast; exact h2)

theorem srepFacts_holds {ι : Val} {x : Var} {M : Nat} {e : IExpr} {U : Int} (hx : ι x = U)
    (h0 : -((M / 2 : Nat) : Int) ≤ U) (h1 : U < ((M / 2 : Nat) : Int)) (h2 : (e.eval ι - U) % M = 0) :
    ∀ d ∈ (srepT M x e).2, d.holds ι := by
  intro d hd
  simp only [srepT, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_sub, IExpr.eval_lit,
      IExpr.eval_var, hx, decide_eq_true_eq] <;> first | omega | (push_cast; omega) | exact h2 | (push_cast; exact h2)

/-! ### Landing -/

/-- A valuation with the fresh `x`, `x + 1` set. -/
def val2 (ι : Val) (x : Var) (a b : Int) : Val := setVal (setVal ι x a) (x + 1) b

theorem val2_x (ι : Val) (x : Var) (a b : Int) : val2 ι x a b x = a := by
  simp [val2, setVal]

theorem val2_x1 (ι : Val) (x : Var) (a b : Int) : val2 ι x a b (x + 1) = b := by
  simp [val2, setVal]

theorem val_lands {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {rd : Arm64.Reg}
    {ds : List Constr} {e : IExpr} {v : Word} {outs : List (Nat × Ty)} (a b : Int)
    (hv : Holds f E S s (val2 ι (f.freshAt S) a b) →
      (∀ d ∈ ds, d.holds (val2 ι (f.freshAt S) a b)) ∧ HasInt (val2 ι (f.freshAt S) a b) v e)
    (hs : (write S rd e).map (fun S' => [(k + 1, S'.addFacts ds)]) = some outs) :
    ((s.writeReg64 rd v).advancePC).status = .Running ∧
      Lands f E (s.writeReg64 rd v).advancePC ι outs := by
  have h1 := C.fresh h a
  have h2 : Holds f E S s (val2 ι (f.freshAt S) a b) :=
    h1.fresh (by unfold Fn.freshAt; omega) (by unfold Fn.freshAt; omega) C.protLt b
  obtain ⟨hds, he⟩ := hv h2
  obtain ⟨S', hw, rfl⟩ := Option.map_eq_some_iff.1 hs
  refine ⟨by simp [State.advancePC, writeReg64_status, h.run], ?_⟩
  refine lands_next hpc rfl ((h2.write hw he).addFacts hds).advancePC ?_
  intro y hy
  have h1 : y ≠ f.freshAt S := by unfold Fn.freshAt; omega
  have h2 : y ≠ f.freshAt S + 1 := by unfold Fn.freshAt; omega
  simp [val2, setVal, h1, h2]

/-! ### Bitfield values -/

theorem mod32_64 (n : Nat) : n % 4294967296 % 18446744073709551616 = n % 4294967296 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem mask_toNat (n len : Nat) (h : len ≤ n) : (BitVec.ofNat n (1 <<< len - 1)).toNat = 2 ^ len - 1 := by
  rw [BitVec.toNat_ofNat, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; have := Nat.one_le_two_pow (n := len); omega)

theorem mul_pow_lt {a l k N : Nat} (h : a < 2 ^ l) (hN : l + k ≤ N) : a * 2 ^ k < 2 ^ N :=
  Nat.lt_of_lt_of_le (by rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos k))
    (Nat.pow_le_pow_right (by decide) hN)

theorem mod_mod_pow (a l N : Nat) (h : l ≤ N) : a % 2 ^ N % 2 ^ l = a % 2 ^ l :=
  Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 h)

theorem bf_lsr (w : RegWidth) (d X : BitVec 64) (immr imms : Nat) (h1 : immr < wBits w)
    (h2 : imms + 1 = wBits w) :
    (atWidth w (evalBitfield w .UBFM d (atWidth w X) immr imms)).toNat =
      X.toNat % 2 ^ wBits w / 2 ^ immr := by
  cases w <;> simp only [wBits] at h1 h2 <;> obtain rfl : imms = _ := Nat.eq_sub_of_add_eq h2 <;>
    simp (config := {decide := true}) [evalBitfield, Nat.mod_eq_of_lt h1, atWidth, wBits,
      Nat.shiftRight_eq_div_pow, mod32_64]
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  · rw [Nat.mod_eq_of_lt X.isLt]

theorem bf_lsl (w : RegWidth) (d X : BitVec 64) (immr imms : Nat) (h1 : immr < wBits w)
    (h2 : imms + 1 = immr) :
    atWidth w (evalBitfield w .UBFM d (atWidth w X) immr imms) =
      atWidth w (atWidth w X <<< (wBits w - immr)) := by
  subst h2
  cases w <;> simp only [wBits] at h1
  · have : imms ≠ 31 := by omega
    simp (config := {decide := true}) [evalBitfield, Nat.mod_eq_of_lt h1, this,
      Nat.mod_eq_of_lt (show imms < 32 by omega), wBits]
    apply BitVec.eq_of_toNat_eq
    simp only [atWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, mod32_64]
    have hY : X.toNat % 2 ^ 32 % 2 ^ 64 < 2 ^ 32 := by omega
    simp only [Nat.mod_eq_of_lt hY]
    generalize X.toNat % 2 ^ 32 % 2 ^ 64 * 2 ^ (31 - imms) = A
    omega
  · have : imms ≠ 63 := by omega
    simp (config := {decide := true}) [evalBitfield, Nat.mod_eq_of_lt h1, this,
      Nat.mod_eq_of_lt (show imms < 64 by omega), wBits]

theorem bf_ubfx (w : RegWidth) (d X : BitVec 64) (immr imms : Nat) (h1 : imms < wBits w)
    (h2 : imms + 1 ≠ wBits w) (h3 : immr ≤ imms) :
    (atWidth w (evalBitfield w .UBFM d (atWidth w X) immr imms)).toNat =
      X.toNat % 2 ^ wBits w / 2 ^ immr % 2 ^ (imms + 1 - immr) := by
  cases w <;> simp only [wBits] at h1 h2
  · have : imms ≠ 31 := by omega
    simp (config := {decide := true}) [evalBitfield, Nat.mod_eq_of_lt h1, this,
      Nat.mod_eq_of_lt (show immr < 32 by omega), wBits, atWidth, h3, Nat.not_lt.2 h3, mask_toNat 32 _ (show imms - immr + 1 ≤ 32 by omega)]
    have hl : (X.toNat % 4294967296) >>> immr < 4294967296 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
    have hm : 2 ^ (imms - immr + 1) - 1 < 18446744073709551616 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show imms - immr + 1 ≤ 64 by omega); omega
    simp only [mod32_64]
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hm,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, show imms - immr + 1 = imms + 1 - immr by omega]
  · have : imms ≠ 63 := by omega
    simp (config := {decide := true}) [evalBitfield, Nat.mod_eq_of_lt h1, this,
      Nat.mod_eq_of_lt (show immr < 64 by omega), wBits, atWidth, h3, Nat.not_lt.2 h3, mask_toNat 64 _ (show imms - immr + 1 ≤ 64 by omega)]
    rw [Nat.mod_eq_of_lt X.isLt, Nat.shiftRight_eq_div_pow, show imms - immr + 1 = imms + 1 - immr by omega]

theorem bf_ubfiz (w : RegWidth) (d X : BitVec 64) (immr imms : Nat) (h1 : immr < wBits w)
    (h2 : imms + 1 ≠ immr) (h3 : imms < immr) :
    (atWidth w (evalBitfield w .UBFM d (atWidth w X) immr imms)).toNat =
      X.toNat % 2 ^ (imms + 1) * 2 ^ (wBits w - immr) := by
  cases w <;> simp only [wBits] at h1 h2
  · have : imms ≠ 31 := by omega
    simp (config := {decide := true}) [evalBitfield, Nat.mod_eq_of_lt h1, this, h2,
      Nat.mod_eq_of_lt (show imms < 32 by omega), wBits, atWidth, h3, Nat.not_le.2 h3, mask_toNat 32 _ (show imms + 1 ≤ 32 by omega)]
    have hl := mul_pow_lt (k := 32 - immr) (N := 32) (Nat.mod_lt X.toNat (Nat.two_pow_pos (imms + 1))) (by omega)
    rw [show (4294967296 : Nat) = 2 ^ 32 from rfl, mod_mod_pow _ _ _ (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (Nat.lt_trans hl (by decide))]
  · have : imms ≠ 63 := by omega
    simp (config := {decide := true}) [evalBitfield, Nat.mod_eq_of_lt h1, this, h2,
      Nat.mod_eq_of_lt (show imms < 64 by omega), wBits, atWidth, h3, Nat.not_le.2 h3, mask_toNat 64 _ (show imms + 1 ≤ 64 by omega)]
    have hl := mul_pow_lt (k := 64 - immr) (N := 64) (Nat.mod_lt X.toNat (Nat.two_pow_pos (imms + 1))) (by omega)
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hl]

theorem bf_asr (d X : BitVec 64) (immr : Nat) (h1 : immr < 64) :
    atWidth .W64 (evalBitfield .W64 .SBFM d X immr 63) = X.sshiftRight immr := by
  simp (config := {decide := true}) [evalBitfield, Nat.mod_eq_of_lt h1, atWidth]

theorem hasInt_of_toInt {ι : Val} {v : Word} {e : IExpr} (h : e.eval ι = v.toInt) : HasInt ι v e :=
  (hasInt_toInt ι v).of_eq (by rw [IExpr.eval_lit, h])

theorem toInt_cong {ι : Val} {X : Word} {e : IExpr} (hX : HasInt ι X e) :
    (e.eval ι - X.toInt) % 2 ^ 64 = 0 := by
  have h2 := hasInt_toInt ι X
  unfold HasInt at hX h2
  rw [IExpr.eval_lit] at h2
  rw [Int.sub_emod, ← hX, h2, Int.sub_self, Int.zero_emod]

theorem div_facts (a : Int) (m : Nat) :
    (2 : Int) ^ m * (a / 2 ^ m) ≤ a ∧ a < 2 ^ m * (a / 2 ^ m) + 2 ^ m := by
  have hp : (0 : Int) < 2 ^ m := Int.pow_pos (by decide)
  have h1 := Int.emod_add_mul_ediv a (2 ^ m)
  have h2 := Int.emod_nonneg a (Int.ne_of_gt hp)
  have h3 := Int.emod_lt_of_pos a hp
  constructor <;> omega

theorem natDiv_facts (a : Nat) (m : Nat) :
    (2 : Int) ^ m * ((a / 2 ^ m : Nat) : Int) ≤ a ∧ (a : Int) < 2 ^ m * ((a / 2 ^ m : Nat) : Int) + 2 ^ m := by
  have := div_facts (a : Int) m
  have hc : ((a / 2 ^ m : Nat) : Int) = (a : Int) / 2 ^ m := by push_cast; rfl
  rw [hc]; exact this

/-! ### The rule -/

theorem lit_hasInt (ι : Val) (v : Word) : HasInt ι v (.lit (v.toNat : Int)) := by
  simp [HasInt, IExpr.eval_lit]

theorem terms_nil_eval {e : IExpr} (h : e.terms.isEmpty = true) (ι : Val) : e.eval ι = e.const := by
  have : e.terms = [] := List.isEmpty_iff.1 h
  simp [IExpr.eval, this]

theorem ofInt_of_hasInt {ι : Val} {X : Word} {e : IExpr} (hX : HasInt ι X e)
    (h : e.terms.isEmpty = true) : X = BitVec.ofInt 64 e.const := by
  apply BitVec.eq_of_toNat_eq
  unfold HasInt at hX
  rw [terms_nil_eval h] at hX
  rw [BitVec.toNat_ofInt]
  have := X.isLt
  omega

theorem mulConst_hasInt {ι : Val} {X Y : Word} {a b p : IExpr} (ha : HasInt ι X a) (hb : HasInt ι Y b)
    (hp : mulConst a b = some p) : HasInt ι (X * Y) p := by
  unfold mulConst at hp
  split at hp
  · rename_i h; cases hp
    exact hasInt_mul' (ha.of_eq (by rw [terms_nil_eval h, IExpr.eval_lit])) hb
  · split at hp
    · rename_i _ h; cases hp
      exact hasInt_mul ha (hb.of_eq (by rw [terms_nil_eval h, IExpr.eval_lit]))
    · cases hp

theorem val_lands' {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {i : Arm64.Instr}
    (hok : InstrOk P i s) {rd : Arm64.Reg} {ds : List Constr} {e : IExpr} {v : Word}
    {outs : List (Nat × Ty)} (hex : exec i s = (s.writeReg64 rd v).advancePC) (a b : Int)
    (hv : Holds f E S s (val2 ι (f.freshAt S) a b) →
      (∀ d ∈ ds, d.holds (val2 ι (f.freshAt S) a b)) ∧ HasInt (val2 ι (f.freshAt S) a b) v e)
    (hs : (write S rd e).map (fun S' => [(k + 1, S'.addFacts ds)]) = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  rw [hex]; exact ⟨hok, val_lands C h hpc a b hv hs⟩

theorem bfVal_sound {ι : Val} {x : Var} {w : RegWidth} {op : BitfieldOp} {e : IExpr} {immr imms : Nat}
    {ds : List Constr} {e' : IExpr} (hb : bfVal x w op e immr imms = some (ds, e')) (d X : Word) :
    ∃ a b : Int, ∀ ι', ι' = val2 ι x a b → HasInt ι' X e →
      (∀ c ∈ ds, c.holds ι') ∧
        HasInt ι' (atWidth w (evalBitfield w op (atWidth w d) (atWidth w X) immr imms)) e' := by
  unfold bfVal at hb
  split at hb
  · rename_i hr
    obtain ⟨h1, h2⟩ := hr
    cases op with
    | BFM => cases hb
    | UBFM =>
      simp only at hb
      split at hb
      · rename_i hlsr
        have hv := bf_lsr w (atWidth w d) X immr imms h1 hlsr
        split at hb
        · rename_i h0
          subst h0
          split at hb
          · rename_i hw; subst hw; cases hb
            refine ⟨0, 0, fun ι' _ hX => ⟨by simp, ?_⟩⟩
            unfold HasInt at *; rw [hv]; simpa [wBits, Nat.mod_eq_of_lt X.isLt] using hX
          · rename_i hw
            cases hb
            have hw : w = .W32 := by cases w <;> simp_all
            subst hw
            refine ⟨((X.toNat % 2 ^ 32 : Nat) : Int), 0, fun ι' hι hX => ⟨?_, ?_⟩⟩
            · exact lowFacts_holds (by rw [hι, val2_x]) (by omega) (by omega) (cong_low (by decide) hX)
            · apply hasInt_toNat; rw [hι, val2_x, hv]; simp [wBits]
        · rename_i h0
          cases hb
          refine ⟨((X.toNat % 2 ^ wBits w : Nat) : Int), ((X.toNat % 2 ^ wBits w / 2 ^ immr : Nat) : Int),
            fun ι' hι hX => ⟨?_, ?_⟩⟩
          · intro c hc
            rcases List.mem_append.1 hc with hc | hc
            · refine urepFacts_holds (by rw [hι, val2_x]) (by omega) ?_ ?_ c hc
              · have := Nat.mod_lt X.toNat (Nat.two_pow_pos (wBits w)); push_cast; omega
              · have := cong_low (len := wBits w) (by cases w <;> decide) hX; push_cast at this ⊢; exact this
            · have := natDiv_facts (X.toNat % 2 ^ wBits w) immr
              exact shrFacts_holds (by rw [hι, val2_x]) (by rw [hι, val2_x1]) this.1 this.2 c hc
          · apply hasInt_toNat; rw [hι, val2_x1, hv]
      · rename_i hlsr
        split at hb
        · rename_i hlsl
          have hv := bf_lsl w (atWidth w d) X immr imms h1 hlsl
          split at hb
          · rename_i hw; subst hw; cases hb
            refine ⟨0, 0, fun ι' _ hX => ⟨by simp, ?_⟩⟩
            rw [hv]; simpa [atWidth] using hasInt_shl hX (wBits .W64 - immr)
          · rename_i hw
            cases hb
            have hw : w = .W32 := by cases w <;> simp_all
            subst hw
            have hvn : (atWidth .W32 (evalBitfield .W32 .UBFM (atWidth .W32 d) (atWidth .W32 X) immr imms)).toNat =
                X.toNat * 2 ^ (32 - immr) % 2 ^ 32 := by
              rw [hv, atWidth_toNat]
              simp only [atWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
                Nat.shiftLeft_eq, wBits]
              have hY : X.toNat % 2 ^ 32 % 2 ^ 64 = X.toNat % 2 ^ 32 :=
                Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
              rw [hY, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_mul_mod]
            refine ⟨((X.toNat * 2 ^ (32 - immr) % 2 ^ 32 : Nat) : Int), 0, fun ι' hι hX => ⟨?_, ?_⟩⟩
            · refine lowFacts_holds (by rw [hι, val2_x]) (by omega) ?_ ?_
              · have := Nat.mod_lt (X.toNat * 2 ^ (32 - immr)) (show 2 ^ 32 > 0 by decide); omega
              · have := shl_mod32 X.toNat (e.eval ι') (32 - immr) (by unfold HasInt at hX; exact hX)
                simpa [wBits, IExpr.eval_smul, Int.mul_comm] using this
            · apply hasInt_toNat; rw [hι, val2_x, hvn]
        · rename_i hlsl
          split at hb
          · rename_i h3
            have hv := bf_ubfx w (atWidth w d) X immr imms h2 hlsr h3
            split at hb
            · rename_i h0; subst h0; cases hb
              have hm : X.toNat % 2 ^ wBits w / 2 ^ 0 % 2 ^ (imms + 1 - 0) = X.toNat % 2 ^ (imms + 1) := by
                simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero]; exact mod_mod_pow _ _ _ (by omega)
              refine ⟨((X.toNat % 2 ^ (imms + 1) : Nat) : Int), 0, fun ι' hι hX => ⟨?_, ?_⟩⟩
              · have := Nat.mod_lt X.toNat (Nat.two_pow_pos (imms + 1))
                refine lowFacts_holds (by rw [hι, val2_x]) (by omega) (by push_cast at this ⊢; omega) ?_
                exact cong_low (by cases w <;> simp [wBits] at h2 <;> omega) hX
              · apply hasInt_toNat; rw [hι, val2_x, hv, hm]
            · cases hb
              refine ⟨((X.toNat % 2 ^ wBits w / 2 ^ immr % 2 ^ (imms + 1 - immr) : Nat) : Int), 0,
                fun ι' hι hX => ⟨?_, ?_⟩⟩
              · have := Nat.mod_lt (X.toNat % 2 ^ wBits w / 2 ^ immr) (Nat.two_pow_pos (imms + 1 - immr))
                intro c hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl <;>
                  simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_lit,
                    IExpr.eval_var, hι, val2_x, decide_eq_true_eq] <;> push_cast at this ⊢ <;> omega
              · apply hasInt_toNat; rw [hι, val2_x, hv]
          · rename_i h3
            have hv := bf_ubfiz w (atWidth w d) X immr imms h1 hlsl (by omega)
            cases hb
            refine ⟨((X.toNat % 2 ^ (imms + 1) : Nat) : Int), 0, fun ι' hι hX => ⟨?_, ?_⟩⟩
            · have := Nat.mod_lt X.toNat (Nat.two_pow_pos (imms + 1))
              refine lowFacts_holds (by rw [hι, val2_x]) (by omega) (by push_cast at this ⊢; omega) ?_
              exact cong_low (by cases w <;> simp [wBits] at h1 <;> omega) hX
            · apply hasInt_toNat'
              rw [IExpr.eval_smul, IExpr.eval_var, hι, val2_x, hv]; push_cast; rw [Int.mul_comm]
    | SBFM =>
      simp only at hb
      split at hb
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [wBits] at h1
        have hv := bf_asr (atWidth .W64 d) (atWidth .W64 X) immr h1
        simp only [atWidth] at hv ⊢
        split at hb
        · rename_i h0; subst h0; cases hb
          refine ⟨0, 0, fun ι' _ hX => ⟨by simp, ?_⟩⟩
          rw [hv]; simpa using hX
        · cases hb
          refine ⟨X.toInt, X.toInt / 2 ^ immr, fun ι' hι hX => ⟨?_, ?_⟩⟩
          · intro c hc
            rcases List.mem_append.1 hc with hc | hc
            · have hl := X.le_toInt; have hu := X.toInt_lt
              refine srepFacts_holds (by rw [hι, val2_x]) ?_ ?_ ?_ c hc
              · simp at hl ⊢; omega
              · simp at hu ⊢; omega
              · exact toInt_cong hX
            · have := div_facts X.toInt immr
              exact shrFacts_holds (by rw [hι, val2_x]) (by rw [hι, val2_x1]) this.1 this.2 c hc
          · apply hasInt_of_toInt
            rw [IExpr.eval_var, hι, val2_x1]
            have : evalBitfield .W64 .SBFM d X immr 63 = X.sshiftRight immr := by simpa [atWidth] using hv
            rw [this, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; norm_cast
      · cases hb
  · cases hb

theorem lowMaskLen_sound {m len : Nat} (h : lowMaskLen m = some len) : 2 ^ len = m + 1 := by
  unfold lowMaskLen at h
  split at h
  · cases h; assumption
  · cases h

theorem and_mask_toNat (w : RegWidth) (X mask : Word) {len : Nat}
    (hl : lowMaskLen (atWidth w mask).toNat = some len) :
    len ≤ wBits w ∧ (atWidth w (atWidth w X &&& mask)).toNat = X.toNat % 2 ^ len := by
  have h2 := lowMaskLen_sound hl
  rw [atWidth_toNat] at h2
  have hN : len ≤ wBits w := by
    have : mask.toNat % 2 ^ wBits w < 2 ^ wBits w := Nat.mod_lt _ (Nat.two_pow_pos _)
    exact (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).1 (by omega)
  refine ⟨hN, ?_⟩
  rw [atWidth_toNat, BitVec.toNat_and, atWidth_toNat, Nat.and_mod_two_pow, Nat.mod_mod,
    show mask.toNat % 2 ^ wBits w = 2 ^ len - 1 by omega, Nat.and_two_pow_sub_one_eq_mod,
    mod_mod_pow _ _ _ hN]

theorem runMask_sound {N m j k : Nat} (h : runMask N m = some (j, k)) :
    m + 2 ^ k = 2 ^ j ∧ j ≤ N := by
  unfold runMask at h
  dsimp only at h
  split at h
  · rename_i hc; cases h; omega
  · cases h

theorem and_run_toNat (w : RegWidth) (X mask : Word) {j k : Nat}
    (hk : runMask (wBits w) (atWidth w mask).toNat = some (j, k)) :
    j ≤ wBits w ∧ k ≤ j ∧ (atWidth w (atWidth w X &&& mask)).toNat =
      2 ^ k * (X.toNat % 2 ^ j / 2 ^ k) := by
  obtain ⟨h2, hjN⟩ := runMask_sound hk
  generalize hM : (atWidth w mask).toNat = m at h2 hk
  have hkj : k ≤ j := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).1 (by omega)
  have hpk : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← Nat.pow_add]; congr 1; omega
  refine ⟨hjN, hkj, ?_⟩
  have hm' : m = 2 ^ k * (2 ^ (j - k) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← hpk]; omega
  have hv : (atWidth w (atWidth w X &&& mask)).toNat = X.toNat % 2 ^ wBits w &&& m := by
    rw [atWidth_toNat, BitVec.toNat_and, atWidth_toNat, Nat.and_mod_two_pow, Nat.mod_mod, ← hM,
      atWidth_toNat]
  rw [hv, ← mod_mod_pow X.toNat j (wBits w) hjN]
  generalize X.toNat % 2 ^ wBits w = u
  have hmod : (u &&& m) % 2 ^ k = 0 := by
    rw [Nat.and_mod_two_pow, hm', Nat.mul_mod_right, Nat.and_zero]
  have hdiv : (u &&& m) / 2 ^ k = u % 2 ^ j / 2 ^ k := by
    rw [Nat.and_div_two_pow, hm', Nat.mul_div_cancel_left _ (Nat.two_pow_pos k),
      Nat.and_two_pow_sub_one_eq_mod, hpk, Nat.mod_mul_right_div_self]
  have := Nat.mod_add_div (u &&& m) (2 ^ k)
  rw [hmod, hdiv] at this; omega

theorem wBits_le (w : RegWidth) : wBits w ≤ 64 := by cases w <;> decide

private theorem valueDomain_sound (f : Fn) (E : Env) (ι : Val) :
    Lower.ValueDomain.Sound valueDomain ι (fun ty s => Holds f E ty s ι) where
  running h := h.run
  pc h a := h.setPC a
  read h he := readTy_sound h he
  write h he hv := h.write he hv

private theorem adr_lands {f : Fn} {E : Env} {P : Perm} {S S' : Ty} {s : Arm64.State}
    {ι : Val} {k : Nat} (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k)
    (page : Bool) (rd : Arm64.Reg) (off : Word)
    (hw : write S rd (.lit (adrVal (f.pcOf k) page off)) = some S') :
    InstrOk P (.adr page rd off) s ∧ (exec (.adr page rd off) s).status = .Running ∧
      Lands f E (exec (.adr page rd off) s) ι [(k + 1, S')] := by
  let post : Lower.ValueFlow Ty → Bool := fun q =>
    decide (q.ty = S' ∧ q.flow.pc = f.pcOf (k + 1))
  have hcheck : Lower.checkValue valueDomain (.adr page rd off) s.pc S post = true := by
    rw [hpc, Lower.checkValue_adr]
    have hpost : post ⟨S', ⟨f.pcOf k + 4#64, 0⟩⟩ = true := by
      exact decide_eq_true ⟨rfl, pcOf_succ f k⟩
    have hw' : valueDomain.write S rd (Lower.wordLiteral
        ((if page then f.pcOf k &&& 0xfffffffffffff000#64 else f.pcOf k) + off)) = some S' := hw
    cases rd with
    | xzr =>
      have he : S = S' := Option.some.inj hw
      exact he ▸ hpost
    | sp =>
      dsimp only [Lower.writeSlot]
      rw [hw']
      exact hpost
    | gpr r =>
      by_cases hr : r = 31#5
      · simp [write, gpr?, hr] at hw
      · simp only [Lower.writeSlot, hr, ↓reduceIte, hw', Option.any_some]
        exact hpost
  obtain ⟨t, q, hp, hex, hq, hty, hpost⟩ :=
    Lower.checkValue_sound valueDomain (valueDomain_sound f E ι) P h hcheck
  obtain ⟨ht, hqpc⟩ := of_decide_eq_true hpost
  rw [hex]
  refine ⟨hp, hty.run, _, List.mem_singleton_self _, hq.trans hqpc, ι, ?_, fun _ _ => rfl⟩
  exact ht ▸ hty

theorem valInfo_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {i : Arm64.Instr}
    {rd : Arm64.Reg} {ds : List Constr} {e : IExpr} {outs : List (Nat × Ty)}
    (hv : valInfo S (f.freshAt S) (f.pcOf k) i = some (rd, ds, e))
    (hs : (write S rd e).map (fun S' => [(k + 1, S'.addFacts ds)]) = some outs) :
    InstrOk P i s ∧ (exec i s).status = .Running ∧ Lands f E (exec i s) ι outs := by
  cases i
  case moveWide w op rd0 imm hw =>
    cases op
    case MOVK =>
      simp only [valInfo] at hv
      cases he : readTy S rd0 <;> rw [he] at hv
      · cases hv
      rename_i e0
      by_cases ht : e0.terms.isEmpty = true
      · simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl, rfl⟩ := hv
        have hX := ofInt_of_hasInt (readTy_sound h he) ht
        refine val_lands' C h hpc (by trivial) (exec_moveWide _ _ _ _ _ s) 0 0
          (fun _ => ⟨by simp, ?_⟩) hs
        rw [hX]; exact lit_hasInt _ _
      · simp [ht] at hv
    all_goals
      simp only [valInfo, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      exact val_lands' C h hpc (by trivial) (exec_moveWide _ _ _ _ _ s) 0 0
        (fun _ => ⟨by simp, lit_hasInt _ _⟩) hs
  case bitfield w op rd0 rn immr imms =>
    simp only [valInfo] at hv
    cases he : readTy S rn <;> rw [he] at hv
    · cases hv
    rename_i e0
    obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.1 hv
    cases hre
    obtain ⟨a, b, hab⟩ := bfVal_sound (ι := ι) hr (s.readReg64 rd) (s.readReg64 rn)
    exact val_lands' C h hpc (by trivial) (by rw [exec_bitfield, readReg_eq, readReg_eq]) a b
      (fun h2 => hab _ rfl (readTy_sound h2 he)) hs
  case logicalImm w op rd0 rn mask =>
    cases op
    case ORR =>
      cases rn
      case xzr =>
        simp only [valInfo, Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl, rfl⟩ := hv
        exact val_lands' C h hpc (by trivial) (exec_logicalImm_orr _ _ _ s) 0 0
          (fun _ => ⟨by simp, lit_hasInt _ _⟩) hs
      all_goals simp [valInfo] at hv
    case AND =>
      simp only [valInfo] at hv
      cases he : readTy S rn <;> rw [he] at hv
      · cases hv
      rename_i e0
      simp only at hv
      cases hl : lowMaskLen (atWidth w mask).toNat <;> rw [hl] at hv
      · simp only at hv
        cases hk : runMask (wBits w) (atWidth w mask).toNat <;> rw [hk] at hv
        · cases hv
        rename_i jk
        obtain ⟨jj, kk⟩ := jk
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl, rfl⟩ := hv
        obtain ⟨hjN, hkj, hval⟩ := and_run_toNat w (s.readReg64 rn) mask hk
        have hcong := fun ι' (h2 : Holds f E S s ι') =>
          cong_low (len := jj) (Nat.le_trans hjN (wBits_le w)) (readTy_sound h2 he)
        have hUlt := Nat.mod_lt (s.readReg64 rn).toNat (Nat.two_pow_pos jj)
        generalize (s.readReg64 rn).toNat % 2 ^ jj = U at hval hcong hUlt
        have hdm := Nat.mod_add_div U (2 ^ kk)
        have hlt := Nat.mod_lt U (Nat.two_pow_pos kk)
        have hq1 : 2 ^ kk * (U / 2 ^ kk) ≤ U := by omega
        have hq2 : U < 2 ^ kk * (U / 2 ^ kk) + 2 ^ kk := by omega
        have hq3 : (2 ^ kk * (U / 2 ^ kk)) % 2 ^ kk = 0 := Nat.mul_mod_right _ _
        refine val_lands' C h hpc (by trivial) (exec_logicalImm_and _ _ _ _ s)
          (U : Int) ((2 ^ kk * (U / 2 ^ kk) : Nat) : Int) (fun h2 => ⟨?_, ?_⟩) hs
        · intro c hc
          rcases List.mem_append.1 hc with hc | hc
          · exact lowFacts_holds (val2_x _ _ _ _) (by omega) (by exact_mod_cast hUlt)
              (by exact_mod_cast hcong _ h2) c hc
          · simp only [alignFacts, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl <;>
              simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_lit,
                IExpr.eval_var, val2_x, val2_x1, decide_eq_true_eq]
            · exact_mod_cast hq3
            · exact_mod_cast hq1
            · have : U + 1 ≤ 2 ^ kk * (U / 2 ^ kk) + 2 ^ kk := hq2
              exact_mod_cast this
        · apply hasInt_toNat; rw [val2_x1, hval]
      · rename_i len
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl, rfl⟩ := hv
        obtain ⟨hN, hval⟩ := and_mask_toNat w (s.readReg64 rn) mask hl
        refine val_lands' C h hpc (by trivial) (exec_logicalImm_and _ _ _ _ s)
          (((s.readReg64 rn).toNat % 2 ^ len : Nat) : Int) 0 (fun h2 => ⟨?_, ?_⟩) hs
        · have := Nat.mod_lt (s.readReg64 rn).toNat (Nat.two_pow_pos len)
          exact lowFacts_holds (val2_x _ _ _ _) (by omega) (by push_cast at this ⊢; omega)
            (cong_low (Nat.le_trans hN (wBits_le w)) (readTy_sound h2 he))
        · apply hasInt_toNat; rw [val2_x, hval]
    all_goals simp [valInfo] at hv
  case logicalShift w op rd0 rn rm sh amt =>
    cases w <;> cases op <;> cases rn <;> cases sh <;> simp only [valInfo] at hv <;>
      try cases hv
    all_goals first
      | (cases amt with
          | zero =>
            simp only at hv
            cases he : readTy S rm <;> rw [he] at hv
            · cases hv
            rename_i e0
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv
            obtain ⟨rfl, rfl, rfl⟩ := hv
            exact val_lands' C h hpc (by trivial) (exec_mvn _ _ s) 0 0
              (fun h2 => ⟨by simp, hasInt_not (readTy_sound h2 he)⟩) hs
          | succ n => simp at hv)
      | simp at hv
  case adr page rd0 off =>
    simp only [valInfo, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    obtain ⟨S', hw, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact adr_lands h hpc page rd0 off hw
  case dataProc3 w op rd0 rn rm ra =>
    have hop : op = .MADD ∨ op = .MSUB := by
      cases op <;> first | exact .inl rfl | exact .inr rfl | simp [valInfo] at hv
    simp only [valInfo, hop, ↓reduceIte] at hv
    cases ha : readTy S rn <;> cases hb : readTy S rm <;> cases hc : readTy S ra <;>
      rw [ha, hb, hc] at hv
    all_goals try cases hv
    rename_i a0 b0 c0
    simp only at hv
    cases hp : mulConst a0 b0 <;> rw [hp] at hv
    · cases hv
    rename_i p
    obtain ⟨sb, hex, hY⟩ : ∃ sb : Bool, exec (.dataProc3 w op rd0 rn rm ra) s =
        (s.writeReg64 rd0 (atWidth w (if sb then s.readReg64 ra - s.readReg64 rn * s.readReg64 rm
          else s.readReg64 ra + s.readReg64 rn * s.readReg64 rm))).advancePC ∧
        ∀ ι', Holds f E S s ι' → HasInt ι'
          (if sb then s.readReg64 ra - s.readReg64 rn * s.readReg64 rm
            else s.readReg64 ra + s.readReg64 rn * s.readReg64 rm)
          (if op = .MADD then c0.add p else c0.sub p) := by
      rcases hop with rfl | rfl
      · refine ⟨false, exec_madd w false rd0 rn rm ra s, fun ι' h' => ?_⟩
        have hm := mulConst_hasInt (readTy_sound h' ha) (readTy_sound h' hb) hp
        simpa using hasInt_add (readTy_sound h' hc) hm
      · refine ⟨true, exec_madd w true rd0 rn rm ra s, fun ι' h' => ?_⟩
        have hm := mulConst_hasInt (readTy_sound h' ha) (readTy_sound h' hb) hp
        simpa using hasInt_sub (readTy_sound h' hc) hm
    cases w
    · simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      generalize (if sb then s.readReg64 ra - s.readReg64 rn * s.readReg64 rm
          else s.readReg64 ra + s.readReg64 rn * s.readReg64 rm) = Y at hex hY
      refine val_lands' C h hpc (by trivial) hex ((Y.toNat % 2 ^ 32 : Nat) : Int) 0
        (fun h2 => ⟨?_, ?_⟩) hs
      · have := Nat.mod_lt Y.toNat (show 2 ^ 32 > 0 by decide)
        exact lowFacts_holds (val2_x _ _ _ _) (by omega) (by exact_mod_cast this)
          (cong_low (by decide) (hY _ h2))
      · apply hasInt_toNat; rw [val2_x, atWidth_toNat]; rfl
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      exact val_lands' C h hpc (by trivial) hex 0 0
        (fun h2 => ⟨by simp, by simpa [atWidth] using hY _ h2⟩) hs
  all_goals simp [valInfo] at hv

/-! ### Test bit and branch -/

theorem exec_tbz (w : RegWidth) (nz : Bool) (rt : Arm64.Reg) (bit : Nat) (off : BitVec 64)
    (s : Arm64.State) :
    exec (.tbz w nz rt bit off) s =
      if ((s.readReg64 rt).getLsbD bit == nz) then s.setPC (s.pc + off) else s.advancePC := by
  simp [A64.exec, execInstWithSvc]

theorem bit_zero_iff (X : Word) (bit : Nat) :
    X.getLsbD bit = false ↔ X.toNat % 2 ^ (bit + 1) < 2 ^ bit := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
  have := Nat.mod_lt X.toNat (Nat.two_pow_pos bit)
  have h2 := Nat.mod_lt (X.toNat / 2 ^ bit) (show 2 > 0 by decide)
  have hp := Nat.two_pow_pos bit
  simp only [decide_eq_false_iff_not]
  constructor
  · intro hne
    have : X.toNat / 2 ^ bit % 2 = 0 := by omega
    rw [this]; omega
  · intro hlt heq
    rw [heq] at hlt; omega

theorem tbz_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k j : Nat}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) {w : RegWidth}
    {nz : Bool} {rt : Arm64.Reg} {bit : Nat} {off : Word} {e : IExpr}
    (he : readTy S rt = some e) (hj : f.target k off = some j) (hb : bit < 64) :
    InstrOk P (.tbz w nz rt bit off) s ∧ (exec (.tbz w nz rt bit off) s).status = .Running ∧
      Lands f E (exec (.tbz w nz rt bit off) s) ι
        (let z := Constr.lt (.var (f.freshAt S)) (.lit (2 ^ bit))
         let (taken, fall) := if nz then (Constr.not z, z) else (z, Constr.not z)
         [(j, S.addFacts (lowFacts (f.freshAt S) (bit + 1) e ++ [taken])),
          (k + 1, S.addFacts (lowFacts (f.freshAt S) (bit + 1) e ++ [fall]))]) := by
  obtain ⟨htj, -⟩ := target_sound hj
  obtain ⟨hok, hbranch⟩ := Lower.checked_tbz s h.run P w nz rt bit off
  rw [hbranch]
  refine ⟨hok, by split <;> exact h.run, ?_⟩
  have h1 := C.fresh h (((s.readReg64 rt).toNat % 2 ^ (bit + 1) : Nat) : Int)
  have hx : setVal ι (f.freshAt S) (((s.readReg64 rt).toNat % 2 ^ (bit + 1) : Nat) : Int) (f.freshAt S) =
      (((s.readReg64 rt).toNat % 2 ^ (bit + 1) : Nat) : Int) := by simp [setVal]
  have hds : ∀ d ∈ lowFacts (f.freshAt S) (bit + 1) e,
      d.holds (setVal ι (f.freshAt S) (((s.readReg64 rt).toNat % 2 ^ (bit + 1) : Nat) : Int)) := by
    have := Nat.mod_lt (s.readReg64 rt).toNat (Nat.two_pow_pos (bit + 1))
    exact lowFacts_holds hx (by omega) (by exact_mod_cast this)
      (cong_low (by omega) (readTy_sound h1 he))
  have hz : (Constr.lt (.var (f.freshAt S)) (.lit (2 ^ bit))).holds
      (setVal ι (f.freshAt S) (((s.readReg64 rt).toNat % 2 ^ (bit + 1) : Nat) : Int)) ↔ (s.readReg64 rt).getLsbD bit = false := by
    rw [bit_zero_iff]
    simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_add, IExpr.eval_var, IExpr.eval_lit,
      hx, decide_eq_true_eq]
    constructor
    · intro h; have : (s.readReg64 rt).toNat % 2 ^ (bit + 1) + 1 ≤ 2 ^ bit := by exact_mod_cast h
      omega
    · intro h; exact_mod_cast h
  have hlow := setVal_low (f := f) (S := S) ι (((s.readReg64 rt).toNat % 2 ^ (bit + 1) : Nat) : Int)
  have land : ∀ (c : Constr) (p : Constr), c.holds (setVal ι (f.freshAt S)
      (((s.readReg64 rt).toNat % 2 ^ (bit + 1) : Nat) : Int)) →
      Holds f E (S.addFacts (lowFacts (f.freshAt S) (bit + 1) e ++ [c])) s
        (setVal ι (f.freshAt S) (((s.readReg64 rt).toNat % 2 ^ (bit + 1) : Nat) : Int)) := by
    intro c _ hc
    refine h1.addFacts fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · exact hds d hd
    · simp only [List.mem_singleton] at hd; subst hd; exact hc
  by_cases hbit : (s.readReg64 rt).getLsbD bit = false
  · have hzt := hz.2 hbit
    cases nz
    · simp only [hbit, beq_self_eq_true, ↓reduceIte]
      exact ⟨_, List.mem_cons_self .., by simp [State.setPC, hpc, htj], _,
        (land _ (.tt) hzt).setPC _, hlow⟩
    · simp (config := {decide := true}) only [hbit, ↓reduceIte]
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by simp [State.advancePC, hpc, pcOf_succ], _, (land _ .tt hzt).advancePC, hlow⟩
  · have hbt : (s.readReg64 rt).getLsbD bit = true := by simpa using hbit
    have hzn : (Constr.not (Constr.lt (.var (f.freshAt S)) (.lit (2 ^ bit)))).holds
        (setVal ι (f.freshAt S) (((s.readReg64 rt).toNat % 2 ^ (bit + 1) : Nat) : Int)) := by
      have : ¬ (Constr.lt (.var (f.freshAt S)) (.lit (2 ^ bit))).holds
          (setVal ι (f.freshAt S) (((s.readReg64 rt).toNat % 2 ^ (bit + 1) : Nat) : Int)) := fun hh => hbit (hz.1 hh)
      simpa [Constr.holds, Constr.eval] using this
    cases nz
    · simp (config := {decide := true}) only [hbt, ↓reduceIte]
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        by simp [State.advancePC, hpc, pcOf_succ], _, (land _ .tt hzn).advancePC, hlow⟩
    · simp only [hbt, beq_self_eq_true, ↓reduceIte]
      exact ⟨_, List.mem_cons_self .., by simp [State.setPC, hpc, htj], _,
        (land _ .tt hzn).setPC _, hlow⟩

/-! ### `nop` -/

theorem nop_sound {f : Fn} {E : Env} {P : Perm} {S : Ty} {s : Arm64.State} {ι : Val} {k : Nat}
    (h : Holds f E S s ι) (hpc : s.pc = f.pcOf k) :
    InstrOk P .nop s ∧ (exec .nop s).status = .Running ∧ Lands f E (exec .nop s) ι [(k + 1, S)] := by
  have he : exec .nop s = s.advancePC := by simp [A64.exec, execInstWithSvc]
  rw [he]
  exact ⟨trivial, h.run, lands_next hpc rfl h.advancePC (fun _ _ => rfl)⟩

end NoCompiler.A64
