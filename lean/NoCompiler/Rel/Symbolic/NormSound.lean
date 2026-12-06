import NoCompiler.Rel.Symbolic.Norm

/-! The normaliser preserves values: `nf_eval`, `norm_eval`. -/
namespace NoCompiler.Rel
open NoCompiler.Typed.Bytes

/-- Any valuation (for statements that do not depend on one). -/
def Env.zero : Env := ⟨fun _ => 0, fun _ _ => 0, fun _ => fun _ => 0, fun _ _ _ _ => 0⟩

namespace Tm

@[simp] theorem isW_rop (op a b) : (Tm.rop op a b).isW = true := rfl
@[simp] theorem isW_lit (x) : (Tm.lit x).isW = true := rfl

@[simp] theorem W_lit (ρ : Env) (x) : (Tm.lit x).W ρ = x := rfl
@[simp] theorem W_rop (ρ : Env) (op a b) : (Tm.rop op a b).W ρ = evalR op (a.W ρ) (b.W ρ) := rfl
@[simp] theorem W_rwop (ρ : Env) (op a b) : (Tm.rwop op a b).W ρ = evalRW op (a.W ρ) (b.W ρ) := rfl
@[simp] theorem W_uop (ρ : Env) (op a) : (Tm.uop op a).W ρ = evalU op (a.W ρ) := rfl
@[simp] theorem W_sh (ρ : Env) (op a n) : (Tm.sh op a n).W ρ = evalSh op (a.W ρ) n := rfl
@[simp] theorem W_shw (ρ : Env) (op a n) : (Tm.shw op a n).W ρ = evalShW op (a.W ρ) n := rfl
@[simp] theorem W_ld (ρ : Env) (op m a) : (Tm.ld op m a).W ρ = loadVal op (m.M ρ) (a.W ρ) := rfl
@[simp] theorem W_b2w (ρ : Env) (c) : (Tm.b2w c).W ρ = bool64 (c.B ρ) := rfl
@[simp] theorem B_blit (ρ : Env) (b) : (Tm.blit b).B ρ = b := rfl
@[simp] theorem B_br (ρ : Env) (op a b) : (Tm.br op a b).B ρ = evalBr op (a.W ρ) (b.W ρ) := rfl
@[simp] theorem B_bnot (ρ : Env) (c) : (Tm.bnot c).B ρ = !(c.B ρ) := rfl
@[simp] theorem M_st (ρ : Env) (w m a v) :
    (Tm.st w m a v).M ρ = writeLE (m.M ρ) (a.W ρ) (v.W ρ).toNat w := rfl
@[simp] theorem M_mvar (ρ : Env) (j) : (Tm.mvar j).M ρ = ρ.m j := rfl
@[simp] theorem W_var (ρ : Env) (i) : (Tm.var i).W ρ = ρ.w i := rfl
@[simp] theorem W_hv (ρ : Env) (s r) : (Tm.hv s r).W ρ = ρ.h s r := rfl

/-- Two word terms with equal values evaluate equally. -/
theorem eval_eq_of_W {a b : Tm} (ha : a.isW = true) (hb : b.isW = true) (ρ : Env)
    (h : a.W ρ = b.W ρ) : a.eval ρ = b.eval ρ := by
  rw [eval_of_isW ha, eval_of_isW hb, h]
theorem eval_eq_of_B {a b : Tm} (ha : a.isB = true) (hb : b.isB = true) (ρ : Env)
    (h : a.B ρ = b.B ρ) : a.eval ρ = b.eval ρ := by
  rw [eval_of_isB ha, eval_of_isB hb, h]
end Tm

namespace LinW
variable (ρ : Env)

theorem evalT_ins (k : Word) (a : Tm) : ∀ l, evalT ρ (ins k a l) = k * a.W ρ + evalT ρ l
  | [] => by
    by_cases hk : k = 0
    · subst hk; simp [ins, evalT]
    · rw [ins, if_neg hk]; simp [evalT]
  | (k', a') :: r => by
    unfold ins
    by_cases he : a = a'
    · subst he
      by_cases hz : k + k' = 0
      · simp only [ite_true, hz, evalT]
        have : k' = -k := by bv_omega
        subst this; grind
      · simp only [ite_true, hz, ite_false, evalT]; grind
    · simp only [he, if_false]
      split
      · split
        · rename_i hk; subst hk; simp [evalT]
        · simp only [evalT]; try grind
      · simp only [evalT, evalT_ins k a r]; try grind

theorem evalT_foldr_ins (l acc : List (Word × Tm)) (f : Word → Word) (hf : ∀ k, f k = f 1 * k) :
    evalT ρ (l.foldr (fun t acc => ins (f t.1) t.2 acc) acc) = f 1 * evalT ρ l + evalT ρ acc := by
  induction l with
  | nil => simp [evalT]
  | cons t r ih =>
    simp only [List.foldr_cons, evalT_ins, ih, evalT, hf t.1]; grind

@[simp] theorem eval_lit (c : Word) : (lit c).eval ρ = c := by simp [lit, eval, evalT]
@[simp] theorem eval_atom (a : Tm) : (atom a).eval ρ = a.W ρ := by
  simp [atom, eval, evalT_ins, evalT]
@[simp] theorem eval_add (x y : LinW) : (x.add y).eval ρ = x.eval ρ + y.eval ρ := by
  simp only [add, eval]
  have := evalT_foldr_ins ρ y.ts x.ts id (fun k => by simp)
  simp only [id] at this
  rw [this]; grind
@[simp] theorem eval_smul (k : Word) (x : LinW) : (x.smul k).eval ρ = k * x.eval ρ := by
  simp only [smul, eval]
  have := evalT_foldr_ins ρ x.ts [] (fun k' => k * k') (fun k' => by grind)
  rw [this]; simp [evalT]; grind
@[simp] theorem eval_neg (x : LinW) : x.neg.eval ρ = - x.eval ρ := by
  simp [neg]; grind
@[simp] theorem eval_sub (x y : LinW) : (x.sub y).eval ρ = x.eval ρ - y.eval ρ := by
  simp [sub]; grind

theorem const?_eval {x : LinW} {k : Word} (h : x.const? = some k) : x.eval ρ = k := by
  unfold const? at h
  split at h
  · rename_i h0; cases h; simp [eval, h0, evalT]
  · cases h

theorem term_isW (k : Word) (a : Tm) : (term k a).isW = true := by
  unfold term; split
  · rename_i h; exact h.2
  · rfl
theorem W_term (k : Word) (a : Tm) : (term k a).W ρ = k * a.W ρ := by
  unfold term; split
  · rename_i h; rw [h.1]; grind
  · simp [evalR]

theorem foldl_term (r : List (Word × Tm)) (s : Tm) (hs : s.isW = true) :
    (r.foldl (fun acc t => Tm.rop .add acc (term t.1 t.2)) s).isW = true ∧
    (r.foldl (fun acc t => Tm.rop .add acc (term t.1 t.2)) s).W ρ = s.W ρ + evalT ρ r := by
  induction r generalizing s with
  | nil => simp [evalT, hs]
  | cons t r ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (Tm.rop .add s (term t.1 t.2)) rfl
    refine ⟨h1, ?_⟩
    rw [h2]; simp [evalR, W_term, evalT]; grind

theorem toTm_isW (x : LinW) : x.toTm.isW = true := by
  unfold toTm; split
  · rfl
  · simp only; split
    · exact (foldl_term Env.zero _ _ (term_isW _ _)).1
    · rfl
theorem W_toTm (x : LinW) : x.toTm.W ρ = x.eval ρ := by
  unfold toTm; split
  · rename_i h; simp [eval, h, evalT]
  · rename_i k a r h
    simp only
    have := foldl_term ρ r (term k a) (term_isW _ _)
    split
    · rename_i hc; rw [this.2]; simp [eval, h, hc, evalT, W_term]
    · simp only [Tm.W_rop, evalR]; rw [this.2]; simp [eval, h, evalT, W_term]; grind
theorem eval_toTm (x : LinW) : x.toTm.eval ρ = .w (x.eval ρ) := by
  rw [Tm.eval_of_isW (toTm_isW x), W_toTm]
end LinW

theorem pow2_mul (x : Word) (n : Nat) : x <<< n = pow2 n * x := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [pow2, BitVec.toNat_twoPow]

theorem lin_eval (ρ : Env) (t : Tm) : (lin t).eval ρ = t.W ρ := by
  induction t with
  | rop op a b ia ib =>
    cases op
    case mul =>
      simp only [lin]; split
      · have := LinW.const?_eval ρ ‹(lin a).const? = some _›; simp [evalR, ← ia, ← ib, this]
      · have := LinW.const?_eval ρ ‹(lin b).const? = some _›; simp [evalR, ← ia, ← ib, this]; grind
      · simp [evalR]
    all_goals simp [lin, ia, ib, evalR] <;> bv_omega
  | sh op a n ia => cases op <;> simp [lin, ia, evalSh, pow2_mul, Tm.isW]
  | _ => simp [lin]

theorem nfLin_eval {t : Tm} (ht : t.isW = true) (ρ : Env) : (nfLin t).eval ρ = t.eval ρ := by
  unfold nfLin; rw [LinW.eval_toTm, lin_eval, Tm.eval_of_isW ht]

theorem nfLin_isW (t : Tm) : (nfLin t).isW = true := LinW.toTm_isW _

theorem order_eval {a b : Tm} {p : Tm × Tm} (h : order a b = p) :
    (p = (a, b)) ∨ (p = (b, a)) := by
  unfold order at h; split at h <;> simp_all

theorem W_pmul (ρ : Env) (a b : Tm) : (pmul a b).W ρ = a.W ρ * b.W ρ := by
  unfold pmul
  rcases order_eval (a := a) (b := b) rfl with h | h <;> rw [h]
  · rfl
  · show evalR .mul (b.W ρ) (a.W ρ) = _
    simp only [evalR]; exact BitVec.mul_comm _ _

namespace LinW

theorem eval_mulT (ρ : Env) (k : Word) (a : Tm) (y : LinW) :
    (mulT k a y).eval ρ = k * a.W ρ * y.eval ρ := by
  have h : ∀ (l : List (Word × Tm)) (acc : List (Word × Tm)),
      evalT ρ (l.foldr (fun u acc => ins (k * u.1) (pmul a u.2) acc) acc)
        = k * a.W ρ * evalT ρ l + evalT ρ acc := by
    intro l acc
    induction l with
    | nil => simp [evalT]
    | cons u r ih =>
      simp only [List.foldr_cons, evalT_ins, ih, evalT, W_pmul]
      grind
  simp only [mulT, eval, h, evalT_ins, evalT]
  grind

theorem eval_mulL (ρ : Env) (x y : LinW) : (mulL x y).eval ρ = x.eval ρ * y.eval ρ := by
  have h : ∀ (l : List (Word × Tm)),
      (l.foldr (fun t acc => (mulT t.1 t.2 y).add acc) (lit 0)).eval ρ
        = evalT ρ l * y.eval ρ := by
    intro l
    induction l with
    | nil => simp [evalT]
    | cons t r ih =>
      simp only [List.foldr_cons, eval_add, ih, eval_mulT, evalT]
      grind
  simp only [mulL, eval_add, eval_smul, h]
  simp only [eval]; grind

end LinW

/-! ## Conditions -/

theorem nfNot_isB (c : Tm) : (nfNot c).isB = true := by
  unfold nfNot; split
  · rfl
  · split
    · assumption
    · rfl
  · rfl

theorem nfNot_eval (ρ : Env) (c : Tm) : (nfNot c).eval ρ = .b (!(c.B ρ)) := by
  unfold nfNot; split
  · simp [Tm.eval]
  · rename_i c'; split
    · rename_i h; rw [Tm.eval_of_isB h]; simp
    · simp [Tm.eval]
  · rfl

theorem beq_sub (x y : Word) : (x == y) = (x - y == 0) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; constructor <;> intro h <;> bv_omega
theorem beq_dec (x y : Word) : (x == y) = decide (x = y) := by
  rw [Bool.eq_iff_iff]; simp
theorem neg_beq (x : Word) : (-x == 0) = (x == 0) := by
  rw [Bool.eq_iff_iff]; simp

theorem eqz_isB (d : LinW) : (eqz d).isB = true := by
  unfold eqz; split
  · rfl
  · split
    · split <;> first | rfl | exact nfNot_isB _ | assumption
    · rfl
  · rfl

theorem bool64_ne_zero (b : Bool) : bool64 b = 0 ↔ b = false := by cases b <;> decide

theorem eqz_eval (ρ : Env) (d : LinW) : (eqz d).eval ρ = .b (d.eval ρ == 0) := by
  unfold eqz; split
  · rename_i h; simp [Tm.eval, LinW.eval, h, LinW.evalT, beq_dec]
  · rename_i k c h
    split
    · rename_i hc
      have hv : d.eval ρ = d.c + k * bool64 (c.B ρ) := by
        simp [LinW.eval, h, LinW.evalT]
      split
      all_goals rename_i h1 h2; simp at h1 h2
      · simp only [Tm.eval, hv]; cases c.B ρ <;> simp [bool64] <;> bv_omega
      · rw [nfNot_eval, hv]; cases hb : c.B ρ <;> simp [bool64] <;> bv_omega
      · rw [Tm.eval_of_isB hc, hv]; cases hb : c.B ρ <;> simp [bool64] <;> bv_omega
      · simp only [Tm.eval, hv]; cases hb : c.B ρ <;> simp [bool64] <;> bv_omega
    · simp [Tm.eval, evalBr, LinW.eval_toTm]
  · simp only
    split
    · simp [Tm.eval, evalBr, LinW.eval_toTm]; exact neg_beq _
    · simp [Tm.eval, evalBr, LinW.eval_toTm]

theorem ult_one (x : Word) : x.ult 1 = (x == 0) := by
  rw [Bool.eq_iff_iff]; simp [BitVec.ult]; constructor <;> intro h <;> bv_omega
theorem zero_ult (x : Word) : (0#64).ult x = !(x == 0#64) := by
  rw [Bool.eq_iff_iff]; simp [BitVec.ult]; constructor <;> intro h <;> bv_omega

theorem nfBr_isB (op : BrOp) (a b : Tm) : (nfBr op a b).isB = true := by
  unfold nfBr; split
  · rfl
  · split <;> (try split) <;> first | rfl | exact eqz_isB _ | exact nfNot_isB _

theorem nfBr_eval (ρ : Env) (op : BrOp) (a b : Tm) :
    (nfBr op a b).eval ρ = (Tm.br op a b).eval ρ := by
  unfold nfBr; split
  · simp [Tm.eval]
  · split
    · rw [eqz_eval]; simp only [Tm.eval, evalBr, LinW.eval_sub, lin_eval, ← beq_sub, Tm.eval_W]
    · rw [nfNot_eval, Tm.B, eqz_eval]
      simp [Tm.eval, evalBr, LinW.eval_sub, lin_eval, bne]; exact (beq_sub _ _).symm
    · rfl
    · rw [nfNot_eval]; simp [Tm.eval, evalBr]
    · split
      · simp [Tm.eval, evalBr, BitVec.ult]
      · rw [eqz_eval]; simp [Tm.eval, evalBr, lin_eval]; exact (ult_one _).symm
      · rw [nfNot_eval, Tm.B, eqz_eval]; simp [Tm.eval, evalBr, lin_eval]; rw [zero_ult]; simp
      · rfl
    · split
      · simp [Tm.eval, evalBr, BitVec.ult]
      · rw [nfNot_eval, Tm.B, eqz_eval]; simp [Tm.eval, evalBr, lin_eval]; exact (ult_one _).symm
      · rw [eqz_eval]; simp [Tm.eval, evalBr, lin_eval]; rw [zero_ult]; simp
      · rw [nfNot_eval]; simp [Tm.eval, evalBr]

/-! ## Words -/

theorem nfSh_isW (op : ShOp) (a : Tm) (n : Nat) : (nfSh op a n).isW = true := by
  unfold nfSh; split
  · rfl
  · split
    · exact nfLin_isW _
    · split
      · rename_i h; exact h.2
      · split <;> rfl
    · split
      · rename_i h; exact h.2
      · rfl
    · split
      · rename_i h; exact h.2
      · rfl
    · rfl

theorem nfSh_eval (ρ : Env) (op : ShOp) (a : Tm) (n : Nat) :
    (nfSh op a n).eval ρ = (Tm.sh op a n).eval ρ := by
  unfold nfSh; split
  · rfl
  · split
    · exact nfLin_eval rfl ρ
    · split
      · rename_i h; rw [Tm.eval_of_isW h.2, h.1]; simp [Tm.eval, evalSh]
      · split
        · simp only [Tm.eval, evalSh, Tm.eval_W, Tm.W_sh]
          congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_add]
        · rfl
    · split
      · rename_i h; rw [Tm.eval_of_isW h.2, h.1]; simp [Tm.eval, evalSh]
      · rfl
    · split
      · rename_i h; rw [Tm.eval_of_isW h.2, h.1]; simp [Tm.eval, evalSh, BitVec.rotateRight, BitVec.rotateRightAux]
      · rfl
    · rfl

theorem bool64_xor_one (b : Bool) : bool64 b ^^^ 1 = bool64 (!b) := by cases b <;> decide

theorem nfIte_eval (ρ : Env) (c a b : Tm) : (nfIte c a b).eval ρ = (Tm.ite c a b).eval ρ := by
  unfold nfIte; split
  · rfl
  · rfl
  · split
    · rename_i h; subst h; simp only [Tm.eval]; split <;> rfl
    · split
      · rename_i hw
        split
        · rename_i k hk
          have hd := LinW.const?_eval ρ hk
          simp only [LinW.eval_sub, lin_eval] at hd
          rw [nfLin_eval rfl]
          have ea := Tm.eval_of_isW hw.1 ρ
          have eb := Tm.eval_of_isW hw.2 ρ
          have key : ∀ cb : Bool, V.w (b.W ρ + k * bool64 cb) =
              (if cb = true then V.w (a.W ρ) else V.w (b.W ρ)) := by
            intro cb; cases cb
            · simp [bool64]
            · simp only [bool64, ite_true, V.w.injEq]; rw [← hd]; grind
          have e1 : (Tm.rop .add b (.rop .mul (.lit k) (.b2w c))).eval ρ =
              V.w (b.W ρ + k * bool64 (c.B ρ)) := rfl
          have e2 : (Tm.ite c a b).eval ρ = if c.B ρ = true then a.eval ρ else b.eval ρ := rfl
          rw [e1, e2, ea, eb]; exact key _
        · rfl
      · rfl

theorem minus_one : (-1 : Word) = BitVec.allOnes 64 := by decide

theorem and_srl_mask (m k u : Word) (n : Nat) (h : (m <<< n) &&& ~~~k = 0) :
    m &&& ((k &&& u) >>> n) = m &&& (u >>> n) := by
  ext i hi
  have hb := congrArg (fun z => z.getLsbD (i + n)) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft] at hb
  simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getLsbD_and]
  rw [show i + n - n = i by omega, BitVec.getLsbD_eq_getElem hi, Nat.add_comm i n] at hb
  cases hm : m[i] <;> cases hk : k.getLsbD (n + i) <;> simp_all

theorem andLitView_W {y u : Tm} {k : Word} (h : andLitView y = some (k, u)) (ρ : Env) :
    y.eval ρ = .w (k &&& u.W ρ) := by
  unfold andLitView at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; simp [Tm.eval, evalR, BitVec.and_comm]
theorem b2wView_eq {y c : Tm} (h : b2wView y = some c) : y = .b2w c := by
  unfold b2wView at h; split at h <;> simp_all
theorem addw0View_eq {y u : Tm} (h : addw0View y = some u) : y = .rwop .addw u (.lit 0) := by
  unfold addw0View at h; split at h <;> simp_all
theorem srliView_eq {y z : Tm} {n : Nat} (h : srliView y = some (z, n)) : y = .sh .srli z n := by
  unfold srliView at h; split at h <;> simp_all
theorem litView_eq {y : Tm} {k : Word} (h : litView y = some k) : y = .lit k := by
  unfold litView at h; split at h <;> simp_all

theorem low_mask_sext (m u : Word) (h : m &&& ~~~0xffffffff = 0) :
    m &&& evalRW .addw u 0 = m &&& u := by
  ext i hi
  have hb : (m &&& ~~~(0xffffffff : Word)).getLsbD i = (0 : Word).getLsbD i := by rw [h]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at hb
  simp only [BitVec.getElem_and]
  by_cases h32 : i < 32
  · simp [evalRW, w32, BitVec.getElem_signExtend, h32, BitVec.getLsbD_eq_getElem hi]
  · have e : (0xffffffff : Word).getLsbD i = false := by
      simp only [BitVec.getLsbD]; rw [show (0xffffffff : Word).toNat = 2 ^ 32 - 1 from rfl]
      rw [Nat.testBit_two_pow_sub_one]; simp; omega
    have : m[i] = false := by
      rw [e, BitVec.getLsbD_eq_getElem hi] at hb
      cases hmi : m[i]
      · rfl
      · rw [hmi] at hb; simp at hb; omega
    simp [this]

theorem maskT_eval (ρ : Env) (m : Word) (y d : Tm) (hd : d.eval ρ = .w (m &&& y.W ρ)) :
    (maskT m y d).eval ρ = .w (m &&& y.W ρ) := by
  have vw : ∀ x : Word, (V.w x).W = x := fun _ => rfl
  have yW : ∀ {k : Word} {u : Tm}, andLitView y = some (k, u) → y.W ρ = k &&& u.W ρ := by
    intro k u h; rw [Tm.W, andLitView_W h ρ]; rfl
  unfold maskT
  cases h1 : andLitView y with
  | some p =>
    obtain ⟨k, u⟩ := p
    simp only
    have e := yW h1
    by_cases hk : m &&& k = k
    · rw [if_pos hk, andLitView_W h1 ρ, e, ← BitVec.and_assoc, hk]
    · rw [if_neg hk]
      split
      · show V.w (m &&& k &&& u.W ρ) = V.w (m &&& y.W ρ)
        rw [e, BitVec.and_assoc]
      · exact hd
  | none =>
    simp only
    cases h2 : b2wView y with
    | some c =>
      simp only
      have ey := b2wView_eq h2
      split
      · rename_i hm1
        subst ey
        have e : (Tm.b2w c).eval ρ = .w (bool64 (c.eval ρ).B) := rfl
        rw [e]
        congr 1
        show bool64 (c.eval ρ).B = m &&& bool64 (c.eval ρ).B
        cases (c.eval ρ).B
        · show (0 : Word) = m &&& 0; simp
        · show (1 : Word) = m &&& 1; exact hm1.symm
      · exact hd
    | none =>
      simp only
      cases h3 : addw0View y with
      | some u =>
        simp only
        have ey := addw0View_eq h3
        split
        · rename_i hm
          subst ey
          simp only [Tm.eval, evalR, evalRW, Tm.W, vw]
          rw [Tm.eval_of_isW hm.2]
          congr 1
          exact (low_mask_sext m _ hm.1).symm
        · exact hd
      | none =>
        simp only
        cases h4 : srliView y with
        | some p =>
          obtain ⟨z, n⟩ := p
          simp only
          have ey := srliView_eq h4
          cases h5 : andLitView z with
          | some q =>
            obtain ⟨k, u⟩ := q
            simp only
            split
            · rename_i hm
              subst ey
              simp only [Tm.eval, evalR, evalSh, Tm.W, vw]
              rw [andLitView_W h5 ρ]
              simp only [vw]
              congr 1
              exact (and_srl_mask m k _ n hm).symm
            · exact hd
          | none => exact hd
        | none => exact hd

theorem andOrd_eval (ρ : Env) (x y : Tm) : (andOrd x y).eval ρ = .w (x.W ρ &&& y.W ρ) := by
  unfold andOrd
  by_cases h1 : x = y ∧ x.isW = true
  · rw [if_pos h1, Tm.eval_of_isW h1.2, ← h1.1, BitVec.and_self]
  rw [if_neg h1]; by_cases h2 : x = .lit 0 ∨ y = .lit 0
  · rw [if_pos h2]; rcases h2 with h | h <;> subst h <;> simp [Tm.eval]
  rw [if_neg h2]; by_cases h3 : x = .lit (-1) ∧ y.isW = true
  · rw [if_pos h3, Tm.eval_of_isW h3.2, h3.1]; simp only [Tm.W_lit, minus_one, BitVec.allOnes_and]
  rw [if_neg h3]; by_cases h4 : y = .lit (-1) ∧ x.isW = true
  · rw [if_pos h4, Tm.eval_of_isW h4.2, h4.1]; simp only [Tm.W_lit, minus_one, BitVec.and_allOnes]
  rw [if_neg h4]
  cases hx : litView x with
  | some m =>
    simp only
    rw [litView_eq hx] at *
    rw [maskT_eval ρ m y _ rfl]; rfl
  | none =>
    simp only
    cases hy : litView y with
    | some m =>
      simp only
      rw [litView_eq hy] at *
      rw [maskT_eval ρ m x _ (by simp [Tm.eval, evalR, BitVec.and_comm])]
      simp [BitVec.and_comm]
    | none => rfl

theorem orOrd_eval (ρ : Env) (x y : Tm) : (orOrd x y).eval ρ = .w (x.W ρ ||| y.W ρ) := by
  unfold orOrd
  by_cases h1 : x = y ∧ x.isW = true
  · rw [if_pos h1, Tm.eval_of_isW h1.2, ← h1.1, BitVec.or_self]
  rw [if_neg h1]; by_cases h2 : x = .lit 0 ∧ y.isW = true
  · rw [if_pos h2, Tm.eval_of_isW h2.2, h2.1]; simp
  rw [if_neg h2]; by_cases h3 : y = .lit 0 ∧ x.isW = true
  · rw [if_pos h3, Tm.eval_of_isW h3.2, h3.1]; simp
  rw [if_neg h3]; rfl

theorem xorOrd_eval (ρ : Env) (x y : Tm) : (xorOrd x y).eval ρ = .w (x.W ρ ^^^ y.W ρ) := by
  unfold xorOrd
  by_cases h1 : x = y
  · rw [if_pos h1, h1, BitVec.xor_self]; rfl
  rw [if_neg h1]; by_cases h2 : x = .lit 0 ∧ y.isW = true
  · rw [if_pos h2, Tm.eval_of_isW h2.2, h2.1]; simp
  rw [if_neg h2]; by_cases h3 : y = .lit 0 ∧ x.isW = true
  · rw [if_pos h3, Tm.eval_of_isW h3.2, h3.1]; simp
  rw [if_neg h3]
  have notv : ∀ v : Word, (-1 : Word) - v = (-1) ^^^ v := by
    intro v; rw [minus_one, BitVec.allOnes_xor]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_not, BitVec.toNat_sub]; simp; omega
  split
  · simp [Tm.eval, nfNot_eval]; exact (bool64_xor_one _).symm
  · simp [Tm.eval, nfNot_eval]; rw [BitVec.xor_comm]; exact (bool64_xor_one _).symm
  · rename_i m y' _ _
    split
    · rename_i h
      obtain ⟨rfl, hy⟩ := h
      rw [nfLin_eval rfl ρ]; simp only [Tm.eval, evalR, Tm.W, V.W_w]
      rw [Tm.eval_of_isW hy]; simp only [V.W_w]; rw [notv]
    · rfl
  · rename_i x' m _ _
    split
    · rename_i h
      obtain ⟨rfl, hx⟩ := h
      rw [nfLin_eval rfl ρ]; simp only [Tm.eval, evalR, Tm.W, V.W_w]
      rw [Tm.eval_of_isW hx]; simp only [V.W_w]; rw [notv, BitVec.xor_comm]
    · rfl
  · rfl

theorem order_cases {a b : Tm} {P : Tm → Tm → Prop} (h1 : P a b) (h2 : P b a) :
    P (order a b).1 (order a b).2 := by
  unfold order; split <;> assumption

theorem sw32_sext (x : Word) : (evalRW .addw x 0).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [evalRW, w32, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi]
  omega

theorem sw32_mask (x : Word) : (x &&& 0xffffffff#64).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [show BitVec.toNat (0xffffffff#64) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod]

theorem sw32_add (x y : Word) : (x + y).setWidth 32 = x.setWidth 32 + y.setWidth 32 :=
  BitVec.setWidth_add _ _ (by omega)
theorem sw32_mul (x y : Word) : (x * y).setWidth 32 = x.setWidth 32 * y.setWidth 32 :=
  BitVec.setWidth_mul _ _ (by omega)
theorem sw32_and (x y : Word) : (x &&& y).setWidth 32 = x.setWidth 32 &&& y.setWidth 32 := by
  ext i hi; simp [BitVec.getElem_setWidth, hi]

theorem strip32F_of_low (ρ : Env) (n : Nat)
    (hl : ∀ t, ((low32F n t).eval ρ).setWidth 32 = (t.W ρ).setWidth 32) (l : LinW) :
    ((strip32F n l).eval ρ).setWidth 32 = (l.eval ρ).setWidth 32 := by
  have key : ∀ ts : List (Word × Tm),
      ((ts.foldr (fun t acc => acc.add ((low32F n t.2).smul t.1)) (LinW.lit l.c)).eval ρ).setWidth 32 =
        (l.c + LinW.evalT ρ ts).setWidth 32 := by
    intro ts
    induction ts with
    | nil => simp [LinW.evalT]
    | cons t r ih =>
      rw [List.foldr_cons, LinW.eval_add, LinW.eval_smul, sw32_add, ih, sw32_mul, hl,
        ← sw32_mul, ← sw32_add, LinW.evalT]
      congr 1; grind
  unfold strip32F stripWith
  exact key l.ts

theorem low32F_eval (ρ : Env) : ∀ (n : Nat) (t : Tm),
    ((low32F n t).eval ρ).setWidth 32 = (t.W ρ).setWidth 32
  | n, t => by
    unfold low32F; split
    · rw [lin_eval]; simp only [Tm.W_rwop, Tm.W_lit]; exact (sw32_sext _).symm
    · rw [lin_eval]; simp only [Tm.W_rop, Tm.W_lit, evalR]; exact (sw32_mask _).symm
    · rw [lin_eval]; simp only [Tm.W_rop, Tm.W_lit, evalR]; rw [BitVec.and_comm]; exact (sw32_mask _).symm
    · rename_i m a b _ _
      have hs : ∀ l, ((stripWith (low32F m) l).eval ρ).setWidth 32 = (l.eval ρ).setWidth 32 :=
        strip32F_of_low ρ m (low32F_eval ρ m)
      have ha := hs (lin a)
      have hb := hs (lin b)
      rw [lin_eval, ← LinW.W_toTm] at ha hb
      have e : ∀ x y : Tm, (andOrd x y).W ρ = x.W ρ &&& y.W ρ := by
        intro x y; rw [Tm.W, andOrd_eval]; rfl
      have e2 : (andOrd (order (stripWith (low32F m) (lin a)).toTm (stripWith (low32F m) (lin b)).toTm).1
          (order (stripWith (low32F m) (lin a)).toTm (stripWith (low32F m) (lin b)).toTm).2).W ρ =
          (stripWith (low32F m) (lin a)).toTm.W ρ &&& (stripWith (low32F m) (lin b)).toTm.W ρ :=
        order_cases (P := fun x y => (andOrd x y).W ρ =
            (stripWith (low32F m) (lin a)).toTm.W ρ &&& (stripWith (low32F m) (lin b)).toTm.W ρ)
          (e _ _) (by rw [e, BitVec.and_comm])
      rw [LinW.eval_atom, e2]; simp only [Tm.W_rop, evalR, sw32_and, ha, hb]
    · simp
  termination_by n => n

theorem low32_eval (ρ : Env) (t : Tm) : ((low32 t).eval ρ).setWidth 32 = (t.W ρ).setWidth 32 :=
  low32F_eval ρ 2 t

theorem strip32_eval (ρ : Env) (l : LinW) : ((strip32 l).eval ρ).setWidth 32 = (l.eval ρ).setWidth 32 :=
  strip32F_of_low ρ 2 (low32F_eval ρ 2) l

theorem sw32_shift6 {y y' : Word} (h : y.setWidth 32 = y'.setWidth 32) : y.toNat % 64 = y'.toNat % 64 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  have e1 : y.toNat % 64 = y.toNat % 2 ^ 32 % 64 := by rw [Nat.mod_mod_of_dvd _ (by decide)]
  have e2 : y'.toNat % 64 = y'.toNat % 2 ^ 32 % 64 := by rw [Nat.mod_mod_of_dvd _ (by decide)]
  rw [e1, e2, this]

theorem sll_strip_eval (ρ : Env) (a b : Tm) :
    (let b' := (strip32 (lin b)).toTm
     match a with
     | .lit c => if c = 1 then Tm.rop .sll a b' else nfLin (.rop .mul (.lit c) (.rop .sll (.lit 1) b'))
     | a => .rop .sll a b').eval ρ = (Tm.rop .sll a b).eval ρ := by
  have hb : ((strip32 (lin b)).toTm.W ρ).toNat % 64 = (b.W ρ).toNat % 64 := by
    rw [LinW.W_toTm]; apply sw32_shift6; rw [strip32_eval, lin_eval]
  simp only
  split
  · rename_i c
    split
    · rename_i h; subst h
      simp only [Tm.eval, evalR, Tm.W, V.W_w] at hb ⊢
      rw [hb]
    · rw [nfLin_eval rfl ρ]
      simp only [Tm.eval, evalR, Tm.W, V.W_w] at hb ⊢
      rw [hb]; congr 1
      simp only [BitVec.shiftLeft_eq_mul_twoPow]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  · simp only [Tm.eval, evalR, Tm.W, V.W_w] at hb ⊢
    rw [hb]

theorem low_and (m x y : Word) (hm : m &&& ~~~0xffffffff = 0)
    (h : x.setWidth 32 = y.setWidth 32) : m &&& x = m &&& y := by
  rw [← low_mask_sext m x hm, ← low_mask_sext m y hm]
  have e : evalRW .addw x 0 = evalRW .addw y 0 := by simp [evalRW, w32, h]
  rw [e]

theorem maskLow_W (ρ : Env) (a b : Tm) :
    (maskLow a b).1.W ρ &&& (maskLow a b).2.W ρ = a.W ρ &&& b.W ρ := by
  have key : ∀ (m : Word) (y : Tm), m &&& ~~~0xffffffff = 0 →
      m &&& (strip32 (lin y)).toTm.W ρ = m &&& y.W ρ := by
    intro m y hm
    apply low_and m _ _ hm
    rw [LinW.W_toTm, strip32_eval, lin_eval]
  unfold maskLow
  split
  · split
    · rename_i h; exact key _ _ h.1
    · rfl
  · split
    · rename_i h
      exact (BitVec.and_comm _ _).trans ((key _ _ h.1).trans (BitVec.and_comm _ _))
    · rfl
  · rfl

theorem nfRop_eval (ρ : Env) (op : ROp) (a b : Tm) :
    (nfRop op a b).eval ρ = (Tm.rop op a b).eval ρ := by
  unfold nfRop; split
  · rfl
  · split
    all_goals first
      | exact nfLin_eval rfl ρ
      | skip
    · split
      · exact nfLin_eval rfl ρ
      · exact nfLin_eval rfl ρ
      · split
        · rw [LinW.eval_toTm, LinW.eval_mulL, lin_eval, lin_eval]; rfl
        · show Tm.eval ρ (.rop .mul (order a b).1 (order a b).2) = _
          exact order_cases (P := fun x y => (Tm.rop .mul x y).eval ρ = (Tm.rop .mul a b).eval ρ)
            rfl (by simp [Tm.eval, evalR, BitVec.mul_comm])
    · have hb : (nfBr .blt a b).B ρ = evalBr .blt (a.W ρ) (b.W ρ) := by rw [Tm.B, nfBr_eval]; rfl
      simp only [Tm.eval, evalR, Tm.eval_B, hb, evalBr, Tm.eval_W]
    · have hb : (nfBr .bltu a b).B ρ = evalBr .bltu (a.W ρ) (b.W ρ) := by rw [Tm.B, nfBr_eval]; rfl
      simp only [Tm.eval, evalR, Tm.eval_B, hb, evalBr, Tm.eval_W]
    · split
      · rw [nfSh_eval]; simp [Tm.eval, evalR, evalSh]
      · exact sll_strip_eval ρ a b
    · split
      · rw [nfSh_eval]; simp [Tm.eval, evalR, evalSh]
      · rfl
    · split
      · rw [nfSh_eval]; simp [Tm.eval, evalR, evalSh]
      · rfl
    · have hm := maskLow_W ρ a b
      exact order_cases (P := fun x y => (andOrd x y).eval ρ = (Tm.rop .and a b).eval ρ)
        (by rw [andOrd_eval, hm]; rfl)
        (by rw [andOrd_eval, BitVec.and_comm, hm]; rfl)
    · exact order_cases (P := fun x y => (orOrd x y).eval ρ = (Tm.rop .or a b).eval ρ)
        (by rw [orOrd_eval]; rfl) (by rw [orOrd_eval]; simp [Tm.eval, evalR, BitVec.or_comm])
    · exact order_cases (P := fun x y => (xorOrd x y).eval ρ = (Tm.rop .xor a b).eval ρ)
        (by rw [xorOrd_eval]; rfl) (by rw [xorOrd_eval]; simp [Tm.eval, evalR, BitVec.xor_comm])
    all_goals first
      | rfl
      | (split
         · rename_i h
           rw [nfIte_eval]
           have hb : (nfBr .blt a b).B ρ = evalBr .blt (a.W ρ) (b.W ρ) := by rw [Tm.B, nfBr_eval]; rfl
           have hu : (nfBr .bltu a b).B ρ = evalBr .bltu (a.W ρ) (b.W ρ) := by rw [Tm.B, nfBr_eval]; rfl
           simp only [Tm.eval, Tm.eval_B, hb, hu]
           rw [Tm.eval_of_isW h.1, Tm.eval_of_isW h.2]
           simp only [evalR, evalBr, V.W_w]
           exact (apply_ite V.w _ _ _).symm
         · rfl)

theorem addw_sext (x y : Word) : evalRW .addw x y = evalRW .addw (x + y) 0 := by
  simp [evalRW, w32, BitVec.setWidth_add]
theorem subw_sext (x y : Word) : evalRW .subw x y = evalRW .addw (x - y) 0 := by
  simp only [evalRW, w32]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_sub]; omega

theorem sext32T_eval (ρ : Env) {t : Tm} (ht : t.isW = true) :
    (sext32T t).eval ρ = .w (evalRW .addw (t.W ρ) 0) := by
  unfold sext32T; split
  · rfl
  · simp [Tm.eval]

theorem addw_low32 {x y : Word} (h : x.setWidth 32 = y.setWidth 32) :
    evalRW .addw x 0 = evalRW .addw y 0 := by
  simp [evalRW, w32, h]

theorem nfRw_eval (ρ : Env) (op : RWOp) (a b : Tm) :
    (nfRw op a b).eval ρ = (Tm.rwop op a b).eval ρ := by
  unfold nfRw; split
  · rfl
  · split
    · rw [sext32T_eval ρ (LinW.toTm_isW _), LinW.W_toTm,
        addw_low32 (strip32_eval ρ _), lin_eval]
      simp [Tm.eval, evalR]; exact (addw_sext _ _).symm
    · rw [sext32T_eval ρ (LinW.toTm_isW _), LinW.W_toTm,
        addw_low32 (strip32_eval ρ _), lin_eval]
      simp [Tm.eval, evalR]; exact (subw_sext _ _).symm
    · split
      · rename_i k _
        rw [sext32T_eval ρ (LinW.toTm_isW _), LinW.W_toTm,
          addw_low32 (strip32_eval ρ _), lin_eval]
        simp only [Tm.eval, Tm.W, evalR, evalRW, w32, V.W_w]
        rw [show (BitVec.setWidth 32 k).toNat % 32 = k.toNat % 32 by
          simp only [BitVec.toNat_setWidth]; exact Nat.mod_mod_of_dvd _ (by decide)]
        have hj : k.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
        generalize k.toNat % 32 = j at hj ⊢
        have tw : (BitVec.twoPow 64 j).setWidth 32 = BitVec.twoPow 32 j := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_twoPow]
          have : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hj
          rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt this]
        rw [sw32_mul, tw, BitVec.shiftLeft_eq_mul_twoPow]
        simp
      · have ha := strip32_eval ρ (lin a)
        have hb := strip32_eval ρ (lin b)
        rw [lin_eval, ← LinW.W_toTm] at ha hb
        simp only [Tm.eval, evalRW, w32, Tm.W] at ha hb ⊢
        rw [ha, hb]
    all_goals first
      | rfl
      | (have ha := strip32_eval ρ (lin a)
         have hb := strip32_eval ρ (lin b)
         rw [lin_eval, ← LinW.W_toTm] at ha hb
         simp only [Tm.eval, evalRW, w32, Tm.W] at ha hb ⊢
         rw [ha, hb])

theorem nfU_eval (ρ : Env) (op : UOp) (a : Tm) : (nfU op a).eval ρ = (Tm.uop op a).eval ρ := by
  unfold nfU; split <;> rfl
theorem nfShW_eval (ρ : Env) (op : ShWOp) (a : Tm) (n : Nat) :
    (nfShW op a n).eval ρ = (Tm.shw op a n).eval ρ := by
  unfold nfShW; split <;> rfl
theorem nfB2w_eval (ρ : Env) (c : Tm) : (nfB2w c).eval ρ = (Tm.b2w c).eval ρ := by
  unfold nfB2w; split <;> rfl

/-! ## Loads through stores -/

theorem readLE_of_bytes (m : Mem) : ∀ (n : Nat) (a : Word) (N : Nat),
    (∀ i < n, m (a + BitVec.ofNat 64 i) = BitVec.ofNat 8 (N / 256 ^ i)) → readLE m a n = N % 256 ^ n
  | 0, _, _, _ => by simp [readLE, Nat.mod_one]
  | n + 1, a, N, h => by
    simp only [readLE]
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.pow_zero, Nat.div_one] at h0
    rw [h0, readLE_of_bytes m n (a + 1) (N / 256)]
    · rw [BitVec.toNat_ofNat]; exact mod_pow_succ_256 N n
    · intro i hi
      have := h (i + 1) (by omega)
      have e : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e, this, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem readLE_writeLE_in (M : Mem) (b : Word) (V : Nat) {w k n : Nat} (hk : k + n ≤ w)
    (hw : w ≤ 8) :
    readLE (writeLE M b V w) (b + BitVec.ofNat 64 k) n = (V / 256 ^ k) % 256 ^ n := by
  apply readLE_of_bytes
  intro i hi
  rw [writeLE_apply _ _ _ (by omega)]
  have e : (b + BitVec.ofNat 64 k + BitVec.ofNat 64 i - b).toNat = k + i := by
    have : b + BitVec.ofNat 64 k + BitVec.ofNat 64 i - b = BitVec.ofNat 64 (k + i) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [this]; simp; omega
  rw [e, if_pos (by omega), Nat.pow_add, ← Nat.div_div_eq_div_mul]

theorem readLE_writeLE_out (M : Mem) (b a : Word) (V : Nat) {w n : Nat}
    (h : ∀ i < n, w ≤ (a + BitVec.ofNat 64 i - b).toNat) :
    readLE (writeLE M b V w) a n = readLE M a n :=
  readLE_congr fun i hi => writeLE_other _ _ _ _ _ (h i hi)

theorem loadVal_congr (op : LdOp) {M M' : Mem} {a : Word}
    (h : readLE M a op.width = readLE M' a op.width) : loadVal op M a = loadVal op M' a := by
  cases op <;> simp_all [loadVal, read8, read16, read32, read64, LdOp.width]

theorem shr_toNat (V : Word) (k : Nat) : (V >>> (8 * k)).toNat = V.toNat / 256 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- An unsigned load of `n` bytes, `k` bytes into a stored word: the shifted word, masked
    (one proof for `lbu`, `lhu`, `lwu`). -/
theorem uload_mask (V : Word) (k n : Nat) (m : Word) (hm : m.toNat = 2 ^ (8 * n) - 1) (hn : n ≤ 4) :
    BitVec.ofNat 64 ((V.toNat / 256 ^ k) % 256 ^ n) = (V >>> (8 * k)) &&& m := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, shr_toNat, BitVec.toNat_ofNat,
    show (256 : Nat) ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul]]
  have : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) this)

theorem extract_eval (ρ : Env) (op : LdOp) (k : Nat) {v : Tm} (hv : v.isW = true) {M : Mem}
    {a : Word} (hR : readLE M a op.width = ((v.W ρ).toNat / 256 ^ k) % 256 ^ op.width) :
    (extract op k v).eval ρ = .w (loadVal op M a) := by
  have hk : ((if k = 0 then v else nfSh .srli v (8 * k)).eval ρ) = .w (v.W ρ >>> (8 * k)) := by
    split
    · rename_i h; subst h; rw [Tm.eval_of_isW hv]; simp
    · rw [nfSh_eval]; rfl
  generalize hvk : (if k = 0 then v else nfSh .srli v (8 * k)) = vk at hk
  have hW : vk.W ρ = v.W ρ >>> (8 * k) := by rw [Tm.W, hk]; rfl
  have hn := shr_toNat (v.W ρ) k
  have hlt := (v.W ρ >>> (8 * k)).isLt
  unfold extract; rw [hvk]
  cases op <;> simp only [LdOp.width] at hR
  · -- lb
    simp only; rw [nfU_eval]; simp only [Tm.eval, evalU, loadVal, hR, Tm.eval_W, hW]
    congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, hn]
  · simp only; rw [nfU_eval]; simp only [Tm.eval, evalU, loadVal, hR, Tm.eval_W, hW]
    congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, hn]
  · simp only; rw [nfRw_eval]; simp only [Tm.eval, evalRW, w32, loadVal, hR, Tm.eval_W, hW, Tm.W_lit]
    congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, hn]
  · simp only; rw [hk, loadVal, read64, hR]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [hn]; omega
  · simp only; rw [nfRop_eval]; simp only [Tm.eval, evalR, loadVal, read8, hR, Tm.eval_W, hW, Tm.W_lit]
    rw [uload_mask _ k 1 (255 : Word) rfl (by decide)]; rfl
  · simp only; rw [nfRop_eval]; simp only [Tm.eval, evalR, loadVal, read16, hR, Tm.eval_W, hW, Tm.W_lit]
    rw [uload_mask _ k 2 (65535 : Word) rfl (by decide)]; rfl
  · simp only; rw [nfRop_eval]; simp only [Tm.eval, evalR, loadVal, read32, hR, Tm.eval_W, hW, Tm.W_lit]
    rw [uload_mask _ k 4 (4294967295 : Word) rfl (by decide)]; rfl

theorem resolve_eval (ρ : Env) (op : LdOp) : ∀ (m a : Tm),
    (resolve op m a).eval ρ = (Tm.ld op m a).eval ρ
  | .st w m b v, a => by
    unfold resolve
    split
    · rename_i k hk
      have hab : a.W ρ = b.W ρ + BitVec.ofNat 64 k.toNat := by
        have := LinW.const?_eval ρ hk; simp [lin_eval] at this; rw [BitVec.ofNat_toNat]; simp; bv_omega
      split
      · rename_i h
        rw [extract_eval ρ op k.toNat h.2.2 (M := (Tm.st w m b v).M ρ) (a := a.W ρ)]
        · rfl
        · rw [Tm.M_st, hab, readLE_writeLE_in _ _ _ h.1 h.2.1]
      · split
        · rename_i _ h
          rw [resolve_eval ρ op m a]
          simp only [Tm.eval, Tm.eval_M, Tm.eval_W, Tm.M_st]
          congr 1; apply loadVal_congr; refine (readLE_writeLE_out _ _ _ _ ?_).symm
          intro i hi; rw [hab]
          have : b.W ρ + BitVec.ofNat 64 k.toNat + BitVec.ofNat 64 i - b.W ρ =
            BitVec.ofNat 64 (k.toNat + i) := by apply BitVec.eq_of_toNat_eq; simp; omega
          rw [this]; simp; omega
        · rfl
    · rfl
  | .var _, _ | .hv _ _, _ | .lit _, _ | .rop .., _ | .rwop .., _ | .uop .., _ | .sh .., _
  | .shw .., _ | .ld .., _ | .b2w _, _ | .blit _, _ | .br .., _ | .bnot _, _ | .mvar _, _
  | .ite .., _ | .uf .., _ => by
    unfold resolve; rfl

theorem nf_eval (ρ : Env) (t : Tm) : (nf t).eval ρ = t.eval ρ := by
  unfold nf; split
  · exact nfRop_eval ..
  · exact nfRw_eval ..
  · exact nfU_eval ..
  · exact nfSh_eval ..
  · exact nfShW_eval ..
  · exact resolve_eval ..
  · exact nfB2w_eval ..
  · exact nfBr_eval ..
  · rw [nfNot_eval]; rfl
  · exact nfIte_eval ..
  · rfl

theorem norm_eval (ρ : Env) (t : Tm) : (norm t).eval ρ = t.eval ρ := by
  induction t <;> simp only [norm, nf_eval] <;> simp_all [Tm.eval, ← Tm.eval_W, ← Tm.eval_B, ← Tm.eval_M]

theorem norm_W (ρ : Env) (t : Tm) : (norm t).W ρ = t.W ρ := by rw [Tm.W, norm_eval]; rfl
theorem norm_B (ρ : Env) (t : Tm) : (norm t).B ρ = t.B ρ := by rw [Tm.B, norm_eval]; rfl
theorem norm_M (ρ : Env) (t : Tm) : (norm t).M ρ = t.M ρ := by rw [Tm.M, norm_eval]; rfl
theorem nf_W (ρ : Env) (t : Tm) : (nf t).W ρ = t.W ρ := by rw [Tm.W, nf_eval]; rfl
theorem nf_B (ρ : Env) (t : Tm) : (nf t).B ρ = t.B ρ := by rw [Tm.B, nf_eval]; rfl

end NoCompiler.Rel
