import NoCompiler.Armv7em.Check
import NoCompiler.Armv7em.ImageStep

/-
Soundness of the ARMv7E-M typed checker, Part 1:
modular 32-bit arithmetic, flags/condition soundness, runtime invariant `Holds`,
subtyping, edges, return check, memory permission & alignment, and stack-slot lemmas.
-/
namespace NoCompiler.Armv7em
open NoCompiler.Typed

/-! ## Arithmetic & modular congruence helpers -/

theorem ent_sound {hyps : List Constr} {goal : Constr} (h : ent hyps goal = true) (ι : Val)
    (hh : ∀ p ∈ hyps, p.holds ι) : goal.holds ι := by
  unfold ent at h
  cases goal with
  | tt => rfl
  | eq a b =>
    dsimp only at h
    split at h
    · rename_i hs; simp [Constr.holds, Constr.eval, IExpr.eval_of_same hs ι]
    · exact Query.decide_sound h ι hh
  | dvd c e =>
    dsimp only at h
    split at h
    · rename_i hs
      have he := IExpr.eval_of_same hs ι
      simp [Constr.holds, Constr.eval, he]
    · exact Query.decide_sound h ι hh
  | _ =>
    dsimp only at h
    split at h
    · rename_i hany
      obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.1 hany
      have : p = _ := eq_of_beq hpeq
      exact this ▸ hh p hp
    · exact Query.decide_sound h ι hh

theorem hasInt32_iff {ι : Val} {w : Word32} {e : IExpr} :
    HasInt32 ι w e ↔ (w.toNat : Int) = e.eval ι % 2 ^ 32 := by
  unfold HasInt32
  have hlt : (w.toNat : Int) < 2 ^ 32 := by exact_mod_cast w.isLt
  have hge : (0 : Int) ≤ w.toNat := Int.natCast_nonneg _
  rw [Int.emod_eq_of_lt hge hlt]

theorem hasInt32_of_eqMod32 {ι : Val} {w : Word32} {a b : IExpr}
    (h : HasInt32 ι w a) (heq : (eqMod32 a b).holds ι) : HasInt32 ι w b := by
  simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, decide_eq_true_eq] at heq
  unfold HasInt32 at h ⊢
  omega

theorem hasInt32_eq {ι : Val} {w₁ w₂ : Word32} {e : IExpr}
    (h1 : HasInt32 ι w₁ e) (h2 : HasInt32 ι w₂ e) : w₁ = w₂ := by
  rw [hasInt32_iff] at h1 h2
  have : w₁.toNat = w₂.toNat := by omega
  exact BitVec.eq_of_toNat_eq this

theorem hasInt32_toNat_eq {ι : Val} {w : Word32} {e : IExpr}
    (h : HasInt32 ι w e) (hlo : 0 ≤ e.eval ι) (hhi : e.eval ι < 2 ^ 32) :
    (w.toNat : Int) = e.eval ι := by
  rw [hasInt32_iff] at h
  rw [Int.emod_eq_of_lt hlo hhi] at h
  exact h

theorem hasInt32_lit (ι : Val) (w : Word32) :
    HasInt32 ι w (.lit (Int.ofNat w.toNat)) := by
  simp [HasInt32]

theorem hasInt32_add {ι : Val} {w₁ w₂ : Word32} {e₁ e₂ : IExpr}
    (h1 : HasInt32 ι w₁ e₁) (h2 : HasInt32 ι w₂ e₂) :
    HasInt32 ι (w₁ + w₂) (e₁.add e₂) := by
  unfold HasInt32 at h1 h2 ⊢
  simp only [BitVec.toNat_add, IExpr.eval_add]
  omega

theorem hasInt32_sub {ι : Val} {w₁ w₂ : Word32} {e₁ e₂ : IExpr}
    (h1 : HasInt32 ι w₁ e₁) (h2 : HasInt32 ι w₂ e₂) :
    HasInt32 ι (w₁ - w₂) (e₁.sub e₂) := by
  unfold HasInt32 at h1 h2 ⊢
  simp only [BitVec.toNat_sub, IExpr.eval_sub]
  have hw1 : w₁.toNat < 2 ^ 32 := w₁.isLt
  have hw2 : w₂.toNat < 2 ^ 32 := w₂.isLt
  omega

theorem hasInt32_add_int {ι : Val} {w : Word32} {e : IExpr} (k : Int)
    (h : HasInt32 ι w e) : HasInt32 ι (w + BitVec.ofInt 32 k) (e.add (.lit k)) := by
  have hk : HasInt32 ι (BitVec.ofInt 32 k) (.lit k) := by
    unfold HasInt32
    simp only [IExpr.eval_lit, BitVec.toNat_ofInt]
    have : ((k % (2 ^ 32 : Int)).toNat : Int) = k % (2 ^ 32 : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    omega
  exact hasInt32_add h hk

theorem hasInt32_lsl {ι : Val} {w : Word32} {e : IExpr} (amt : Nat) (hlt : amt < 32)
    (h : HasInt32 ι w e) :
    HasInt32 ι (w <<< amt) (e.smul (Int.ofNat (2 ^ amt))) := by
  unfold HasInt32 at h ⊢
  have hmul : ((w.toNat : Int) * (2 ^ amt : Int)) % 2 ^ 32 = (e.eval ι * (2 ^ amt : Int)) % 2 ^ 32 := by
    rw [Int.mul_emod, h, ← Int.mul_emod]
  have hcast : ((w.toNat * 2 ^ amt % 2 ^ 32 : Nat) : Int) % 2 ^ 32 =
      ((w.toNat : Int) * (2 ^ amt : Int)) % 2 ^ 32 := by
    rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]
    exact Int.emod_emod _ _
  have hmul_comm : ((2 ^ amt : Int) * e.eval ι) = e.eval ι * (2 ^ amt : Int) := Int.mul_comm _ _
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, IExpr.eval_smul]
  rw [show (Int.ofNat (2 ^ amt)) = (2 ^ amt : Int) from rfl, hmul_comm, ← hmul]
  exact hcast

theorem hasInt32_of_toNat {ι : Val} {w : Word32} {x : Var} (h : ι x = Int.ofNat w.toNat) :
    HasInt32 ι w (.var x) := by
  simp [HasInt32, h]

theorem evalShiftExpr_sound {ι : Val} {w : Word32} {e e' : IExpr} {sh : ShiftType} {amt : Nat}
    {cin : Bool} (hw : HasInt32 ι w e) (h : Fn.evalShiftExpr e sh amt = some e') :
    HasInt32 ι (shiftC w sh amt cin).1 e' := by
  unfold Fn.evalShiftExpr at h
  cases sh with
  | lsl =>
    dsimp only at h
    split at h
    · rename_i hlt; cases h
      by_cases hz : amt = 0
      · subst hz; simpa [shiftC, HasInt32] using hw
      · have hne : (amt == 0) = false := beq_false_of_ne hz
        simp only [shiftC, hne, Bool.false_eq_true, ↓reduceIte, hlt]
        exact hasInt32_lsl amt hlt hw
    · rename_i hge; cases h
      have hne : (amt == 0) = false := by
        have : amt ≠ 0 := by omega
        exact beq_false_of_ne this
      have hnotlt : ¬ (amt < 32) := hge
      simp only [shiftC, hne, Bool.false_eq_true, ↓reduceIte, hnotlt]
      split <;> simp [HasInt32]
  | lsr | asr | ror =>
    dsimp only at h
    split at h
    · rename_i hz; cases h
      simp only [shiftC, hz, ↓reduceIte]
      exact hw
    · cases h

/-! ## Flags soundness -/

def FlagsHold (fl : Flags32) (s : State) (ι : Val) : Prop :=
  ∃ va vb : Word32, HasInt32 ι va fl.a ∧ HasInt32 ι vb fl.b ∧
    let r := if fl.sub then addWithCarry va (~~~vb) true else addWithCarry va vb false
    s.flagN = r.1.msb ∧ s.flagZ = (r.1 == 0#32) ∧ s.flagC = r.2.1 ∧ s.flagV = r.2.2

private theorem condHolds_xor1 (c : Cond) (hc : c.toNat < 14) (n z cv v : Bool) :
    condHolds (c ^^^ 1#4) n z cv v = !condHolds c n z cv v := by
  revert c hc n z cv v; decide

theorem condFact_sound {H : List Constr} {fl : Flags32} {cond : Cond} {taken : Bool}
    {φ : Constr} {s : State} {ι : Val}
    (hH : ∀ p ∈ H, p.holds ι)
    (hfl : FlagsHold fl s ι)
    (hcf : Fn.condFact H fl cond taken = some φ)
    (hc : condHolds cond s.flagN s.flagZ s.flagC s.flagV = taken) :
    φ.holds ι := by
  obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := hfl
  unfold Fn.condFact at hcf
  cases hsub : fl.sub with
  | false => simp [hsub] at hcf
  | true =>
    simp only [hsub, ↓reduceIte] at hcf hN hZ hC hV
    have hres : (addWithCarry va (~~~vb) true).1 = va - vb := by
      unfold addWithCarry
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not, ↓reduceIte]
      have ha := va.isLt; have hb := vb.isLt
      omega
    have hcout : (addWithCarry va (~~~vb) true).2.1 = decide (vb.toNat ≤ va.toNat) := by
      unfold addWithCarry
      simp only [BitVec.toNat_not]
      have ha := va.isLt; have hb := vb.isLt
      by_cases hle : vb.toNat ≤ va.toNat <;> simp [hle] <;> omega
    have hZeq : s.flagZ = decide (va = vb) := by
      rw [hZ, hres]
      by_cases heq : va = vb
      · subst heq; simp
      · have hne : va - vb ≠ 0#32 := by intro h; apply heq; bv_omega
        simp [heq, hne]
    have hCeq : s.flagC = decide (vb.toNat ≤ va.toNat) := by rw [hC, hcout]
    have hU : ∀ (ha : (ent H (.le (.lit 0) fl.a) && ent H (.lt fl.a (.lit (2 ^ 32)))) = true),
        (va.toNat : Int) = fl.a.eval ι := fun ha => by
      simp only [Bool.and_eq_true] at ha
      have h1 := ent_sound ha.1 ι hH
      have h2 := ent_sound ha.2 ι hH
      simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
        decide_eq_true_eq] at h1 h2
      exact hasInt32_toNat_eq hva h1 (by omega)
    have hUb : ∀ (hb : (ent H (.le (.lit 0) fl.b) && ent H (.lt fl.b (.lit (2 ^ 32)))) = true),
        (vb.toNat : Int) = fl.b.eval ι := fun hb => by
      simp only [Bool.and_eq_true] at hb
      have h1 := ent_sound hb.1 ι hH
      have h2 := ent_sound hb.2 ι hH
      simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
        decide_eq_true_eq] at h1 h2
      exact hasInt32_toNat_eq hvb h1 (by omega)
    have hcondC : ∀ (hvalid : (if taken = true then cond else cond ^^^ 1#4).toNat < 14),
        condHolds (if taken = true then cond else cond ^^^ 1#4) s.flagN s.flagZ s.flagC s.flagV = true := by
      intro hvalid
      cases taken
      · simp only [Bool.false_eq_true, ↓reduceIte] at hvalid ⊢
        have hlt14 : cond.toNat < 14 :=
          (show ∀ c : Cond, (c ^^^ 1#4).toNat < 14 → c.toNat < 14 by decide) cond hvalid
        rw [condHolds_xor1 cond hlt14, hc]; rfl
      · simpa using hc
    generalize hcdef : (if taken = true then cond else cond ^^^ 1#4) = c at hcf hcondC
    cases hcn : c.toNat with
    | zero =>
      rw [hcn] at hcf
      have hcc := hcondC (by omega)
      have hz : s.flagZ = true := by simpa [condHolds, hcn] using hcc
      have heq : va = vb := by rw [hZeq] at hz; exact of_decide_eq_true hz
      cases hcf
      split
      · rename_i hu
        rw [Bool.and_eq_true] at hu
        have ea := hU hu.1; have eb := hUb hu.2
        have hnat : va.toNat = vb.toNat := congrArg BitVec.toNat heq
        simp [Constr.holds, Constr.eval]; omega
      · rw [hasInt32_iff] at hva hvb
        have hnat : va.toNat = vb.toNat := congrArg BitVec.toNat heq
        simp [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub]; omega
    | succ n =>
      match n, hcn with
      | 0, hcn =>
        rw [hcn] at hcf
        have hcc := hcondC (by omega)
        have hz : s.flagZ = false := by
          have : (!s.flagZ) = true := by simpa [condHolds, hcn] using hcc
          simpa using this
        have hne : va ≠ vb := by rw [hZeq] at hz; exact of_decide_eq_false hz
        cases hcf
        split
        · rename_i hu
          rw [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp only [Constr.holds, Constr.eval, Bool.not_eq_true', decide_eq_false_iff_not]
          intro heq; apply hne; apply BitVec.eq_of_toNat_eq; omega
        · rw [hasInt32_iff] at hva hvb
          simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, Bool.not_eq_true',
            decide_eq_false_iff_not]
          intro hmod; apply hne; apply BitVec.eq_of_toNat_eq; omega
      | 1, hcn =>
        simp only [hcn] at hcf
        have hcc := hcondC (by omega)
        have hcT : s.flagC = true := by simpa [condHolds, hcn] using hcc
        have hle : vb.toNat ≤ va.toNat := by rw [hCeq] at hcT; exact of_decide_eq_true hcT
        split at hcf
        · rename_i hu; cases hcf
          rw [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval]; omega
        · cases hcf
      | 2, hcn =>
        simp only [hcn] at hcf
        have hcc := hcondC (by omega)
        have hcF : s.flagC = false := by
          have : (!s.flagC) = true := by simpa [condHolds, hcn] using hcc
          simpa using this
        have hlt : va.toNat < vb.toNat := by
          rw [hCeq] at hcF; have := of_decide_eq_false hcF; omega
        split at hcf
        · rename_i hu; cases hcf
          rw [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval, Constr.lt]; omega
        · cases hcf
      | 7, hcn =>
        simp only [hcn] at hcf
        have hcc := hcondC (by omega)
        have hcz : s.flagC = true ∧ s.flagZ = false := by
          have : (s.flagC && !s.flagZ) = true := by simpa [condHolds, hcn] using hcc
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this; exact this
        have hle : vb.toNat ≤ va.toNat := by rw [hCeq] at hcz; exact of_decide_eq_true hcz.1
        have hne : va ≠ vb := by rw [hZeq] at hcz; exact of_decide_eq_false hcz.2
        have hlt : vb.toNat < va.toNat := by
          have : va.toNat ≠ vb.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        split at hcf
        · rename_i hu; cases hcf
          rw [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval, Constr.lt]; omega
        · cases hcf
      | 8, hcn =>
        simp only [hcn] at hcf
        have hcc := hcondC (by omega)
        have hcz : s.flagC = false ∨ s.flagZ = true := by
          have : (!s.flagC || s.flagZ) = true := by simpa [condHolds, hcn] using hcc
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at this; exact this
        have hle : va.toNat ≤ vb.toNat := by
          rcases hcz with hcF | hzT
          · rw [hCeq] at hcF; have := of_decide_eq_false hcF; omega
          · rw [hZeq] at hzT; have := of_decide_eq_true hzT; subst this; omega
        split at hcf
        · rename_i hu; cases hcf
          rw [Bool.and_eq_true] at hu
          have ea := hU hu.1; have eb := hUb hu.2
          simp [Constr.holds, Constr.eval]; omega
        · cases hcf
      | 3, hcn | 4, hcn | 5, hcn | 6, hcn | 9, hcn | 10, hcn | 11, hcn | 12, hcn | 13, hcn | 14, hcn | _ + 15, hcn =>
        simp only [hcn] at hcf; cases hcf

/-! ## Runtime invariant (`Holds`) and structural unpacking -/

structure Env32 where
  T : TokEnv32
  ιp : Val
  F : TokFp32
  s0 : State

def entryVal (f : Fn) (ιp : Val) (s0 : State) : Val := fun x =>
  match f.regVar.find? (fun p => p.2 == x) with
  | some p => Int.ofNat (s0.reg p.1).toNat
  | none => ιp x

structure Holds (f : Fn) (E : Env32) (S : Ty) (s : State) (ι : Val) : Prop where
  live : s.halted = false
  it : s.itState = S.it
  prot : ∀ x ∈ f.protectedVars, ι x = entryVal f E.ιp E.s0 x
  regs : ∀ p ∈ S.regs, HasInt32 ι (s.reg p.1) p.2
  facts : ∀ p ∈ S.facts, p.holds ι
  flags : ∀ fl, S.flags = some fl → FlagsHold fl s ι
  slots4 : ∀ p ∈ S.slots4,
    -(Int.ofNat f.sig.stack) ≤ p.1 ∧ p.1 + 4 ≤ 0 ∧ p.1 % 4 = 0 ∧
    HasInt32 ι (read32 s.mem (E.s0.reg Reg4.sp + BitVec.ofInt 32 p.1)) p.2
  frame : Frame ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0) E.s0.mem s.mem

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons p t ih =>
    unfold List.lookup at h
    cases heq : (k == p.1) with
    | true =>
      rw [heq] at h; cases h
      have : k = p.1 := eq_of_beq heq
      cases p; simp only at this; subst this; exact List.mem_cons_self ..
    | false =>
      rw [heq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem find_regVar_unique {l : List (Reg4 × Var)} (hnd : (l.map (·.2)).Nodup)
    {r : Reg4} {v : Var} (hm : (r, v) ∈ l) :
    l.find? (fun p => p.2 == v) = some (r, v) := by
  induction l with
  | nil => cases hm
  | cons p t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hm with rfl | ht
    · simp [List.find?]
    · have hne : (p.2 == v) = false := by
        cases h : (p.2 == v)
        · rfl
        · have heq : p.2 = v := eq_of_beq h
          exact absurd (heq ▸ List.mem_map.2 ⟨(r, v), ht, rfl⟩) hnd.1
      simp only [List.find?, hne]
      exact ih hnd.2 ht

theorem entryVal_reg {f : Fn} (hnd : (f.regVar.map (·.2)).Nodup) (ιp : Val) (s0 : State)
    {r : Reg4} {v : Var} (hm : (r, v) ∈ f.regVar) :
    entryVal f ιp s0 v = Int.ofNat (s0.reg r).toNat := by
  unfold entryVal
  rw [find_regVar_unique hnd hm]

theorem entryVal_param {f : Fn} (hdisj : ∀ v ∈ f.regVar.map (·.2), v ∉ f.sig.params)
    (ιp : Val) (s0 : State) {y : Var} (hy : y ∈ f.sig.params) :
    entryVal f ιp s0 y = ιp y := by
  unfold entryVal
  cases hf : f.regVar.find? (fun p => p.2 == y) with
  | none => rfl
  | some p =>
    have hm := List.mem_of_find?_eq_some hf
    have heq : p.2 = y := by simpa using List.find?_some hf
    exact absurd (heq ▸ hy) (hdisj p.2 (List.mem_map.2 ⟨p, hm, rfl⟩))

theorem IExpr.eval_congr_vars (e : IExpr) {ι₁ ι₂ : Val} (h : ∀ x ∈ e.vars, ι₁ x = ι₂ x) :
    e.eval ι₁ = e.eval ι₂ := by
  unfold IExpr.eval
  congr 1
  have go : ∀ ts : List (Int × Var), (∀ x ∈ ts.map (·.2), ι₁ x = ι₂ x) →
      (ts.map fun t => t.1 * ι₁ t.2).sum = (ts.map fun t => t.1 * ι₂ t.2).sum := by
    intro ts
    induction ts with
    | nil => intro _; rfl
    | cons t r ih =>
      intro hts
      simp only [List.map_cons, List.sum_cons]
      have h1 : ι₁ t.2 = ι₂ t.2 := hts t.2 (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
      rw [h1, h2]
  exact go e.terms h

theorem Constr.eval_congr_vars (p : Constr) {ι₁ ι₂ : Val} (h : ∀ x ∈ p.vars, ι₁ x = ι₂ x) :
    p.eval ι₁ = p.eval ι₂ := by
  induction p with
  | tt | ff => rfl
  | le a b | eq a b =>
    simp only [Constr.vars, List.mem_append] at h
    simp only [Constr.eval,
      IExpr.eval_congr_vars a (fun x hx => h x (.inl hx)),
      IExpr.eval_congr_vars b (fun x hx => h x (.inr hx))]
  | dvd c e =>
    simp only [Constr.eval, IExpr.eval_congr_vars e h]
  | and p q ihp ihq | or p q ihp ihq =>
    simp only [Constr.vars, List.mem_append] at h
    simp only [Constr.eval, ihp (fun x hx => h x (.inl hx)), ihq (fun x hx => h x (.inr hx))]
  | not p ih =>
    simp only [Constr.eval, ih h]

structure SigFacts (σ : Typed.Sig) : Prop where
  notPartial : σ.isPartial = false
  noTake : σ.take = []
  noGive : σ.give = []
  borrowOk : ∀ b ∈ σ.borrow, b.outFields = [] ∧
    ∃ bc, b.cap.kind = .bytes bc ∧ bc.fields = [] ∧ bc.heap = false ∧ b.cap.guard = .tt
  inRegsLt : ∀ p ∈ σ.inRegs, p.1.val < 14
  outRegsLt : ∀ p ∈ σ.outRegs, p.1.val < 15
  outRegsVars : ∀ p ∈ σ.outRegs, ∀ v ∈ p.2.vars, v ∈ σ.params ∨ v ∈ σ.outVars
  postVars : ∀ v ∈ σ.post.vars, v ∈ σ.params ∨ v ∈ σ.outVars
  inRegsVars : ∀ p ∈ σ.inRegs, ∀ v ∈ p.2.vars, v ∈ σ.params
  preVars : ∀ v ∈ σ.pre.vars, v ∈ σ.params
  borrowVars : ∀ b ∈ σ.borrow, ∀ v ∈ capVars b.cap, v ∈ σ.params

theorem sigOk_spec {σ : Typed.Sig} (h : Fn.sigOk σ = true) : SigFacts σ := by
  unfold Fn.sigOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnp, ht⟩, hg⟩, hb⟩, hir⟩, hor⟩, horv⟩, hpv⟩, hirv⟩, hprv⟩, hbv⟩ := h
  refine ⟨hnp, ht, hg, ?_, hir, hor, horv, hpv, hirv, hprv, hbv⟩
  intro b hbm
  obtain ⟨hof, hkind⟩ := hb b hbm
  cases hk : b.cap.kind with
  | token _ => rw [hk] at hkind; cases hkind
  | bytes bc =>
    rw [hk] at hkind
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true', beq_iff_eq] at hkind
    exact ⟨hof, bc, rfl, hkind.1.1, hkind.1.2, hkind.2⟩

structure StructFacts (f : Fn) : Prop where
  sigF : SigFacts f.sig
  entryEven : f.entry.getLsbD 0 = false
  offsetsLen : f.offsets.length ≥ 2
  offsetsHead : f.offsets.head? = some 0
  offsetsOk : Fn.offsetsOk f.offsets = true
  noWrap : f.entry.toNat + f.byteSize < 0xF0000000
  hasRegs : ∀ r ∈ Reg4.lr :: preservedRegs, (f.regVar.lookup r).isSome = true
  noPc : ∀ p ∈ f.regVar, p.1 ≠ Reg4.pc
  tysNoPc : ∀ p ∈ f.types, ∀ q ∈ p.2.regs, q.1 ≠ Reg4.pc
  regVarNodup : (f.regVar.map (·.2)).Nodup
  paramsNodup : f.sig.params.Nodup
  regVarDisj : ∀ v ∈ f.regVar.map (·.2), v ∉ f.sig.params ∧ v < f.fresh
  paramsFresh : ∀ v ∈ f.sig.params, v < f.fresh
  outVarsOk : ∀ v ∈ f.sig.outVars, v ∉ f.protectedVars ∧ v < f.fresh
  loopsOk : ∀ L ∈ f.loops, L.head ≤ L.last ∧ L.last < f.size ∧
    (∀ v ∈ L.vars, v < f.fresh) ∧ (∀ v ∈ L.meas.vars, v < f.fresh)
  loopsOrd : Fn.loopsOrdered f.loops = true
  calleesOk : ∀ p ∈ f.callees, p.1.getLsbD 0 = false ∧ p.1.toNat < 0xF0000000 ∧
    SigFacts p.2 ∧ p.2.params.Nodup ∧ p.2.outVars.Nodup ∧
    ∀ v ∈ p.2.outVars, v ∉ p.2.params
  itWf : f.itTypesWf = true

theorem structOk_spec {f : Fn} (h : f.structOk = true) : StructFacts f := by
  unfold Fn.structOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, he⟩, hlen⟩, hhd⟩, hoff⟩, hnw⟩, hregs⟩, hnpc⟩, htys⟩, hnd⟩, hpnd⟩, hrvd⟩,
    hpf⟩, hov⟩, hlok⟩, hlo⟩, hcok⟩, hitwf⟩ := h
  refine ⟨sigOk_spec hs, he, hlen, eq_of_beq hhd, hoff, hnw, hregs, hnpc, htys, hnd, hpnd,
    fun v hv => ⟨(hrvd v hv).1, (hrvd v hv).2⟩, hpf,
    fun v hv => ⟨(hov v hv).1, (hov v hv).2⟩,
    fun L hL => ⟨(hlok L hL).1.1.1, (hlok L hL).1.1.2, (hlok L hL).1.2, (hlok L hL).2⟩,
    hlo, fun p hp =>
      ⟨(hcok p hp).1.1.1.1.1, (hcok p hp).1.1.1.1.2, sigOk_spec (hcok p hp).1.1.1.2,
       (hcok p hp).1.1.2, (hcok p hp).1.2, (hcok p hp).2⟩, hitwf⟩

theorem offsetsOk_mono : ∀ (l : List Nat) (k : Nat),
    Fn.offsetsOk l = true → k < l.length - 1 → l.getD k 0 < l.getD (l.length - 1) 0
  | [], _, h, _ => by cases h
  | [_], _, _, hk => by simp at hk
  | a :: b :: rest, 0, h, _ => by
    unfold Fn.offsetsOk at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have hab : a < b := by rcases h.1 with rfl | rfl <;> omega
    cases rest with
    | nil => simpa using hab
    | cons c cs =>
      have ih := offsetsOk_mono (b :: c :: cs) 0 h.2 (by simp)
      simp only [List.getD_eq_getElem?_getD, List.length_cons] at ih ⊢
      have : (a :: b :: c :: cs)[(c :: cs).length + 1]? = (b :: c :: cs)[(c :: cs).length]? := rfl
      simpa [this] using Nat.lt_trans hab ih
  | a :: b :: rest, k + 1, h, hk => by
    unfold Fn.offsetsOk at h
    simp only [Bool.and_eq_true] at h
    have ih := offsetsOk_mono (b :: rest) k h.2 (by simp at hk ⊢; omega)
    simpa [List.getD_eq_getElem?_getD] using ih

theorem pcOf_mem {f : Fn} (sf : StructFacts f) {k : Nat} (hk : k < f.size) :
    Dom32.mem [(f.entry, f.byteSize)] (f.pcOf k) := by
  have hlt : f.offOf k < f.byteSize := offsetsOk_mono f.offsets k sf.offsetsOk hk
  have hnw := sf.noWrap
  have hsub : f.pcOf k - f.entry = BitVec.ofNat 32 (f.offOf k) := by
    unfold Fn.pcOf; bv_omega
  simp only [Dom32.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq, hsub,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hlt

theorem loopsOrdered_pairwise : ∀ (ls : List Typed.Loop),
    Fn.loopsOrdered ls = true →
    (ls.map fun L => ({ head := L.head, last := L.last, meas := fun ι => L.meas.eval ι } : Core.Span Val)).Pairwise Core.Span.Before
  | [], _ => .nil
  | L :: rest, h => by
    unfold Fn.loopsOrdered at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine .cons ?_ (loopsOrdered_pairwise rest h.2)
    intro K hK
    obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hK
    exact h.1 L' hL'

theorem baseFacts_hold {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    (sf : StructFacts f) (he : Entry D f.entry s0_alias)
    (heq : s0_alias = E.s0)
    (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0) (h : Holds f E S s ι) :
    ∀ p ∈ f.hypsOf S, p.holds ι := by
  subst heq
  intro p hp
  rcases List.mem_append.1 hp with hf | hb
  · exact h.facts p hf
  · unfold Fn.baseFacts at hb
    rcases List.mem_append.1 hb with hsp_lr | hcap
    · rcases List.mem_append.1 hsp_lr with hsp | hlr
      · cases hspv : f.spVar with
        | none => simp [Fn.spExpr, hspv] at hsp
        | some v =>
          have hm : (Reg4.sp, v) ∈ f.regVar := lookup_mem hspv
          have hv : ι v = Int.ofNat (E.s0.reg Reg4.sp).toNat := by
            rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
            exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
          simp only [Fn.spExpr, hspv, Option.map_some, List.mem_cons, List.not_mem_nil, or_false] at hsp
          rcases hsp with rfl | rfl | rfl
          · have hst := hpre.2.2.2.2.2
            simp [Constr.holds, Constr.eval, hv]; omega
          · have hlt := (E.s0.reg Reg4.sp).isLt
            simp [Constr.holds, Constr.eval, Constr.lt, hv]; omega
          · have hal := he.spAligned
            unfold aligned32 at hal
            simp [Constr.holds, Constr.eval, hv]; omega
      · cases hlrv : f.lrVar with
        | none => simp [Fn.lrExpr, hlrv] at hlr
        | some v =>
          have hm : (Reg4.lr, v) ∈ f.regVar := lookup_mem hlrv
          have hv : ι v = Int.ofNat (E.s0.reg Reg4.lr).toNat := by
            rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
            exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
          simp only [Fn.lrExpr, hlrv, Option.map_some, List.mem_cons, List.not_mem_nil, or_false] at hlr
          rcases hlr with rfl | rfl
          · simp [Constr.holds, Constr.eval, hv]
          · have hlt := (E.s0.reg Reg4.lr).isLt
            simp [Constr.holds, Constr.eval, Constr.lt, hv]; omega
    · unfold Fn.capFacts at hcap
      obtain ⟨b, hbm, hbp⟩ := List.mem_flatMap.1 hcap
      obtain ⟨_, bc, hkind, _, _, hguard⟩ := sf.sigF.borrowOk b hbm
      rw [hkind] at hbp
      simp only [hguard, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hbp
      have hvalid := hpre.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
      unfold capValid32 at hvalid
      rw [hkind, hguard] at hvalid
      obtain ⟨hb0, hl0, hsum, _, _⟩ := hvalid rfl
      have hιp : ∀ x ∈ f.sig.params, ι x = E.ιp x := fun x hx => by
        rw [h.prot x (List.mem_append_left _ hx)]
        exact entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx
      have hvars := sf.sigF.borrowVars b hbm
      have hbe : bc.base.eval ι = bc.base.eval E.ιp :=
        IExpr.eval_congr_vars bc.base fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
      have hle : bc.len.eval ι = bc.len.eval E.ιp :=
        IExpr.eval_congr_vars bc.len fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
      rcases hbp with rfl | rfl | rfl
      · simp [Constr.holds, Constr.eval, hbe]; omega
      · simp [Constr.holds, Constr.eval, hle]; omega
      · simp [Constr.holds, Constr.eval, hbe, hle]; omega

/-! ## Subtyping, entry, and return soundness -/

theorem sub_sound {f : Fn} {E : Env32} {S S' : Ty} {θ : Subst} {s : State} {ι : Val} {D : Dom32}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (hsub : f.sub S S' θ = true) :
    Holds f E S' s (IExpr.upd ι θ) := by
  have hH := baseFacts_hold sf he rfl hpre h
  unfold Fn.sub at hsub
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hsub
  obtain ⟨⟨⟨⟨⟨hprot, hit⟩, hregs⟩, hslots⟩, hfl⟩, hfacts⟩ := hsub
  have hupd_prot : ∀ x ∈ f.protectedVars, IExpr.upd ι θ x = entryVal f E.ιp E.s0 x := by
    intro x hx
    unfold IExpr.upd
    cases hl : θ.lookup x with
    | none => exact h.prot x hx
    | some e =>
      have hm := lookup_mem hl
      have hnp := hprot (x, e) hm
      simp only [decide_eq_true_eq] at hnp
      exact absurd hx hnp
  refine ⟨h.live, h.it.trans hit, hupd_prot, ?_, ?_, ?_, ?_, h.frame⟩
  · intro ⟨r, e'⟩ hm
    have hr := hregs (r, e') hm
    cases hlook : S.reg r with
    | none => rw [hlook] at hr; cases hr
    | some e =>
      rw [hlook] at hr
      have he1 := h.regs (r, e) (lookup_mem hlook)
      have heq := ent_sound hr ι hH
      have he2 := hasInt32_of_eqMod32 he1 heq
      unfold HasInt32 at he2 ⊢
      simpa [IExpr.eval_subst] using he2
  · intro p hp
    have hf := ent_sound (hfacts p hp) ι hH
    unfold Constr.holds at hf ⊢
    simpa [Constr.eval_subst] using hf
  · intro fl' hfl'
    rw [hfl'] at hfl
    cases hsf : S.flags with
    | none => rw [hsf] at hfl; cases hfl
    | some fl =>
      rw [hsf] at hfl
      simp only [Bool.and_eq_true, beq_iff_eq] at hfl
      obtain ⟨⟨hsubeq, ha⟩, hb⟩ := hfl
      obtain ⟨va, vb, hva, hvb, hN, hZ, hC, hV⟩ := h.flags fl hsf
      have hva' := hasInt32_of_eqMod32 hva (ent_sound ha ι hH)
      have hvb' := hasInt32_of_eqMod32 hvb (ent_sound hb ι hH)
      refine ⟨va, vb, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold HasInt32 at hva' ⊢; simpa [IExpr.eval_subst] using hva'
      · unfold HasInt32 at hvb' ⊢; simpa [IExpr.eval_subst] using hvb'
      · simpa [hsubeq] using hN
      · simpa [hsubeq] using hZ
      · simpa [hsubeq] using hC
      · simpa [hsubeq] using hV
  · intro ⟨c, e'⟩ hm
    have hs := hslots (c, e') hm
    cases hlook : S.getSlot4 c with
    | none => rw [hlook] at hs; cases hs
    | some e =>
      rw [hlook] at hs
      obtain ⟨h1, h2, h3, h4⟩ := h.slots4 (c, e) (lookup_mem hlook)
      have h4' := hasInt32_of_eqMod32 h4 (ent_sound hs ι hH)
      refine ⟨h1, h2, h3, ?_⟩
      unfold HasInt32 at h4' ⊢
      simpa [IExpr.eval_subst] using h4'

theorem entryTy_holds {f : Fn} {T : TokEnv32} {ιp : Val} {F : TokFp32} {s0 : State} {D : Dom32}
    (sf : StructFacts f) (he : Entry D f.entry s0) (hpre : Sig32.Pre f.sig T ιp F s0) :
    Holds f ⟨T, ιp, F, s0⟩ f.entryTy s0 (entryVal f ιp s0) := by
  have hιp : ∀ x ∈ f.sig.params, entryVal f ιp s0 x = ιp x := fun x hx =>
    entryVal_param (fun v hv => (sf.regVarDisj v hv).1) ιp s0 hx
  refine ⟨he.live, he.itClear, (fun _ _ => rfl), ?_, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ _ => rfl)⟩
  · intro ⟨r, e⟩ hm
    unfold Fn.entryTy at hm
    dsimp only at hm
    rcases List.mem_append.1 hm with hk | hi
    · obtain ⟨⟨r', v⟩, hmv, heq⟩ := List.mem_map.1 hk
      cases heq
      exact hasInt32_of_toNat (entryVal_reg sf.regVarNodup ιp s0 hmv)
    · have hf := (List.mem_filter.1 hi).1
      obtain ⟨⟨r', e'⟩, hmi, heq⟩ := List.mem_map.1 hf
      cases heq
      have hreg := hpre.1 (r', e') hmi
      have hvars := sf.sigF.inRegsVars (r', e') hmi
      unfold HasInt32 at hreg ⊢
      rwa [IExpr.eval_congr_vars e' (fun x hx => hιp x (hvars x hx))]
  · intro p hp
    unfold Fn.entryTy at hp
    dsimp only at hp
    rcases List.mem_cons.1 hp with rfl | hex
    · have hp0 := hpre.2.1
      unfold Constr.holds at hp0 ⊢
      rwa [Constr.eval_congr_vars f.sig.pre (fun x hx => hιp x (sf.sigF.preVars x hx))]
    · obtain ⟨⟨r', e'⟩, hmi, hfilt⟩ := List.mem_filterMap.1 hex
      cases hlook : f.regVar.lookup (regOfTyped r') with
      | none => rw [hlook] at hfilt; cases hfilt
      | some v =>
        rw [hlook] at hfilt; cases hfilt
        have hreg := hpre.1 (r', e') hmi
        have hv := entryVal_reg sf.regVarNodup ιp s0 (lookup_mem hlook)
        have hvars := sf.sigF.inRegsVars (r', e') hmi
        have heq := IExpr.eval_congr_vars e' (fun x hx => hιp x (hvars x hx))
        simp only [eqMod32, Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_var,
          decide_eq_true_eq, hv, heq, Int.ofNat_eq_natCast]
        unfold HasInt32 at hreg
        dsimp only at hreg
        omega

theorem retOk_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (hret : f.retOk S = true) :
    Preserved E.s0 s ∧ Sig32.Post f.sig E.T E.ιp E.F E.s0 s := by
  have hH := baseFacts_hold sf he rfl hpre h
  unfold Fn.retOk at hret
  dsimp only at hret
  split at hret
  · cases hret
  · rename_i hpres_not_false
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hpres_not_false
    have hpres := hpres_not_false
    simp only [Bool.and_eq_true, List.all_eq_true] at hret
    have hPres : Preserved E.s0 s := by
      intro r hr
      have h1 := hpres r hr
      cases hsr : S.reg r with
      | none => rw [hsr] at h1; cases h1
      | some e =>
        rw [hsr] at h1
        cases hrv : f.regVar.lookup r with
        | none => rw [hrv] at h1; cases h1
        | some v =>
          rw [hrv] at h1
          have he1 := h.regs (r, e) (lookup_mem hsr)
          have he2 := hasInt32_of_eqMod32 he1 (ent_sound h1 ι hH)
          have hv : ι v = Int.ofNat (E.s0.reg r).toNat := by
            rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, lookup_mem hrv, rfl⟩))]
            exact entryVal_reg sf.regVarNodup E.ιp E.s0 (lookup_mem hrv)
          exact hasInt32_eq he2 (hasInt32_of_toNat hv)
    -- Build exit valuation ι' agreeing with E.ιp outside outVars and with IExpr.upd ι θout on outVars
    let θout : Subst :=
      f.sig.outRegs.filterMap fun (r, e') =>
        match e'.asVar, S.reg (regOfTyped r) with
        | some x, some e => if x ∈ f.sig.outVars then some (x, e) else none
        | _, _ => none
    let ι' : Val := fun x => if x ∈ f.sig.outVars then IExpr.upd ι θout x else E.ιp x
    have hι'_eq : ∀ x, (x ∈ f.sig.params ∨ x ∈ f.sig.outVars) → ι' x = IExpr.upd ι θout x := by
      intro x hx
      by_cases ho : x ∈ f.sig.outVars
      · simp [ι', ho]
      · simp only [ι', ho, ↓reduceIte]
        have hp : x ∈ f.sig.params := hx.resolve_right ho
        have hnone : θout.lookup x = none := by
          cases hl : θout.lookup x with
          | none => rfl
          | some e =>
            have hm := lookup_mem hl
            obtain ⟨⟨r', e'⟩, _, hf⟩ := List.mem_filterMap.1 hm
            cases h1 : e'.asVar with
            | none => simp [h1] at hf
            | some x' =>
              cases h2 : S.reg (regOfTyped r') with
              | none => simp [h1, h2] at hf
              | some e0 =>
                simp only [h1, h2] at hf
                split at hf
                · rename_i hxo; cases hf; exact absurd hxo ho
                · cases hf
        simp only [IExpr.upd, hnone]
        rw [h.prot x (List.mem_append_left _ hp)]
        exact (entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hp).symm
    refine ⟨hPres, ι', E.F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp [ι', hx]
    · intro ⟨r, e'⟩ hm
      have hr := hret.1 (r, e') hm
      cases hsr : S.reg (regOfTyped r) with
      | none => rw [hsr] at hr; cases hr
      | some e =>
        rw [hsr] at hr
        have he1 := hasInt32_of_eqMod32 (h.regs (_, e) (lookup_mem hsr)) (ent_sound hr ι hH)
        unfold HasInt32 at he1 ⊢
        rw [IExpr.eval_congr_vars e' (fun x hx => hι'_eq x (sf.sigF.outRegsVars (r, e') hm x hx))]
        change ((s.reg (regOfTyped r)).toNat : Int) % 2 ^ 32 = (e'.subst θout).eval ι % 2 ^ 32 at he1
        simpa [IExpr.eval_subst] using he1
    · have hp := ent_sound hret.2 ι hH
      unfold Constr.holds at hp ⊢
      rw [Constr.eval_congr_vars f.sig.post (fun x hx => hι'_eq x (sf.sigF.postVars x hx))]
      change (f.sig.post.subst θout).eval ι = true at hp
      simpa [Constr.eval_subst] using hp
    · -- Exit caps: same as entry borrows (no outFields, no give, no take)
      intro c hc
      unfold Sig32.exitCaps at hc
      rw [sf.sigF.noGive, List.append_nil] at hc
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hc
      obtain ⟨hof, bc, hkind, hbf, hbh, hbg⟩ := sf.sigF.borrowOk b hbm
      have hvalid := hpre.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
      unfold capValid32 at hvalid ⊢
      rw [hkind] at hvalid ⊢
      dsimp only
      intro _
      obtain ⟨hb0, hl0, hsum, _, _⟩ := hvalid (by simp [hbg, Constr.holds, Constr.eval])
      have hιp : ∀ x ∈ f.sig.params, ι' x = E.ιp x := fun x hx => by
        have hno : x ∉ f.sig.outVars := fun ho =>
          (sf.outVarsOk x ho).1 (List.mem_append_left _ hx)
        simp [ι', hno]
      have hvars := sf.sigF.borrowVars b hbm
      have hbe : bc.base.eval ι' = bc.base.eval E.ιp :=
        IExpr.eval_congr_vars bc.base fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
      have hle : bc.len.eval ι' = bc.len.eval E.ιp :=
        IExpr.eval_congr_vars bc.len fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
      refine ⟨hbe.symm ▸ hb0, hle.symm ▸ hl0, by omega, ?_, ?_⟩
      · intro fl hfl; rw [hof] at hfl; cases hfl
      · intro hhp; rw [hbh] at hhp; cases hhp
    · -- Separated32 exitCaps: borrows unchanged, params unchanged
      have hsep := hpre.2.2.2.1
      unfold Sig32.entryCaps at hsep
      unfold Sig32.exitCaps
      rw [sf.sigF.noTake, List.append_nil] at hsep
      rw [sf.sigF.noGive, List.append_nil]
      have hιp : ∀ x ∈ f.sig.params, ι' x = E.ιp x := fun x hx => by
        have hno : x ∉ f.sig.outVars := fun ho =>
          (sf.outVarsOk x ho).1 (List.mem_append_left _ hx)
        simp [ι', hno]
      have hcapEq : ∀ b ∈ f.sig.borrow,
          (match b.cap.kind with
            | .bytes x => { guard := b.cap.guard, kind := .bytes { x with fields := b.outFields } }
            | .token _ => b.cap) = b.cap := by
        intro b hbm
        obtain ⟨hof, bc, hkind, hbf, _, _⟩ := sf.sigF.borrowOk b hbm
        cases hcap : b.cap with
        | mk g k =>
          simp only [hcap] at hkind ⊢
          subst hkind
          cases bc; simp only at hbf; subst hbf; simp [hof]
      have hmapEq : (f.sig.borrow.map fun b =>
          match b.cap.kind with
          | .bytes x => { guard := b.cap.guard, kind := .bytes { x with fields := b.outFields } }
          | .token _ => b.cap) = f.sig.borrow.map (·.cap) :=
        List.map_congr_left hcapEq
      suffices hsep' : Separated32 ι' E.F (f.sig.borrow.map (·.cap)) by
        rw [← hmapEq] at hsep'; exact hsep'
      intro i j hi hj hne hex x hxi hxj
      have hfpEq : ∀ (k : Nat) (hk : k < (f.sig.borrow.map (·.cap)).length),
          capFp32 ι' E.F (f.sig.borrow.map (·.cap))[k] x ↔
          capFp32 E.ιp E.F (f.sig.borrow.map (·.cap))[k] x := by
        intro k hk
        have hkb : k < f.sig.borrow.length := by simpa using hk
        have hbm : f.sig.borrow[k] ∈ f.sig.borrow := List.getElem_mem hkb
        obtain ⟨_, bc, hkind, _, _, hbg⟩ := sf.sigF.borrowOk f.sig.borrow[k] hbm
        have hvars := sf.sigF.borrowVars f.sig.borrow[k] hbm
        have hbe : bc.base.eval ι' = bc.base.eval E.ιp :=
          IExpr.eval_congr_vars bc.base fun y hy => hιp y (hvars y (by simp [capVars, hkind, hy]))
        have hle : bc.len.eval ι' = bc.len.eval E.ιp :=
          IExpr.eval_congr_vars bc.len fun y hy => hιp y (hvars y (by simp [capVars, hkind, hy]))
        simp [capFp32, capRegions32, bytesCapRegion32, hkind, hbg, hbe, hle, Constr.eval]
      exact hsep i j hi hj hne hex x ((hfpEq i hi).1 hxi) ((hfpEq j hj).1 hxj)
    · -- fresh is empty (no tokens, no give)
      intro c hc
      unfold Sig32.fresh at hc
      rw [sf.sigF.noGive, List.append_nil] at hc
      have ⟨hm, htok⟩ := List.mem_filter.1 hc
      obtain ⟨b, hbm, rfl⟩ := List.mem_map.1 hm
      obtain ⟨_, _, hkind, _, _, _⟩ := sf.sigF.borrowOk b hbm
      rw [hkind] at htok; cases htok
    · intro r hr _; exact hr

/-! ## Memory permission, alignment, and stack-slot lemmas -/

theorem region32_covers_perm {r : Region32} {a : Addr32} {n : Nat}
    (hcov : r.covers a n) : ∀ i, i < n → r.mem (a + BitVec.ofNat 32 i) := by
  intro i hi
  unfold Region32.covers at hcov
  unfold Region32.mem
  have hsub : (a + BitVec.ofNat 32 i) - r.base = (a - r.base) + BitVec.ofNat 32 i := by bv_omega
  rw [hsub]
  have hsum : (a - r.base).toNat + i < r.size := by omega
  have hlt32 : (a - r.base).toNat + i < 2 ^ 32 ∨ (a - r.base).toNat + i ≥ 2 ^ 32 := Nat.lt_or_ge _ _
  -- Note: `((a - r.base) + BitVec.ofNat 32 i).toNat = ((a - r.base).toNat + i % 2^32) % 2^32 ≤ (a - r.base).toNat + i`!
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : i % 2 ^ 32 ≤ i := Nat.mod_le _ _
  have h2 : ((a - r.base).toNat + i % 2 ^ 32) % 2 ^ 32 ≤ (a - r.base).toNat + i % 2 ^ 32 := Nat.mod_le _ _
  omega

theorem stackCovers_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    {ea : IExpr} {a : Addr32} {width align : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (ha : HasInt32 ι a ea) (halign : align ≥ 1)
    (hc : f.stackCovers S ea width align = true) :
    aligned32 a align ∧ ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canWrite a width := by
  have hH := baseFacts_hold sf he rfl hpre h
  unfold Fn.stackCovers at hc
  cases hspv : f.spVar with
  | none => simp [Fn.spExpr, hspv] at hc
  | some v =>
    simp only [Fn.spExpr, hspv, Option.map_some, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hc
    obtain ⟨⟨hal, hlo⟩, hhi⟩ := hc
    have hm : (Reg4.sp, v) ∈ f.regVar := lookup_mem hspv
    have hv : ι v = Int.ofNat (E.s0.reg Reg4.sp).toNat := by
      rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
      exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
    have hlo' := ent_sound hlo ι hH
    have hhi' := ent_sound hhi ι hH
    simp only [Constr.holds, Constr.eval, IExpr.eval_sub, IExpr.eval_add, IExpr.eval_var,
      IExpr.eval_lit, decide_eq_true_eq, hv, Int.ofNat_eq_natCast] at hlo' hhi'
    have hst := hpre.2.2.2.2.2
    have hspLt := (E.s0.reg Reg4.sp).isLt
    have hea : (a.toNat : Int) = ea.eval ι := hasInt32_toNat_eq ha (by omega) (by omega)
    have hAlign : aligned32 a align := by
      rcases hal with hle1 | hdvd
      · have ha1 : align = 1 := by omega
        unfold aligned32; rw [ha1]; exact Nat.mod_one _
      · have hd := ent_sound hdvd ι hH
        simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at hd
        rw [← hea, ← Int.natCast_emod] at hd
        unfold aligned32; exact_mod_cast hd
    refine ⟨hAlign, fun i hi => ?_⟩
    refine ⟨Spec.stackRegion E.s0 f.sig.stack, ?_, ?_⟩
    · simp [Spec.perm, Sig32.spec]
    · apply region32_covers_perm (n := width) _ i hi
      unfold Region32.covers Spec.stackRegion
      dsimp only
      have hbase : (E.s0.reg Reg4.sp - BitVec.ofNat 32 f.sig.stack).toNat =
          (E.s0.reg Reg4.sp).toNat - f.sig.stack := by
        rw [BitVec.toNat_sub_of_le (by
          show (BitVec.ofNat 32 f.sig.stack).toNat ≤ (E.s0.reg Reg4.sp).toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hst)]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hdiff : (a - (E.s0.reg Reg4.sp - BitVec.ofNat 32 f.sig.stack)).toNat =
          a.toNat - ((E.s0.reg Reg4.sp).toNat - f.sig.stack) := by
        rw [BitVec.toNat_sub_of_le (by show (E.s0.reg Reg4.sp - BitVec.ofNat 32 f.sig.stack).toNat ≤ a.toNat; omega), hbase]
      rw [hdiff]
      omega

theorem capCovers_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    {ea : IExpr} {a : Addr32} {width align : Nat} {needWrite : Bool}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (ha : HasInt32 ι a ea) (hwidth : width ≥ 1) (halign : align ≥ 1)
    (hc : f.capCovers S ea width align needWrite = true) :
    aligned32 a align ∧
    (∃ b ∈ f.sig.borrow,
      (∀ i, i < width → capFp32 E.ιp E.F b.cap (a + BitVec.ofNat 32 i)) ∧
      (needWrite = true → capExclusive32 b.cap = true)) ∧
    (if needWrite then ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canWrite a width
     else ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canRead a width) := by
  have hH := baseFacts_hold sf he rfl hpre h
  unfold Fn.capCovers at hc
  dsimp only at hc
  split at hc
  · cases hc
  · rename_i hnotNotAl
    have hal : (align ≤ 1 || ent (f.hypsOf S) (.dvd align ea)) = true := by
      cases h1 : (decide (align ≤ 1) || ent (f.hypsOf S) (.dvd align ea))
      · rw [h1] at hnotNotAl; contradiction
      · rfl
    obtain ⟨b, hbm, hbc⟩ := List.any_eq_true.1 hc
    obtain ⟨_, bc, hkind, _, _, hbg⟩ := sf.sigF.borrowOk b hbm
    rw [hkind] at hbc
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hbc
    obtain ⟨⟨hmode, hlo⟩, hhi⟩ := hbc
    have hlo' := ent_sound hlo ι hH
    have hhi' := ent_sound hhi ι hH
    simp only [Constr.holds, Constr.eval, IExpr.eval_add, IExpr.eval_lit, decide_eq_true_eq,
      Int.ofNat_eq_natCast] at hlo' hhi'
    have hιp : ∀ x ∈ f.sig.params, ι x = E.ιp x := fun x hx => by
      rw [h.prot x (List.mem_append_left _ hx)]
      exact entryVal_param (fun v hv => (sf.regVarDisj v hv).1) E.ιp E.s0 hx
    have hvars := sf.sigF.borrowVars b hbm
    have hbe : bc.base.eval ι = bc.base.eval E.ιp :=
      IExpr.eval_congr_vars bc.base fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
    have hle : bc.len.eval ι = bc.len.eval E.ιp :=
      IExpr.eval_congr_vars bc.len fun x hx => hιp x (hvars x (by simp [capVars, hkind, hx]))
    have hvalid := hpre.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
    unfold capValid32 at hvalid; rw [hkind, hbg] at hvalid
    obtain ⟨hb0, hl0, hsum, _, _⟩ := hvalid rfl
    have hea : (a.toNat : Int) = ea.eval ι := hasInt32_toNat_eq ha (by omega) (by omega)
    have hAlign : aligned32 a align := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hal
      rcases hal with hle1 | hdvd
      · have ha1 : align = 1 := by omega
        unfold aligned32; rw [ha1]; exact Nat.mod_one _
      · have hd := ent_sound hdvd ι hH
        simp only [Constr.holds, Constr.eval, decide_eq_true_eq] at hd
        rw [← hea, ← Int.natCast_emod] at hd
        unfold aligned32; exact_mod_cast hd
    have hcov : (bytesCapRegion32 E.ιp bc).covers a width := by
      unfold Region32.covers bytesCapRegion32
      dsimp only
      have hbToNat : (BitVec.ofInt 32 (bc.base.eval E.ιp)).toNat = (bc.base.eval E.ιp).toNat := by
        rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
      have hdiff : (a - BitVec.ofInt 32 (bc.base.eval E.ιp)).toNat = a.toNat - (bc.base.eval E.ιp).toNat := by
        rw [BitVec.toNat_sub_of_le (by show (BitVec.ofInt 32 (bc.base.eval E.ιp)).toNat ≤ a.toNat; omega), hbToNat]
      rw [hdiff]
      have hbn : ((bc.base.eval E.ιp).toNat : Int) = bc.base.eval E.ιp := Int.toNat_of_nonneg hb0
      have hln : ((bc.len.eval E.ιp).toNat : Int) = bc.len.eval E.ιp := Int.toNat_of_nonneg hl0
      omega
    have hfp : ∀ i, i < width → capFp32 E.ιp E.F b.cap (a + BitVec.ofNat 32 i) := fun i hi => by
      refine ⟨bytesCapRegion32 E.ιp bc, ?_, region32_covers_perm hcov i hi⟩
      simp [capRegions32, hbg, hkind, Constr.eval]
    have hperm : if needWrite then ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canWrite a width
        else ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canRead a width := by
      cases needWrite with
      | true =>
        have hrw : bc.mode = .rw := hmode.resolve_left (by simp)
        intro i hi
        refine ⟨bytesCapRegion32 E.ιp bc, ?_, region32_covers_perm hcov i hi⟩
        simp only [Spec.perm, Sig32.spec, Sig32.writeRegions, Sig32.entryCaps, List.mem_append]
        left
        refine List.mem_flatMap.2 ⟨b.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩), ?_⟩, ?_⟩
        · simp [capExclusive32, hkind, hrw]
        · simp [capRegions32, hbg, hkind, Constr.eval]
      | false =>
        intro i hi
        refine ⟨bytesCapRegion32 E.ιp bc, ?_, region32_covers_perm hcov i hi⟩
        simp only [Spec.perm, Sig32.spec, Sig32.readRegions, Sig32.writeRegions, Sig32.entryCaps, List.mem_append]
        cases hcm : bc.mode with
        | ro =>
          left
          refine List.mem_flatMap.2 ⟨b.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩), ?_⟩, ?_⟩
          · simp [capExclusive32, hkind, hcm]
          · simp [capRegions32, hbg, hkind, Constr.eval]
        | rw =>
          right; left
          refine List.mem_flatMap.2 ⟨b.cap, List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩), ?_⟩, ?_⟩
          · simp [capExclusive32, hkind, hcm]
          · simp [capRegions32, hbg, hkind, Constr.eval]
    have hexcl : needWrite = true → capExclusive32 b.cap = true := by
      intro hnw
      have hrw : bc.mode = .rw := hmode.resolve_left (by simp [hnw])
      simp [capExclusive32, hkind, hrw]
    exact ⟨hAlign, ⟨b, hbm, hfp, hexcl⟩, hperm⟩

theorem memAccessOk_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32}
    {ea : IExpr} {a : Addr32} {width align : Nat} {needWrite : Bool}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (h : Holds f E S s ι) (ha : HasInt32 ι a ea) (hwidth : width ≥ 1) (halign : align ≥ 1)
    (hm : f.memAccessOk S ea width align needWrite = true) :
    aligned32 a align ∧
    (if needWrite then ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canWrite a width
     else ((Sig32.spec f.sig E.T).perm (E.ιp, E.F) E.s0).canRead a width) := by
  unfold Fn.memAccessOk at hm
  rcases Bool.or_eq_true_iff.1 hm with hst | hcap
  · obtain ⟨hal, hwr⟩ := stackCovers_sound sf he hpre h ha halign hst
    refine ⟨hal, ?_⟩
    cases needWrite
    · exact Perm32.canRead_of_canWrite hwr
    · exact hwr
  · obtain ⟨hal, _, hperm⟩ := capCovers_sound sf he hpre h ha hwidth halign hcap
    exact ⟨hal, hperm⟩

theorem stackOffset_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val}
    {ea : IExpr} {a : Addr32} {width align : Nat} {c : Int}
    (sf : StructFacts f) (h : Holds f E S s ι) (ha : HasInt32 ι a ea)
    (hs : f.stackOffset? S ea width align = some c) :
    a = E.s0.reg Reg4.sp + BitVec.ofInt 32 c ∧
    -(Int.ofNat f.sig.stack) ≤ c ∧ c + Int.ofNat width ≤ 0 ∧ c % Int.ofNat align = 0 := by
  unfold Fn.stackOffset? at hs
  cases hspv : f.spVar with
  | none => simp [Fn.spExpr, hspv] at hs
  | some v =>
    simp only [Fn.spExpr, hspv, Option.map_some] at hs
    split at hs
    · rename_i hemp
      split at hs
      · rename_i hcond
        cases hs
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        have hm : (Reg4.sp, v) ∈ f.regVar := lookup_mem hspv
        have hv : ι v = Int.ofNat (E.s0.reg Reg4.sp).toNat := by
          rw [h.prot v (List.mem_append_right _ (List.mem_map.2 ⟨_, hm, rfl⟩))]
          exact entryVal_reg sf.regVarNodup E.ιp E.s0 hm
        have hlin : (ea.sub (.var v)).eval ι = (ea.sub (.var v)).toLin.c := by
          rw [← IExpr.eval_toLin]
          unfold Lin.eval
          have hnil : (ea.sub (.var v)).toLin.t = [] := List.isEmpty_iff.1 hemp
          simp [hnil, Lin.evalT]
        simp only [IExpr.eval_sub, IExpr.eval_var, hv] at hlin
        have ha2 : HasInt32 ι (E.s0.reg Reg4.sp + BitVec.ofInt 32 (ea.sub (.var v)).toLin.c) ea := by
          have h1 := hasInt32_add_int (ea.sub (.var v)).toLin.c (hasInt32_of_toNat (ι := ι) (w := E.s0.reg Reg4.sp) (x := v) hv)
          unfold HasInt32 at h1 ⊢
          simp only [IExpr.eval_add, IExpr.eval_var, IExpr.eval_lit, hv] at h1
          omega
        exact ⟨hasInt32_eq ha ha2, hcond.1.1, hcond.1.2, hcond.2⟩
      · cases hs
    · cases hs

/-! ## Memory read/write roundtrip and slot preservation lemmas -/

theorem readLE_writeLE_self (m : Addr32 → Byte) (a : Addr32) (v : Nat) :
    ∀ n, n ≤ 4 → readLE (writeLE m a v n) a n = v % 256 ^ n
  | 0, _ => by simp [readLE, Nat.mod_one]
  | n + 1, hn => by
    have hbyte : (writeLE m a v (n + 1) a).toNat = v % 256 := by
      simp [writeLE]
    have hrest : readLE (writeLE m a v (n + 1)) (a + 1#32) n =
        readLE (writeLE m (a + 1#32) (v / 256) n) (a + 1#32) n := by
      have go : ∀ (k : Nat) (b : Addr32), (∀ i < k, b + BitVec.ofNat 32 i ≠ a) →
          readLE (fun x => if x = a then BitVec.ofNat 8 v else writeLE m (a + 1#32) (v / 256) n x) b k =
          readLE (writeLE m (a + 1#32) (v / 256) n) b k := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro b hne
          have h0 : b ≠ a := by simpa using hne 0 (Nat.zero_lt_succ k)
          have h1 := ih (b + 1#32) fun i hi => by
            have := hne (i + 1) (Nat.succ_lt_succ hi)
            have heq : b + BitVec.ofNat 32 (i + 1) = (b + 1#32) + BitVec.ofNat 32 i := by bv_omega
            rwa [heq] at this
          simp [readLE, h0, h1]
      apply go n (a + 1#32)
      intro i hi heq
      have hsub : (a + 1#32) + BitVec.ofNat 32 i - a = BitVec.ofNat 32 (1 + i) := by bv_omega
      rw [heq] at hsub
      have h0 : (BitVec.ofNat 32 (1 + i)).toNat = 0 := by
        have := congrArg BitVec.toNat hsub.symm
        simpa using this
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 + i < 2 ^ 32)] at h0
      omega
    unfold readLE
    rw [hbyte, hrest, readLE_writeLE_self m (a + 1#32) (v / 256) n (by omega)]
    rw [Nat.pow_succ']
    have hmod : v % (256 * 256 ^ n) = v % 256 + 256 * ((v / 256) % 256 ^ n) := by
      have h1 := Nat.mod_mul_right_div_self v 256 (256 ^ n)
      have h2 := Nat.mod_add_div (v % (256 * 256 ^ n)) 256
      have h3 : (v % (256 * 256 ^ n)) % 256 = v % 256 := Nat.mod_mod_of_dvd v ⟨256 ^ n, rfl⟩
      omega
    omega

theorem read32_writeLE4 (m : Addr32 → Byte) (a : Addr32) (v : Word32) :
    read32 (writeLE m a v.toNat 4) a = v := by
  apply BitVec.eq_of_toNat_eq
  unfold read32
  rw [readLE_writeLE_self m a v.toNat 4 (Nat.le_refl _)]
  simp only [BitVec.toNat_ofNat]
  have hlt : v.toNat < 2 ^ 32 := v.isLt
  have hpow : 256 ^ 4 = 2 ^ 32 := by decide
  rw [hpow, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

theorem read32_writeLE_disj {m : Addr32 → Byte} {a b : Addr32} {v : Nat} {w : Nat}
    (hdisj : ∀ i < 4, ∀ j < w, b + BitVec.ofNat 32 i ≠ a + BitVec.ofNat 32 j) :
    read32 (writeLE m a v w) b = read32 m b := by
  have hbyte : ∀ x, (∀ j < w, x ≠ a + BitVec.ofNat 32 j) → writeLE m a v w x = m x := by
    intro x hne
    apply writeLE_other
    apply Nat.le_of_not_lt
    intro hlt
    have hxa : x = a + BitVec.ofNat 32 (x - a).toNat := by
      rw [BitVec.ofNat_toNat]; bv_omega
    exact hne (x - a).toNat hlt hxa
  have go : ∀ k (c : Addr32), (∀ i < k, ∀ j < w, c + BitVec.ofNat 32 i ≠ a + BitVec.ofNat 32 j) →
      readLE (writeLE m a v w) c k = readLE m c k := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro c hc
      have h0 : writeLE m a v w c = m c := hbyte c fun j hj => by simpa using hc 0 (Nat.zero_lt_succ k) j hj
      have h1 := ih (c + 1#32) fun i hi j hj => by
        have := hc (i + 1) (Nat.succ_lt_succ hi) j hj
        have heq : c + BitVec.ofNat 32 (i + 1) = (c + 1#32) + BitVec.ofNat 32 i := by bv_omega
        rwa [heq] at this
      simp [readLE, h0, h1]
  unfold read32
  rw [go 4 b hdisj]

theorem cap_write_disj_slot {f : Fn} {E : Env32} {a : Addr32} {w : Nat} {c : Int}
    (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hb : ∃ b ∈ f.sig.borrow, ∀ j < w, capFp32 E.ιp E.F b.cap (a + BitVec.ofNat 32 j))
    (hc1 : -(Int.ofNat f.sig.stack) ≤ c) (hc2 : c + 4 ≤ 0) :
    ∀ i < 4, ∀ j < w, (E.s0.reg Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 i ≠ a + BitVec.ofNat 32 j := by
  obtain ⟨b, hbm, hfp⟩ := hb
  intro i hi j hj heq
  have hmemStack : (Spec.stackRegion E.s0 f.sig.stack).mem ((E.s0.reg Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 i) := by
    unfold Region32.mem Spec.stackRegion
    have hst := hpre.2.2.2.2.2
    have hspLt := (E.s0.reg Reg4.sp).isLt
    simp only [Int.ofNat_eq_natCast] at hc1
    have hsub : (E.s0.reg Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 i -
        (E.s0.reg Reg4.sp - BitVec.ofNat 32 f.sig.stack) =
        BitVec.ofInt 32 (c + (f.sig.stack : Int) + (i : Int)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      have h1 : ((c % (2 ^ 32 : Int)).toNat : Int) = c % (2 ^ 32 : Int) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
      have h2 : (((c + (f.sig.stack : Int) + (i : Int)) % (2 ^ 32 : Int)).toNat : Int) =
          (c + (f.sig.stack : Int) + (i : Int)) % (2 ^ 32 : Int) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
      omega
    rw [hsub, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
    have hge0 : 0 ≤ c + (f.sig.stack : Int) + (i : Int) := by omega
    have htn : ((c + (f.sig.stack : Int) + (i : Int)).toNat : Int) = c + (f.sig.stack : Int) + (i : Int) :=
      Int.toNat_of_nonneg hge0
    change (c + (f.sig.stack : Int) + (i : Int)).toNat < f.sig.stack
    omega
  have hdisj := hpre.2.2.2.2.1 b.cap (List.mem_append_left _ (List.mem_map.2 ⟨b, hbm, rfl⟩))
    (a + BitVec.ofNat 32 j) (hfp j hj)
  exact hdisj (heq ▸ hmemStack)

theorem stack_off_disj {f : Fn} {E : Env32} {c d : Int} {w : Nat}
    (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hc1 : -(Int.ofNat f.sig.stack) ≤ c) (hc2 : c + 4 ≤ 0)
    (hd1 : -(Int.ofNat f.sig.stack) ≤ d) (hd2 : d + Int.ofNat w ≤ 0)
    (hsep : c + 4 ≤ d ∨ d + Int.ofNat w ≤ c) :
    ∀ i < 4, ∀ j < w,
      (E.s0.reg Reg4.sp + BitVec.ofInt 32 c) + BitVec.ofNat 32 i ≠
      (E.s0.reg Reg4.sp + BitVec.ofInt 32 d) + BitVec.ofNat 32 j := by
  intro i hi j hj heq
  have hst := hpre.2.2.2.2.2
  have hspLt := (E.s0.reg Reg4.sp).isLt
  simp only [Int.ofNat_eq_natCast] at hc1 hd1 hd2 hsep
  have hci : BitVec.ofInt 32 c + BitVec.ofNat 32 i = BitVec.ofInt 32 (c + (i : Int)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have ha : ((c % (2 ^ 32 : Int)).toNat : Int) = c % (2 ^ 32 : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have hb : (((c + (i : Int)) % (2 ^ 32 : Int)).toNat : Int) = (c + (i : Int)) % (2 ^ 32 : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    omega
  have hdj : BitVec.ofInt 32 d + BitVec.ofNat 32 j = BitVec.ofInt 32 (d + (j : Int)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have ha : ((d % (2 ^ 32 : Int)).toNat : Int) = d % (2 ^ 32 : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have hb : (((d + (j : Int)) % (2 ^ 32 : Int)).toNat : Int) = (d + (j : Int)) % (2 ^ 32 : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    omega
  have hdiff : BitVec.ofInt 32 (c + (i : Int)) = BitVec.ofInt 32 (d + (j : Int)) := by
    rw [← hci, ← hdj]
    bv_omega
  have htonat := congrArg BitVec.toNat hdiff
  simp only [BitVec.toNat_ofInt] at htonat
  have h1 : (((c + (i : Int)) % (2 ^ 32 : Int)).toNat : Int) = (c + (i : Int)) % (2 ^ 32 : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have h2 : (((d + (j : Int)) % (2 ^ 32 : Int)).toNat : Int) = (d + (j : Int)) % (2 ^ 32 : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  omega

/-! ## Edge + rank soundness -/

def Fn.rk (f : Fn) (a : Nat × Val) : List Nat :=
  Core.rank f.spans f.size a.1 a.2

theorem edgeOk_sound {f : Fn} {E : Env32} {S : Ty} {s : State} {ι : Val} {D : Dom32} {k k' : Nat}
    (sf : StructFacts f) (he : Entry D f.entry E.s0) (hpre : Sig32.Pre f.sig E.T E.ιp E.F E.s0)
    (hk : k < f.size) (h : Holds f E S s ι) (hedge : f.edgeOk k k' S = true) :
    k' < f.size ∧ ∃ S' ι', f.tyAt k' = some S' ∧ Holds f E S' s ι' ∧
      Core.RankLt (f.rk (k', ι')) (f.rk (k, ι)) := by
  have hH := baseFacts_hold sf he rfl hpre h
  unfold Fn.edgeOk at hedge
  split at hedge
  · cases hedge
  · rename_i hlt_k'
    have hk' : k' < f.size := Nat.lt_of_not_le hlt_k'
    cases hty : f.tyAt k' with
    | none => rw [hty] at hedge; cases hedge
    | some S' =>
      rw [hty] at hedge
      dsimp only at hedge
      split at hedge
      · cases hedge
      · rename_i hsub_not_false
        have hsub : f.sub S S' (f.inferSubst S S') = true := by
          simpa using hsub_not_false
        let θ := f.inferSubst S S'
        let ι' := IExpr.upd ι θ
        have hholds' : Holds f E S' s ι' := sub_sound sf he hpre h hsub
        refine ⟨hk', S', ι', rfl, hholds', ?_⟩
        unfold Fn.rk
        apply Core.rank_lt (loopsOrdered_pairwise f.loops sf.loopsOrd) hk hk'
        · intro K hK hin hin' hor
          obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hK
          by_cases hkk' : k < k'
          · rw [if_pos hkk'] at hedge
            rw [List.all_eq_true] at hedge
            have hL_eq := hedge L hL
            have hcond : (decide (L.head ≤ k) && decide (k ≤ L.last) && decide (L.head ≤ k') && decide (k' ≤ L.last)) = true := by
              simp [hin.1, hin.2, hin'.1, hin'.2]
            simp only [hcond, ↓reduceIte] at hL_eq
            have heq := ent_sound hL_eq ι hH
            simp only [Constr.holds, Constr.eval, IExpr.eval_subst, decide_eq_true_eq] at heq
            exact heq
          · have hne : L.head ≠ k' := hor.resolve_left hkk'
            rw [if_neg hkk'] at hedge
            cases hfind : f.loops.find? (fun L => L.head == k' && L.head ≤ k && k ≤ L.last) with
            | none => rw [hfind] at hedge; cases hedge
            | some L0 =>
              rw [hfind] at hedge
              simp only [Bool.and_eq_true, List.all_eq_true] at hedge
              have hL0p := List.find?_some hfind
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL0p
              have hltHead : L.head < L0.head := by
                have : L.head ≤ k' := hin'.1
                omega
              have hLeq := hedge.2 L hL
              have h1 : L.head < L0.head := hltHead
              have h2 : L.head ≤ k := hin.1
              have h3 : k ≤ L.last := hin.2
              simp only [h1, h2, h3, decide_true, and_self, ↓reduceIte] at hLeq
              have heq := ent_sound hLeq ι hH
              simp only [Constr.holds, Constr.eval, IExpr.eval_subst, decide_eq_true_eq] at heq
              exact heq
        · intro hle
          have hnotlt : ¬ (k < k') := Nat.not_lt.2 hle
          rw [if_neg hnotlt] at hedge
          cases hfind : f.loops.find? (fun L => L.head == k' && L.head ≤ k && k ≤ L.last) with
          | none => rw [hfind] at hedge; cases hedge
          | some L =>
            rw [hfind] at hedge
            simp only [Bool.and_eq_true, List.all_eq_true] at hedge
            have hLm : L ∈ f.loops := List.mem_of_find?_eq_some hfind
            have hLprop := List.find?_some hfind
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLprop
            have hge0 := ent_sound hedge.1.1 ι hH
            have hdec := ent_sound hedge.1.2 ι hH
            simp only [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_lit, IExpr.eval_add,
              IExpr.eval_subst, decide_eq_true_eq] at hge0 hdec
            exact ⟨{ head := L.head, last := L.last, meas := fun ι => L.meas.eval ι },
              List.mem_map.2 ⟨L, hLm, rfl⟩, hLprop.1.1, ⟨hLprop.1.2, hLprop.2⟩, hge0, by dsimp only [ι', θ]; omega⟩

end NoCompiler.Armv7em
