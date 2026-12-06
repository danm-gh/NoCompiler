import NoCompiler.Shared.MOp
import NoCompiler.Rel.NormSound

/-! Translate width-polymorphic integer micro-expressions to Gen word terms. -/
namespace NoCompiler.Generic.Rel

open Shared
open NoCompiler.Rel (Tm Env nf)

private def ringOp : Shared.BinOp → Option ROp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | _ => none

private theorem setWidth_sub {n w : Nat} (h : n ≤ w) (a b : BitVec w) :
    (a - b).setWidth n = a.setWidth n - b.setWidth n := by
  have eq : (a - b).setWidth n + b.setWidth n = a.setWidth n := by
    rw [← BitVec.setWidth_add _ b h, BitVec.sub_add_cancel]
  simpa only [BitVec.add_sub_cancel] using congrArg (· - b.setWidth n) eq

private theorem ringOp_sound {w : Nat} (hw : w ≤ 64) {op : Shared.BinOp} {rop : ROp}
    (h : ringOp op = some rop) (a b : Word) :
    (evalR rop a b).setWidth w = op.eval (a.setWidth w) (b.setWidth w) := by
  cases op <;> simp [ringOp] at h
  all_goals
    subst rop
    simp [evalR, Shared.BinOp.eval, BitVec.setWidth_add _ _ hw,
      BitVec.setWidth_mul _ _ hw, setWidth_sub hw]

/-- Zero-extend the low machine-width bits of a Gen word term. -/
def low (w : Nat) (t : Tm) : Tm :=
  nf (.rop .and t (.lit ((BitVec.allOnes w).setWidth 64)))

theorem low_sound (w : Nat) (ρ : Env) (t : Tm) :
    (low w t).W ρ = ((t.W ρ).setWidth w).setWidth 64 := by
  rw [low, NoCompiler.Rel.nf_W, Tm.W_rop, Tm.W_lit]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [evalR, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    decide_eq_true (show i < 64 from hi), Bool.true_and, Bool.and_comm]


/-- Extend a signed field in the 64-bit Gen word domain. -/
private def signedLow (bits : Nat) (t : Tm) : Tm :=
  if bits = 0 then .lit 0
  else
    let shift := 64 - bits
    nf (.sh .srai (nf (.sh .slli t shift)) shift)

private theorem signedLow_sound (ρ : Env) (u : Tm) {bits w : Nat}
    (hb : bits ≤ w) (hw : w ≤ 64) :
    ((signedLow bits u).W ρ).setWidth w = ((u.W ρ).setWidth bits).signExtend w := by
  by_cases hz : bits = 0
  · subst bits
    have hzero : (u.W ρ).setWidth 0 = 0 := Subsingleton.elim _ _
    simp only [signedLow, ↓reduceIte, Tm.W_lit, hzero]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by decide)]
    simp
  · simp only [signedLow, hz, ↓reduceIte, NoCompiler.Rel.nf_W, Tm.W_sh, evalSh]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight,
      BitVec.getLsbD_signExtend, decide_eq_true hi, Bool.true_and,
      decide_eq_false (show ¬64 ≤ i by omega), Bool.not_false]
    rw [BitVec.msb_eq_getLsbD_last]
    by_cases h : i < bits
    · have hshift : 64 - bits + i < 64 := by omega
      simp only [h, hshift, ↓reduceIte, BitVec.getLsbD_shiftLeft,
        Nat.add_sub_cancel_left, decide_eq_false (show ¬64 - bits + i < 64 - bits by omega),
        Bool.not_false, decide_true, Bool.true_and]
    · have hshift : ¬64 - bits + i < 64 := by omega
      have hlast : 63 - (64 - bits) = bits - 1 := by omega
      have hbound : bits - 1 < bits := by omega
      simp only [h, hshift, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft,
        hlast, decide_eq_false (show ¬63 < 64 - bits by omega), Bool.not_false, Bool.true_and,
        BitVec.getLsbD_setWidth, decide_eq_true hbound,
        decide_eq_true (show 64 - 1 < 64 by decide)]

private theorem ashr_narrow {w : Nat} (hw : w ≤ 64) (x : BitVec w) (n : Nat) :
    ((x.signExtend 64).sshiftRight n).setWidth w = x.sshiftRight n := by
  have hsign : (x.signExtend 64).msb = x.msb := by
    by_cases h : w = 64
    · subst w
      simp
    · simp [BitVec.msb_signExtend, show ¬64 ≤ w by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight,
    decide_eq_true hi, decide_eq_false (show ¬64 ≤ i by omega),
    decide_eq_false (show ¬w ≤ i by omega), Bool.not_false, Bool.true_and, hsign]
  by_cases h : n + i < w
  · simp only [BitVec.getLsbD_signExtend, h, show n + i < 64 by omega, ↓reduceIte, decide_true, Bool.true_and]
  · by_cases h64 : n + i < 64 <;> simp only [BitVec.getLsbD_signExtend, h, h64, ↓reduceIte, decide_true, Bool.true_and]

private theorem ashr_large {w : Nat} (x : BitVec w) {a b : Nat} (ha : w ≤ a) (hb : w ≤ b) :
    x.sshiftRight a = x.sshiftRight b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_sshiftRight, show ¬a + i < w by omega, show ¬b + i < w by omega]

/-- Register shifts in Gen mask their count to six bits. Account for the full
    machine count before using the masked operation. -/
private def registerShift (w : Nat) (op : Shared.BinOp) (a b : Tm) : Option Tm :=
  let count := low w b
  let inRange := Tm.br .bltu count (.lit 64)
  match op with
  | .shl => some (nf (.ite inRange (.rop .sll a count) (.lit 0)))
  | .lshr => some (nf (.ite inRange (.rop .srl (low w a) count) (.lit 0)))
  | .ashr =>
    let value := signedLow (min w 64) a
    some (nf (.ite inRange (.rop .sra value count) (.sh .srai value 64)))
  | _ => none

private theorem word_ite (ρ : Env) (c yes no : Tm) :
    (Tm.ite c yes no).W ρ = (if c.B ρ then yes.W ρ else no.W ρ) := by
  unfold Tm.W
  change (if c.B ρ then yes.eval ρ else no.eval ρ).W =
    (if c.B ρ then (yes.eval ρ).W else (no.eval ρ).W)
  cases c.B ρ <;> rfl

private theorem registerShift_sound {w : Nat} (hw : w ≤ 64) (ρ : Env)
    {op : Shared.BinOp} {a b term : Tm} (h : registerShift w op a b = some term) :
    (term.W ρ).setWidth w = op.eval ((a.W ρ).setWidth w) ((b.W ρ).setWidth w) := by
  unfold registerShift at h
  split at h
  all_goals cases h
  all_goals
    have hb : ((low w b).W ρ).toNat = ((b.W ρ).setWidth w).toNat := by
      rw [low_sound, BitVec.toNat_setWidth, Nat.mod_eq_of_lt
        (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hw))]
    simp only [NoCompiler.Rel.nf_W, word_ite, Tm.B_br, Tm.W_lit, evalBr, BitVec.ult,
      hb, decide_eq_true_eq]
  · split
    · rename_i hcount
      change ((b.W ρ).setWidth w).toNat < 64 at hcount
      rw [Tm.W_rop, evalR, hb, Nat.mod_eq_of_lt hcount, Shared.BinOp.eval,
        BitVec.setWidth_shiftLeft_of_le hw]
    · rename_i hcount
      change ¬ ((b.W ρ).setWidth w).toNat < 64 at hcount
      have hl : w ≤ ((b.W ρ).setWidth w).toNat := by omega
      rw [Shared.BinOp.eval, BitVec.shiftLeft_eq_zero hl]
      simp
  · split
    · rename_i hcount
      change ((b.W ρ).setWidth w).toNat < 64 at hcount
      rw [Tm.W_rop, evalR, hb, Nat.mod_eq_of_lt hcount, low_sound, Shared.BinOp.eval]
      rw [← BitVec.setWidth_ushiftRight hw, BitVec.setWidth_setWidth_of_le _ hw, BitVec.setWidth_eq]
    · rename_i hcount
      change ¬ ((b.W ρ).setWidth w).toNat < 64 at hcount
      have hl : w ≤ ((b.W ρ).setWidth w).toNat := by omega
      rw [Shared.BinOp.eval, BitVec.ushiftRight_eq_zero hl]
      simp
  · have hsign := signedLow_sound ρ a hw (Nat.le_refl 64)
    simp only [BitVec.setWidth_eq] at hsign
    simp only [Nat.min_eq_left hw]
    split
    · rename_i hcount
      change ((b.W ρ).setWidth w).toNat < 64 at hcount
      simp only [Tm.W_rop, evalR, hb, Nat.mod_eq_of_lt hcount,
        hsign, Shared.BinOp.eval]
      exact ashr_narrow hw _ _
    · rename_i hcount
      change ¬ ((b.W ρ).setWidth w).toNat < 64 at hcount
      simp only [Tm.W_sh, evalSh, hsign, Shared.BinOp.eval]
      rw [ashr_narrow hw]
      exact ashr_large _ hw (by omega)

private def literalShift (w : Nat) : Shared.BinOp → Tm → Tm → Option Tm
  | .shl, a, .lit n => some (nf (.sh .slli a (n.setWidth w).toNat))
  | .lshr, a, .lit n => some (nf (.sh .srli (low w a) (n.setWidth w).toNat))
  | .ashr, a, .lit n =>
    if w = 32 then some (nf (.shw .sraiw a (n.setWidth w).toNat))
    else if w = 64 then some (nf (.sh .srai a n.toNat))
    else none
  | _, _, _ => none

private theorem literalShift_sound {w : Nat} (hw : w ≤ 64) (ρ : Env)
    {op : Shared.BinOp} {a b term : Tm} (h : literalShift w op a b = some term) :
    (term.W ρ).setWidth w = op.eval ((a.W ρ).setWidth w) ((b.W ρ).setWidth w) := by
  unfold literalShift at h
  split at h
  · cases h
    simp [NoCompiler.Rel.nf_W, Tm.W_sh, evalSh, Shared.BinOp.eval,
      BitVec.setWidth_shiftLeft_of_le hw]
  · cases h
    simp only [NoCompiler.Rel.nf_W, Tm.W_sh, Tm.W_lit, evalSh, Shared.BinOp.eval,
      low_sound]
    rw [← BitVec.setWidth_ushiftRight hw, BitVec.setWidth_setWidth_of_le _ hw, BitVec.setWidth_eq]
  · split at h
    · rename_i hwidth
      subst w
      cases h
      simp only [NoCompiler.Rel.nf_W, Tm.W_shw, Tm.W_lit, evalShW, Shared.BinOp.eval]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
        decide_eq_true hi, decide_eq_true (show i < 64 by omega), Bool.true_and]
      simp [hi]
    · split at h
      · rename_i hwidth
        subst w
        cases h
        simp [NoCompiler.Rel.nf_W, Tm.W_sh, evalSh, Shared.BinOp.eval]
      · cases h
  · cases h

/-- Gen's division operations use RV64's zero-divisor convention. Use the shared
    word operation's zero result in that case. -/
private def divisionResult (w : Nat) (b result : Tm) : Tm :=
  nf (.ite (.br .beq (low w b) (.lit 0)) (.lit 0) result)

private theorem divisionResult_sound {w : Nat} (hw : w ≤ 64) (ρ : Env) (b result : Tm) :
    ((divisionResult w b result).W ρ).setWidth w =
      if (b.W ρ).setWidth w = 0 then 0 else (result.W ρ).setWidth w := by
  have hz : ((low w b).W ρ = 0) ↔ (b.W ρ).setWidth w = 0 := by
    rw [low_sound]
    constructor
    · intro h
      simpa [BitVec.setWidth_setWidth_of_le _ hw] using congrArg (BitVec.setWidth w) h
    · intro h
      simp [h]
  simp only [divisionResult, NoCompiler.Rel.nf_W, word_ite, Tm.B_br, Tm.W_lit, evalBr, beq_iff_eq]
  simp only [hz]
  split <;> simp

private def divideWord (w : Nat) : Shared.BinOp → Tm → Tm → Option Tm
  | .udiv, a, b => some (divisionResult w b (.rop .divu (low w a) (low w b)))
  | .sdiv, a, b =>
    if w = 32 then some (divisionResult w b (.rwop .divw a b))
    else if w = 64 then some (divisionResult w b (.rop .div a b))
    else none
  | _, _, _ => none

private theorem divideWord_sound {w : Nat} (hw : w ≤ 64) (ρ : Env)
    {op : Shared.BinOp} {a b term : Tm} (h : divideWord w op a b = some term) :
    (term.W ρ).setWidth w = op.eval ((a.W ρ).setWidth w) ((b.W ρ).setWidth w) := by
  unfold divideWord at h
  split at h
  · cases h
    rw [divisionResult_sound hw]
    split
    · rename_i hz
      simp [Shared.BinOp.eval, hz]
    · rename_i hn
      have lowNat (u : Tm) : ((low w u).W ρ).toNat = ((u.W ρ).setWidth w).toNat := by
        rw [low_sound, BitVec.toNat_setWidth, Nat.mod_eq_of_lt
          (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hw))]
      have hnonzero : (low w b).W ρ ≠ 0 := by
        intro hz
        exact hn (BitVec.eq_of_toNat_eq (by simpa [hz] using (lowNat b).symm))
      apply BitVec.eq_of_toNat_eq
      simp only [Tm.W_rop, evalR, rvDivu, hnonzero, ↓reduceIte, BitVec.toNat_setWidth,
        BitVec.toNat_udiv, Shared.BinOp.eval]
      rw [lowNat a, lowNat b, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (BitVec.isLt _))]
      simp only [BitVec.toNat_setWidth]
  · split at h
    · rename_i hw32
      subst w
      cases h
      rw [divisionResult_sound (by decide)]
      split
      · rename_i hz
        simp [Shared.BinOp.eval, hz]
      · rename_i hn
        simp only [Tm.W_rwop, evalRW, w32, rvDiv, hn, ↓reduceIte, Shared.BinOp.eval]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
          decide_eq_true hi, decide_eq_true (show i < 64 by omega), Bool.true_and, ite_eq_left hi]
    · split at h
      · rename_i hw64
        subst w
        cases h
        rw [divisionResult_sound (by decide)]
        simp only [BitVec.setWidth_eq, Tm.W_rop, evalR, rvDiv, Shared.BinOp.eval]
        split <;> simp_all
      · cases h
  · cases h

private def wordBin (w : Nat) (op : Shared.BinOp) (a b : Tm) : Option Tm :=
  match ringOp op with
  | some bop => some (nf (.rop bop a b))
  | none => (divideWord w op a b).orElse fun () =>
      (literalShift w op a b).orElse fun () => registerShift w op a b

private theorem wordBin_sound {w : Nat} (hw : w ≤ 64) (ρ : Env)
    {op : Shared.BinOp} {a b term : Tm} (h : wordBin w op a b = some term) :
    (term.W ρ).setWidth w = op.eval ((a.W ρ).setWidth w) ((b.W ρ).setWidth w) := by
  unfold wordBin at h
  split at h
  · rename_i bop hb
    cases h
    simpa only [NoCompiler.Rel.nf_W, Tm.W_rop] using ringOp_sound hw hb (a.W ρ) (b.W ρ)
  · cases hdiv : divideWord w op a b with
    | some q => exact divideWord_sound hw ρ (by simpa [hdiv, eq_comm] using h)
    | none =>
      cases hshift : literalShift w op a b with
      | none => exact registerShift_sound hw ρ (by simpa [hdiv, hshift] using h)
      | some t => exact literalShift_sound hw ρ (by simpa [hdiv, hshift, eq_comm] using h)

/-- Word terms represent a machine value by their low machine-width bits. The supported
    operations commute with taking those bits, so intermediate terms can stay at width 64. -/
def wordUsing {w : Nat} {R : Type} (reg : R → Option Tm) (pc : Option Tm)
    (flag : FlagBit → Option Tm) :
    VExp w R → Option Tm
  | .lit v => some (.lit (v.zeroExtend 64))
  | .reg r => reg r
  | .pc => pc
  | .bin op a b => (wordUsing reg pc flag a).bind fun x =>
    (wordUsing reg pc flag b).bind fun y => wordBin w op x y
  | .not a => (wordUsing reg pc flag a).map fun t => nf (.rop .xor t (.lit (BitVec.allOnes 64)))
  | .zext bits a => (wordUsing reg pc flag a).map (low (min bits w))
  | .sext bits a => (wordUsing reg pc flag a).map (signedLow (min bits w))
  | .flag f => (flag f).map Tm.b2w

theorem wordUsing_sound {w : Nat} {R A : Type} (hw : w ≤ 64) {ρ : Env}
    {reg : R → Option Tm} {pc : Option Tm} {flag : FlagBit → Option Tm} {s : MState w R A}
    (hreg : ∀ {r u}, reg r = some u → (u.W ρ).setWidth w = s.reg r)
    (hpc : ∀ {u}, pc = some u → (u.W ρ).setWidth w = s.pc)
    (hflag : ∀ {f u}, flag f = some u → u.B ρ = s.flags.get f)
    {e : VExp w R} {term : Tm} (h : wordUsing reg pc flag e = some term) :
    (term.W ρ).setWidth w = e.eval s := by
  induction e generalizing term with
  | lit v =>
    simp only [wordUsing, Option.some.injEq] at h
    subst term
    simp [VExp.eval, Tm.W_lit, BitVec.setWidth_setWidth_of_le _ hw]
  | reg r => exact hreg h
  | pc => exact hpc h
  | bin op a b ha hb =>
    obtain ⟨ta, hta, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tb, htb, h⟩ := Option.bind_eq_some_iff.mp h
    rw [wordBin_sound hw ρ h, ha hta, hb htb]
    rfl
  | not a ih =>
    obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.mp h
    subst term
    simp only [NoCompiler.Rel.nf_W, Tm.W_rop, Tm.W_lit, evalR, BitVec.xor_allOnes,
      BitVec.setWidth_not hw, ih hu, VExp.eval]
  | zext bits a ih =>
    obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.mp h
    subst term
    rw [low_sound, VExp.eval, ← ih hu]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, Nat.lt_min]
  | sext bits a ih =>
    obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.mp h
    subst term
    rw [signedLow_sound ρ u (Nat.min_le_right _ _) hw, VExp.eval, ← ih hu]
    by_cases hb : bits ≤ w
    · rw [Nat.min_eq_left hb, BitVec.setWidth_setWidth_of_le _ hb]
    · have hwb : w ≤ bits := by omega
      rw [Nat.min_eq_right hwb, BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl _),
        BitVec.signExtend_eq_setWidth_of_le _ hwb, BitVec.setWidth_setWidth_of_le _ hwb,
        BitVec.setWidth_eq]
  | flag f =>
    obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.mp h
    subst term
    rw [Tm.W_b2w, hflag hu, VExp.eval]
    cases s.flags.get f <;> simp [bool64, BitVec.setWidth_ofNat_of_le hw]


/-- Evaluate word expressions in a domain that has no symbolic flag values. -/
def word {w : Nat} {R : Type} (reg : R → Option Tm) (pc : Option Tm)
    (e : VExp w R) : Option Tm :=
  wordUsing reg pc (fun _ => none) e

theorem word_sound {w : Nat} {R A : Type} (hw : w ≤ 64) {ρ : Env}
    {reg : R → Option Tm} {pc : Option Tm} {s : MState w R A}
    (hreg : ∀ {r u}, reg r = some u → (u.W ρ).setWidth w = s.reg r)
    (hpc : ∀ {u}, pc = some u → (u.W ρ).setWidth w = s.pc)
    {e : VExp w R} {term : Tm} (h : word reg pc e = some term) :
    (term.W ρ).setWidth w = e.eval s :=
  wordUsing_sound hw hreg hpc (fun hnone => by cases hnone) h

/-- Translate conditions whose word operands use the same low-width interpretation. -/
def condition {w : Nat} {R : Type} (reg : R → Option Tm) (pc : Option Tm)
    (flags : FlagBit → Option Tm) : CExp w R → Option Tm
  | .tt => some (.blit true)
  | .flag f => flags f
  | .eq a b => (wordUsing reg pc flags a).bind fun x =>
    (wordUsing reg pc flags b).map fun y => nf (.br .beq (low w x) (low w y))
  | .ult a b => (wordUsing reg pc flags a).bind fun x =>
    (wordUsing reg pc flags b).map fun y => nf (.br .bltu (low w x) (low w y))
  | .slt a b => (wordUsing reg pc flags a).bind fun x =>
    (wordUsing reg pc flags b).map fun y => nf (.br .blt (signedLow (min w 64) x) (signedLow (min w 64) y))
  | .not c => (condition reg pc flags c).map fun t => nf (.bnot t)
  | .and a b => (condition reg pc flags a).bind fun x =>
    (condition reg pc flags b).map fun y => nf (.ite x y (.blit false))
  | .or a b => (condition reg pc flags a).bind fun x =>
    (condition reg pc flags b).map fun y => nf (.ite x (.blit true) y)

theorem condition_sound {w : Nat} {R A : Type} (hw : w ≤ 64) {ρ : Env}
    {reg : R → Option Tm} {pc : Option Tm} {flags : FlagBit → Option Tm} {s : MState w R A}
    (hreg : ∀ {r u}, reg r = some u → (u.W ρ).setWidth w = s.reg r)
    (hpc : ∀ {u}, pc = some u → (u.W ρ).setWidth w = s.pc)
    (hflag : ∀ {f u}, flags f = some u → u.B ρ = s.flags.get f)
    {c : CExp w R} {term : Tm} (h : condition reg pc flags c = some term) :
    term.B ρ = c.eval s := by
  induction c generalizing term with
  | tt => cases h; rfl
  | flag f => exact hflag h
  | not c ih =>
    obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.mp h
    subst term
    simp only [NoCompiler.Rel.nf_B, Tm.B_bnot, CExp.eval, ih hu]
  | eq a b =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    subst term
    simp only [NoCompiler.Rel.nf_B, Tm.B_br, evalBr, low_sound, CExp.eval,
      wordUsing_sound hw hreg hpc hflag hx, wordUsing_sound hw hreg hpc hflag hy]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    constructor
    · intro h
      simpa [BitVec.setWidth_setWidth_of_le _ hw] using congrArg (BitVec.setWidth w) h
    · intro h
      rw [h]
  | ult a b =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    subst term
    simp only [NoCompiler.Rel.nf_B, Tm.B_br, evalBr, low_sound, CExp.eval,
      wordUsing_sound hw hreg hpc hflag hx, wordUsing_sound hw hreg hpc hflag hy,
      BitVec.ult, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
        (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) hw))]
  | slt a b =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    subst term
    have hx' := signedLow_sound ρ x hw (Nat.le_refl 64)
    have hy' := signedLow_sound ρ y hw (Nat.le_refl 64)
    simp only [BitVec.setWidth_eq] at hx' hy'
    simp only [NoCompiler.Rel.nf_B, Tm.B_br, evalBr, CExp.eval, Nat.min_eq_left hw, hx', hy',
      wordUsing_sound hw hreg hpc hflag hx, wordUsing_sound hw hreg hpc hflag hy, BitVec.slt,
      BitVec.toInt_signExtend_of_le hw]
  | and a b ha hb =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    subst term
    rw [NoCompiler.Rel.nf_B]
    change (if x.B ρ then y.eval ρ else NoCompiler.Rel.V.b false).B = (a.eval s && b.eval s)
    rw [← ha hx, ← hb hy]
    cases x.B ρ <;> rfl
  | or a b ha hb =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    subst term
    rw [NoCompiler.Rel.nf_B]
    change (if x.B ρ then NoCompiler.Rel.V.b true else y.eval ρ).B = (a.eval s || b.eval s)
    rw [← ha hx, ← hb hy]
    cases x.B ρ <;> rfl

end NoCompiler.Generic.Rel
