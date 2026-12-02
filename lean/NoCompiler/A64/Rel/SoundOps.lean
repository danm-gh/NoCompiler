import NoCompiler.A64.Rel.SoundStep

/-!
The operand and result terms of the AArch64 symbolic step against upstream's evaluator: each lemma
says a term's value is the word upstream computes (exactly, or in its low 32 bits, `WEq`).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-! ## The pc -/

theorem rep_pc {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (q : Option Word) (v : Word)
    (hq : match q with | some p => v = p | none => v = ρ.w 30) :
    Rep ρ { σ with pc := q } { s with pc := v } := by
  obtain ⟨_, hl, hr, hf, hm⟩ := h
  exact ⟨by cases q <;> exact hq, hl, hr, hf, hm⟩

theorem rep_advance {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {p : Word}
    (hp : s.pc = p) : Rep ρ { σ with pc := some (p + 4) } s.advancePC :=
  rep_pc h _ _ (by simp [hp])

theorem rep_setPC {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (p : Word) :
    Rep ρ { σ with pc := some p } (s.setPC p) := rep_pc h _ _ rfl

theorem rep_setMem {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {M : Tm} {m : Memory}
    (hm : M.M ρ = view m) : Rep ρ { σ with mem := M } (s.setMem m) := by
  obtain ⟨hp, hl, hr, hf, _, hv⟩ := h
  exact ⟨hp, hl, hr, hf, hm.symm, hv⟩

/-! ## Words at a width -/

theorem WEq.of_eq {w : Width} {a b : Word} (h : a = b) : WEq w a b := by subst h; exact WEq.rfl' w a

theorem weq_w32 {w : Width} {a b : Word} (h : WEq w a b) : a.setWidth 32 = b.setWidth 32 := by
  cases w
  · exact h
  · simp only [WEq] at h; rw [h]

theorem setWidth32_zext (y : BitVec 32) : (y.setWidth 64).setWidth 32 = y := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

theorem setWidth32_sext (y : BitVec 32) : (y.signExtend 64).setWidth 32 = y := by
  ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

theorem setWidth32_add (a b : Word) : (a + b).setWidth 32 = a.setWidth 32 + b.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add]

theorem setWidth32_sub (a b : Word) : (a - b).setWidth 32 = a.setWidth 32 - b.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_sub]; omega

theorem setWidth32_mul (a b : Word) : (a * b).setWidth 32 = a.setWidth 32 * b.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_mul, Nat.mul_mod]

theorem setWidth32_and (a b : Word) : (a &&& b).setWidth 32 = a.setWidth 32 &&& b.setWidth 32 := by
  ext i hi; simp

theorem setWidth32_or (a b : Word) : (a ||| b).setWidth 32 = a.setWidth 32 ||| b.setWidth 32 := by
  ext i hi; simp

theorem setWidth32_xor (a b : Word) : (a ^^^ b).setWidth 32 = a.setWidth 32 ^^^ b.setWidth 32 := by
  ext i hi; simp

theorem setWidth32_not (a : Word) : (~~~a).setWidth 32 = ~~~(a.setWidth 32) := by
  ext i hi; simp

/-- The low word of a binary operation that commutes with truncation. -/
theorem weq_bin {w : Width} {f : Word → Word → Word} {g : BitVec 32 → BitVec 32 → BitVec 32}
    (hf : ∀ a b, (f a b).setWidth 32 = g (a.setWidth 32) (b.setWidth 32)) {a b x y : Word}
    (ha : WEq w a x) (hb : WEq w b y) : WEq w (f a b) (f x y) := by
  cases w
  · simp only [WEq] at ha hb ⊢; rw [hf, hf, ha, hb]
  · simp only [WEq] at ha hb ⊢; rw [ha, hb]

theorem weq_add {w : Width} {a b x y : Word} (ha : WEq w a x) (hb : WEq w b y) :
    WEq w (a + b) (x + y) := weq_bin (g := (· + ·)) setWidth32_add ha hb
theorem weq_sub {w : Width} {a b x y : Word} (ha : WEq w a x) (hb : WEq w b y) :
    WEq w (a - b) (x - y) := weq_bin (g := (· - ·)) setWidth32_sub ha hb
theorem weq_mul {w : Width} {a b x y : Word} (ha : WEq w a x) (hb : WEq w b y) :
    WEq w (a * b) (x * y) := weq_bin (g := (· * ·)) setWidth32_mul ha hb
theorem weq_and {w : Width} {a b x y : Word} (ha : WEq w a x) (hb : WEq w b y) :
    WEq w (a &&& b) (x &&& y) := weq_bin (g := (· &&& ·)) setWidth32_and ha hb
theorem weq_or {w : Width} {a b x y : Word} (ha : WEq w a x) (hb : WEq w b y) :
    WEq w (a ||| b) (x ||| y) := weq_bin (g := (· ||| ·)) setWidth32_or ha hb
theorem weq_xor {w : Width} {a b x y : Word} (ha : WEq w a x) (hb : WEq w b y) :
    WEq w (a ^^^ b) (x ^^^ y) := weq_bin (g := (· ^^^ ·)) setWidth32_xor ha hb
theorem weq_not {w : Width} {a x : Word} (ha : WEq w a x) : WEq w (~~~a) (~~~x) := by
  cases w
  · simp only [WEq] at ha ⊢; rw [setWidth32_not, setWidth32_not, ha]
  · simp only [WEq] at ha ⊢; rw [ha]

theorem weq_trans {w : Width} {a b c : Word} (h1 : WEq w a b) (h2 : WEq w b c) : WEq w a c := by
  cases w
  · exact h1.trans h2
  · exact h1.trans h2

theorem weq_symm {w : Width} {a b : Word} (h : WEq w a b) : WEq w b a := by
  cases w
  · exact h.symm
  · exact h.symm

/-- A 32-bit write of the low word, zero-extended (`writeReg .W32`). -/
theorem weq_zext {a : Word} : WEq .W32 a ((a.truncate 32).zeroExtend 64) := by
  show a.setWidth 32 = ((a.setWidth 32).setWidth 64).setWidth 32
  rw [setWidth32_zext]

/-- A register read at a width, as a term: its low word (32 bits) or itself. -/
theorem rd64_weq {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width) (r : Arm64.Reg) :
    WEq w ((rd64 σ r).W ρ) (s.readReg w r) := by
  rw [rd64_W h]
  cases w
  · show (s.readReg64 r).setWidth 32 = (((s.readReg64 r).setWidth 32).setWidth 64).setWidth 32
    rw [setWidth32_zext]
  · rfl

/-! ## Shifted and extended operands -/

theorem setWidth32_shl (a : Word) (n : Nat) : (a <<< n).setWidth 32 = a.setWidth 32 <<< n := by
  ext i hi; simp [BitVec.getElem_shiftLeft]

theorem setWidth32_zext_shr (a : BitVec 32) (n : Nat) :
    ((a.setWidth 64) >>> n).setWidth 32 = a >>> n := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getElem_ushiftRight, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth]
  by_cases h : n + i < 32
  · simp; intro; omega
  · simp; intro h'; rw [BitVec.getLsbD_of_ge _ _ (by omega)] at h'; cases h'

theorem shiftT_weq (ρ : Env) (w : Width) (t : Tm) (op : ShiftType) (amt : Nat) {x : Word}
    (hx : WEq w (t.W ρ) x) : WEq w ((shiftT w t op amt).W ρ) (shiftVal w x op amt) := by
  cases w
  · simp only [WEq] at hx
    cases op
    · simp only [shiftT, W_nfSh, evalSh, shiftVal, shift32, WEq, setWidth32_zext,
        BitVec.truncate_eq_setWidth, setWidth32_shl, hx]
    · simp only [shiftT, W_nfSh, evalSh, shiftVal, shift32, WEq, setWidth32_zext,
        BitVec.truncate_eq_setWidth, zx32T_W, setWidth32_zext_shr, hx]
    all_goals
      simp only [shiftT, W_nfShW, evalShW, shiftVal, shift32, WEq, setWidth32_zext,
        setWidth32_sext, BitVec.truncate_eq_setWidth, hx]
  · simp only [WEq] at hx
    subst hx
    cases op <;> simp only [shiftT, W_nfSh, evalSh, shiftVal, shift64, WEq]

theorem toNat_and_mask (x : Word) (k : Nat) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
    Nat.and_two_pow_sub_one_eq_mod]

theorem extT_W (ρ : Env) (t : Tm) (ext : ExtendType) :
    (extT t ext).W ρ = match ext with
      | .UXTB => ((t.W ρ).truncate 8).zeroExtend 64
      | .UXTH => ((t.W ρ).truncate 16).zeroExtend 64
      | .UXTW => ((t.W ρ).truncate 32).zeroExtend 64
      | .UXTX => t.W ρ
      | .SXTB => ((t.W ρ).truncate 8).signExtend 64
      | .SXTH => ((t.W ρ).truncate 16).signExtend 64
      | .SXTW => ((t.W ρ).truncate 32).signExtend 64
      | .SXTX => t.W ρ := by
  cases ext
  · simp only [extT, nf_W, Tm.W_rop, evalR, Tm.W_lit]
    apply BitVec.eq_of_toNat_eq
    rw [show (255 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, toNat_and_mask _ 8 (by decide)]
    simp [BitVec.toNat_setWidth]; omega
  · simp only [extT, nf_W, Tm.W_rop, evalR, Tm.W_lit]
    apply BitVec.eq_of_toNat_eq
    rw [show (65535 : Word) = BitVec.ofNat 64 (2 ^ 16 - 1) from rfl, toNat_and_mask _ 16 (by decide)]
    simp [BitVec.toNat_setWidth]; omega
  · simp only [extT, zx32T_W, BitVec.truncate_eq_setWidth]
  · rfl
  · simp only [extT, nf_W, Tm.W_uop, evalU]
  · simp only [extT, nf_W, Tm.W_uop, evalU]
  · simp only [extT, sx32T_W, BitVec.truncate_eq_setWidth]
  · rfl

theorem extendT_weq {ρ : Env} (w : Width) (t : Tm) (ext : ExtendType) (amt : Nat) :
    WEq w ((extendT t ext amt).W ρ) (extendVal w (t.W ρ) ext amt) := by
  have e : (extendT t ext amt).W ρ = (extT t ext).W ρ <<< amt := by
    simp only [extendT, nf_W, Tm.W_sh, evalSh]
  rw [e, extT_W]
  cases w
  · show _ = ((_ : Word).truncate 32 |>.zeroExtend 64).setWidth 32
    rw [BitVec.truncate_eq_setWidth, setWidth32_zext]
    cases ext <;> rfl
  · cases ext <;> rfl

end NoCompiler.A64.Rel
