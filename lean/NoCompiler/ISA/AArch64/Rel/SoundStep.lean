import NoCompiler.ISA.AArch64.Rel.Exec
import NoCompiler.ISA.AArch64.Rel.Lemmas
import NoCompiler.Rel.Checker.Gen.Sound

/-!
The AArch64 symbolic step represents the machine step (`sym_sound`): AArch64 as a machine of the
generic relational checker (`mach`), and each instruction class's terms evaluated against
upstream's evaluator.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-- The flag conditions the symbolic state's slots 32 to 38 stand for. -/
def flagOf (ps : PState) : Nat → Bool
  | 0 => ps.n | 1 => ps.z | 2 => ps.c | 3 => ps.v
  | 4 => ps.n != ps.v | 5 => ps.c && !ps.z | 6 => !ps.z && ps.n == ps.v
  | _ => false

/-- Registers in the certificate's numbering: x0 to x30, and 31 is sp. -/
def regN (s : Arm64.State) (r : Nat) : Word := if h : r < 32 then A64.reg s ⟨r, h⟩ else 0

/-- The uninterpreted functions' meaning (`fpK`, Exec.lean): upstream's floating-point
    operations, single precision on the operands' low 32 bits, the result zero-extended. -/
def fpU (k : Nat) (a b c : Word) : Word :=
  let dbl : Bool := (k / 16) % 2 == 1
  let f := k / 32
  let s (x : Word) : BitVec 32 := x.truncate 32
  match k % 16 with
  | 1 => if dbl then evalFp2Op64 (BitVec.ofNat 4 f) a b
    else (evalFp2Op32 (BitVec.ofNat 4 f) (s a) (s b)).zeroExtend 64
  | 2 => if dbl then evalFp3Op64 (f % 2 == 1) (f / 2 % 2 == 1) a b c
    else (evalFp3Op32 (f % 2 == 1) (f / 2 % 2 == 1) (s a) (s b) (s c)).zeroExtend 64
  | 3 => if dbl then evalFp1Op64 (BitVec.ofNat 6 f) a
    else (evalFp1Op32 (BitVec.ofNat 6 f) (s a)).zeroExtend 64
  | 4 => evalFpCvt32To64 (s a)
  | 5 => (evalFpCvt64To32 a).zeroExtend 64
  | 6 => bool64 (flagOf (if dbl then evalFpCmp64 (f % 2 == 1) a b else evalFpCmp32 (f % 2 == 1) (s a) (s b))
      (f / 2))
  | 7 =>
    let u : Bool := f % 2 == 1
    let rmode := BitVec.ofNat 2 (f / 2 % 4)
    match f / 8 % 2 == 1, dbl with
    | false, false => (evalFpToInt32_32 u rmode (s a)).zeroExtend 64
    | true, false => evalFpToInt64_32 u rmode (s a)
    | false, true => (evalFpToInt32_64 u rmode a).zeroExtend 64
    | true, true => evalFpToInt64_64 u rmode a
  | 8 =>
    let u : Bool := f % 2 == 1
    match f / 2 % 2 == 1, dbl with
    | false, false => (evalIntToFp32_32 u (s a)).zeroExtend 64
    | true, false => (evalIntToFp32_64 u a).zeroExtend 64
    | false, true => evalIntToFp64_32 u (s a)
    | true, true => evalIntToFp64_64 u a
  | _ => 0

/-- AArch64, as the generic checker's soundness proof sees it. -/
def mach : Rel.Gen.Mach where
  S := Arm64.State
  step c := A64.Step c Perm.top
  inDom := Shared.Dom.mem
  pc s := s.pc
  live s := s.status = .Running
  reg := regN
  nB := 7
  flag s k := flagOf s.pstate k
  mem s := A64.mem s
  setPc s p := s.setPC p
  setPc_pc _ _ _ := rfl
  setPc_live _ _ := Iff.rfl
  setPc_reg _ _ _ := rfl
  setPc_mem _ _ := rfl
  xrep := VRep
  xw := vxw
  xrep_init := fun ρ regs s _ h => VRep.init ρ regs s h
  setPc_xrep _ _ _ _ := Iff.rfl
  setPc_xw _ _ _ := rfl
  setPc_xinit _ _ := Iff.rfl
  uf := fpU

abbrev Rep (ρ : Env) (σ : Side) (s : Arm64.State) : Prop := Rel.Gen.Rep mach 30 ρ σ s

theorem regN_lt (s : Arm64.State) {r : Nat} (h : r < 31) :
    regN s r = s.regs.read (BitVec.ofNat 5 r) := by
  simp [regN, A64.reg, show r < 32 by omega, h]

theorem regN_31 (s : Arm64.State) : regN s 31 = s.sp := by simp [regN, A64.reg]

theorem Rep.reg {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {r : Nat} (hr : r < 32) :
    (σ.regs r).W ρ = regN s r := (h.2.2.1 r hr).symm

theorem Rep.pcEq {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word} (h : Rep ρ σ s)
    (hp : σ.pc = some p) : s.pc = p := by
  have := h.1; rw [hp] at this; exact this

theorem Rep.memEq {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) :
    σ.mem.M ρ = view s.mem := h.2.2.2.2.1.symm

theorem Rep.vrep {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) : VRep ρ σ.regs s :=
  h.2.2.2.2.2

theorem rd64_W {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (r : Arm64.Reg) :
    (rd64 σ r).W ρ = s.readReg64 r := by
  cases r with
  | gpr i =>
    simp only [rd64, State.readReg64]
    split
    · rename_i hi
      have hne : (i == 31#5) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; subst e; simp at hi
      rw [h.reg (by omega), regN_lt s hi, hne]; simp
    · rename_i hi
      have : i = 31#5 := by apply BitVec.eq_of_toNat_eq; have := i.isLt; simp; omega
      subst this; simp [Tm.W_lit]
  | sp => simp only [rd64, State.readReg64]; rw [h.reg (by omega), regN_31]
  | xzr => simp [rd64, State.readReg64, Tm.W_lit]

/-- The registers of `s.writeReg64 r v`, in the certificate's numbering. -/
theorem regN_writeReg64 (s : Arm64.State) (r : Arm64.Reg) (v : Word) (q : Nat) (hq : q < 32) :
    regN (s.writeReg64 r v) q =
      match r with
      | .gpr i => if i.toNat < 31 ∧ q = i.toNat then v else regN s q
      | .sp => if q = 31 then v else regN s q
      | .xzr => regN s q := by
  cases r with
  | gpr i =>
    simp only [State.writeReg64]
    by_cases hi : i.toNat < 31
    · have hne : (i == 31#5) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; subst e; simp at hi
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hi, true_and]
      by_cases hq31 : q < 31
      · rw [regN_lt _ hq31, regN_lt _ hq31]
        simp only [RegFile.read, RegFile.write]
        by_cases e : q = i.toNat
        · subst e; simp
        · have : BitVec.ofNat 5 q ≠ i := by
            intro h'; apply e; rw [← h']; simp; omega
          rw [if_neg this, if_neg e]
      · have hq' : q = 31 := by omega
        subst hq'
        rw [regN_31, regN_31, if_neg (by omega)]
    · have : i = 31#5 := by apply BitVec.eq_of_toNat_eq; have := i.isLt; simp; omega
      subst this
      simp only [beq_self_eq_true, ↓reduceIte]
      simp
  | sp =>
    by_cases hq31 : q < 31
    · rw [regN_lt _ hq31, regN_lt _ hq31, if_neg (by omega)]; rfl
    · have hq' : q = 31 := by omega
      subst hq'; rw [regN_31, regN_31]; simp [State.writeReg64]
  | xzr => simp [State.writeReg64]

theorem rep_wr64 {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (r : Arm64.Reg) {t : Tm}
    {v : Word} (ht : t.W ρ = v) : Rep ρ (wr64 σ r t) (s.writeReg64 r v) := by
  obtain ⟨hp, hl, hr, hf, hm, hv⟩ := h
  have hpc : (wr64 σ r t).pc = σ.pc := by cases r <;> simp only [wr64] <;> (try split) <;> rfl
  have hmem : (wr64 σ r t).mem = σ.mem := by cases r <;> simp only [wr64] <;> (try split) <;> rfl
  have hhi : ∀ k, 32 ≤ k → (wr64 σ r t).regs k = σ.regs k := by
    intro k hk
    cases r <;> simp only [wr64] <;> (try split) <;> simp [Rel.Gen.set] <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc]; cases r <;> exact hp
  · cases r <;> exact hl
  · intro q hq
    show regN (s.writeReg64 r v) q = _
    rw [regN_writeReg64 s r v q hq]
    cases r with
    | gpr i =>
      simp only [wr64, Rel.Gen.get]
      by_cases hi : i.toNat < 31
      · simp only [hi, ↓reduceIte, true_and, Rel.Gen.set]
        by_cases e : q = i.toNat
        · simp [e, ht]
        · simp only [e, ↓reduceIte]; exact hr q hq
      · simp only [hi, false_and, ↓reduceIte]; exact hr q hq
    | sp =>
      simp only [wr64, Rel.Gen.get, Rel.Gen.set]
      by_cases e : q = 31
      · simp [e, ht]
      · simp only [e, ↓reduceIte]; exact hr q hq
    | xzr => exact hr q hq
  · intro k hk hb
    simp only [Rel.Gen.get, hhi (32 + k) (by omega)] at hb ⊢
    have := hf k hk hb
    cases r <;> exact this
  · refine ⟨?_, hv.congr (fun k hk => hhi k (by omega)) (by cases r <;> rfl)⟩
    rw [hmem]; cases r <;> exact hm

/-! ## Words -/

theorem bool64_zx (b : Bool) : ((bool64 b).setWidth 32).setWidth 64 = bool64 b := by
  cases b <;> decide

theorem stripWith_low (ρ : Env) {f : Tm → LinW}
    (hl : ∀ t, ((f t).eval ρ).setWidth 32 = (t.W ρ).setWidth 32) (l : LinW) :
    ((stripWith f l).eval ρ).setWidth 32 = (l.eval ρ).setWidth 32 := by
  have key : ∀ ts : List (Word × Tm),
      ((ts.foldr (fun t acc => acc.add ((f t.2).smul t.1)) (LinW.lit l.c)).eval ρ).setWidth 32 =
        (l.c + LinW.evalT ρ ts).setWidth 32 := by
    intro ts
    induction ts with
    | nil => simp [LinW.evalT]
    | cons t r ih =>
      rw [List.foldr_cons, LinW.eval_add, LinW.eval_smul, sw32_add, ih, sw32_mul, hl,
        ← sw32_mul, ← sw32_add, LinW.evalT]
      congr 1; grind
  unfold stripWith
  exact key l.ts

theorem low32X_eval (ρ : Env) (t : Tm) : ((low32X t).eval ρ).setWidth 32 = (t.W ρ).setWidth 32 := by
  unfold low32X; split
  · rw [lin_eval]; simp only [Tm.W_rop, Tm.W_lit, evalR]; exact (sw32_mask _).symm
  · rw [lin_eval]; simp only [Tm.W_rop, Tm.W_lit, evalR]; rw [BitVec.and_comm]; exact (sw32_mask _).symm
  · simp

theorem low32M_eval (ρ : Env) (n : Nat) (t : Tm) :
    ((low32M n t).eval ρ).setWidth 32 = (t.W ρ).setWidth 32 := by
  unfold low32M; split
  · rename_i m a b
    have hs : ∀ l, ((stripWith low32X l).eval ρ).setWidth 32 = (l.eval ρ).setWidth 32 :=
      stripWith_low ρ (low32X_eval ρ)
    have ha := hs (lin a)
    have hb := hs (lin b)
    rw [lin_eval, ← LinW.W_toTm] at ha hb
    have e2 : (Tm.rop .mul (order (stripWith low32X (lin a)).toTm (stripWith low32X (lin b)).toTm).1
        (order (stripWith low32X (lin a)).toTm (stripWith low32X (lin b)).toTm).2).W ρ =
        (stripWith low32X (lin a)).toTm.W ρ * (stripWith low32X (lin b)).toTm.W ρ :=
      order_cases (P := fun x y => (Tm.rop .mul x y).W ρ =
          (stripWith low32X (lin a)).toTm.W ρ * (stripWith low32X (lin b)).toTm.W ρ)
        (by simp [Tm.W_rop, evalR]) (by simp [Tm.W_rop, evalR, BitVec.mul_comm])
    rw [LinW.eval_atom, e2]; simp only [Tm.W_rop, evalR, sw32_mul, ha, hb]
  · exact low32F_eval ρ _ _

theorem strip32M_eval (ρ : Env) (l : LinW) :
    ((strip32M l).eval ρ).setWidth 32 = (l.eval ρ).setWidth 32 :=
  stripWith_low ρ (low32M_eval ρ 2) l

theorem zx32T_W (ρ : Env) (t : Tm) : (zx32T t).W ρ = ((t.W ρ).setWidth 32).setWidth 64 := by
  unfold zx32T
  split
  · simp only [Tm.W_b2w, bool64_zx]
  rw [nf_W]
  simp only [Tm.W_rop, evalR, LinW.W_toTm, Tm.W_lit, mask32]
  have h := strip32M_eval ρ (lin t)
  rw [lin_eval] at h
  apply BitVec.eq_of_toNat_eq
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at h' ⊢
  rw [BitVec.toNat_and]
  simp only [Nat.reducePow]
  rw [show (4294967295 : Word).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    h']
  have := (t.W ρ).isLt
  omega

theorem sx32T_W (ρ : Env) (t : Tm) : (sx32T t).W ρ = ((t.W ρ).setWidth 32).signExtend 64 := by
  unfold sx32T
  rw [nf_W]
  simp [Tm.W_rwop, evalRW, w32, Tm.W_lit]

theorem rdW_W {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width) (r : Arm64.Reg) :
    (rdW σ w r).W ρ = s.readReg w r := by
  cases w
  · simp only [rdW, State.readReg, State.readReg32, zx32T_W, rd64_W h]
  · simp only [rdW, State.readReg, rd64_W h]

/-- Two words agree at a width: all 64 bits, or the low word. -/
def WEq : Width → Word → Word → Prop
  | .W64, a, b => a = b
  | .W32, a, b => a.setWidth 32 = b.setWidth 32

theorem WEq.rfl' (w : Width) (a : Word) : WEq w a a := by cases w <;> rfl

theorem rep_wrW {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width) (r : Arm64.Reg)
    {t : Tm} {v : Word} (ht : WEq w (t.W ρ) v) : Rep ρ (wrW σ w r t) (s.writeReg w r v) := by
  cases w
  · simp only [wrW, State.writeReg]
    apply rep_wr64 h
    rw [zx32T_W]
    simp only [WEq] at ht
    rw [ht]
  · exact rep_wr64 h r ht

/-! ## Normal forms, evaluated -/

@[simp] theorem B_nfBr (ρ : Env) (op : BrOp) (a b : Tm) :
    (nfBr op a b).B ρ = evalBr op (a.W ρ) (b.W ρ) := by rw [Tm.B, nfBr_eval]; rfl
@[simp] theorem B_nfNot (ρ : Env) (c : Tm) : (nfNot c).B ρ = !(c.B ρ) := by
  rw [Tm.B, nfNot_eval]; rfl
theorem eval_nfIte (ρ : Env) (c a b : Tm) :
    (nfIte c a b).eval ρ = if c.B ρ then a.eval ρ else b.eval ρ := by
  rw [nfIte_eval]; rfl
@[simp] theorem B_nfIte (ρ : Env) (c a b : Tm) :
    (nfIte c a b).B ρ = if c.B ρ then a.B ρ else b.B ρ := by
  rw [Tm.B, eval_nfIte]; split <;> rfl
@[simp] theorem W_nfIte (ρ : Env) (c a b : Tm) :
    (nfIte c a b).W ρ = if c.B ρ then a.W ρ else b.W ρ := by
  rw [Tm.W, eval_nfIte]; split <;> rfl
@[simp] theorem W_nfSh (ρ : Env) (op : ShOp) (a : Tm) (n : Nat) :
    (nfSh op a n).W ρ = evalSh op (a.W ρ) n := by rw [Tm.W, nfSh_eval]; rfl
@[simp] theorem W_nfShW (ρ : Env) (op : ShWOp) (a : Tm) (n : Nat) :
    (nfShW op a n).W ρ = evalShW op (a.W ρ) n := by rw [Tm.W, nfShW_eval]; rfl
@[simp] theorem B_asB (ρ : Env) (t : Tm) : (asB t).B ρ = t.B ρ := by
  unfold asB
  split
  · rfl
  · simp only [Tm.B, Tm.eval, evalBr, Tm.W_lit]
    show (bool64 (t.B ρ) == 1) = t.B ρ
    cases t.B ρ <;> rfl
@[simp] theorem B_andB (ρ : Env) (a b : Tm) : (andB a b).B ρ = (a.B ρ && b.B ρ) := by
  simp only [andB, B_asB, B_nfIte, Tm.B_blit]; cases a.B ρ <;> simp
@[simp] theorem B_xorB (ρ : Env) (a b : Tm) : (xorB a b).B ρ = (a.B ρ ^^ b.B ρ) := by
  simp only [xorB, B_asB, B_nfIte, B_nfNot]; cases a.B ρ <;> simp

/-! ## Flags -/

/-- A flag slot's term says the flag's value, if it is a condition. -/
def FlOk (ρ : Env) (t : Tm) (b : Bool) : Prop := t.isB = true → t.B ρ = b

theorem rep_setFl {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (ps : PState)
    {n z c v lt hi gt : Tm} (hn : FlOk ρ n ps.n) (hz : FlOk ρ z ps.z) (hc : FlOk ρ c ps.c)
    (hv : FlOk ρ v ps.v) (hlt : FlOk ρ lt (ps.n != ps.v)) (hhi : FlOk ρ hi (ps.c && !ps.z))
    (hgt : FlOk ρ gt (!ps.z && ps.n == ps.v)) :
    Rep ρ (setFl σ n z c v lt hi gt) (s.setPState ps) := by
  obtain ⟨hp, hl, hr, _, hm, hv⟩ := h
  refine ⟨hp, hl, ?_, ?_, hm, hv.congr (fun k hk => by
    simp only [setFl, slotN, slotZ, slotC, slotV, slotLT, slotHI, slotGT]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]) rfl⟩
  · intro q hq
    have := hr q hq
    simp only [Rel.Gen.get, setFl, slotN, slotZ, slotC, slotV, slotLT, slotHI, slotGT] at this ⊢
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact this
  · intro k hk hb
    simp only [Rel.Gen.get, setFl, slotN, slotZ, slotC, slotV, slotLT, slotHI, slotGT] at hb ⊢
    show _ = flagOf ps k
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      have : k < 7 := hk
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [flagOf, FlOk]

theorem toNat_inj {w : Nat} {x y : BitVec w} : x.toNat = y.toNat ↔ x = y :=
  ⟨BitVec.eq_of_toNat_eq, fun h => h ▸ rfl⟩
theorem toInt_inj {w : Nat} {x y : BitVec w} : x.toInt = y.toInt ↔ x = y :=
  ⟨BitVec.eq_of_toInt_eq, fun h => h ▸ rfl⟩
theorem beq_nat {w : Nat} (x y : BitVec w) : (x == y) = decide (x.toNat = y.toNat) := by
  by_cases e : x = y
  · subst e; simp
  · rw [beq_eq_false_iff_ne.2 e]; simp [toNat_inj, e]
theorem beq_int {w : Nat} (x y : BitVec w) : (x == y) = decide (x.toInt = y.toInt) := by
  by_cases e : x = y
  · subst e; simp
  · rw [beq_eq_false_iff_ne.2 e]; simp [toInt_inj, e]
theorem slt_zero (x : Word) : x.slt 0 = x.msb := by
  rw [BitVec.slt, BitVec.msb_eq_toInt]; simp

theorem sub_flags (x y : Word) :
    let ps := (AddWithCarry64 x (~~~y) true).2
    ps.n = (x - y).slt 0 ∧ ps.z = (x == y) ∧ ps.c = !(x.ult y) ∧ (ps.n != ps.v) = x.slt y ∧
      (ps.c && !ps.z) = y.ult x ∧ (!ps.z && ps.n == ps.v) = y.slt x := by
  intro ps
  have hn : ps.n = (x - y).slt 0 := by rw [slt_zero, ← awc64_sub x y, awc64_n]
  have hz : ps.z = (x == y) := by
    show (AddWithCarry64 x (~~~y) true).2.z = _
    rw [awc64_z, awc64_sub, beq_nat, beq_nat]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := x.isLt; have := y.isLt
    apply decide_eq_decide.2; omega
  have hc : ps.c = !(x.ult y) := by
    show (AddWithCarry64 x (~~~y) true).2.c = _
    rw [sub64_c, BitVec.ult]; cases h : decide (x.toNat < y.toNat) <;> simp_all <;> omega
  have hnv : (ps.n != ps.v) = x.slt y := by
    show ((AddWithCarry64 x (~~~y) true).2.n != (AddWithCarry64 x (~~~y) true).2.v) = _
    rw [sub64_nv, BitVec.slt]
  refine ⟨hn, hz, hc, hnv, ?_, ?_⟩
  · rw [hc, hz, BitVec.ult, BitVec.ult, beq_nat]
    cases h1 : decide (x.toNat < y.toNat) <;> cases h2 : decide (x.toNat = y.toNat) <;>
      cases h3 : decide (y.toNat < x.toNat) <;> simp_all <;> omega
  · have e1 : (ps.n == ps.v) = !(x.slt y) := by rw [← hnv]; cases ps.n <;> cases ps.v <;> rfl
    rw [e1, hz, BitVec.slt, BitVec.slt, beq_int]
    cases h1 : decide (x.toInt < y.toInt) <;> cases h2 : decide (x.toInt = y.toInt) <;>
      cases h3 : decide (y.toInt < x.toInt) <;> simp_all <;> omega

theorem sub32_flags (x y : BitVec 32) :
    let ps := (AddWithCarry32 x (~~~y) true).2
    ps.n = (x - y).msb ∧ ps.z = (x == y) ∧ ps.c = !(x.ult y) ∧
      (ps.n != ps.v) = decide (x.toInt < y.toInt) ∧
      (ps.c && !ps.z) = y.ult x ∧ (!ps.z && ps.n == ps.v) = decide (y.toInt < x.toInt) := by
  intro ps
  have hn : ps.n = (x - y).msb := by rw [← awc32_sub x y, awc32_n]
  have hz : ps.z = (x == y) := by
    show (AddWithCarry32 x (~~~y) true).2.z = _
    rw [awc32_z, awc32_sub, beq_nat, beq_nat]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := x.isLt; have := y.isLt
    apply decide_eq_decide.2; omega
  have hc : ps.c = !(x.ult y) := by
    show (AddWithCarry32 x (~~~y) true).2.c = _
    rw [sub32_c, BitVec.ult]; cases h : decide (x.toNat < y.toNat) <;> simp_all <;> omega
  have hnv : (ps.n != ps.v) = decide (x.toInt < y.toInt) := by
    show ((AddWithCarry32 x (~~~y) true).2.n != (AddWithCarry32 x (~~~y) true).2.v) = _
    rw [sub32_nv]
  refine ⟨hn, hz, hc, hnv, ?_, ?_⟩
  · rw [hc, hz, BitVec.ult, BitVec.ult, beq_nat]
    cases h1 : decide (x.toNat < y.toNat) <;> cases h2 : decide (x.toNat = y.toNat) <;>
      cases h3 : decide (y.toNat < x.toNat) <;> simp_all <;> omega
  · have e1 : (ps.n == ps.v) = !(decide (x.toInt < y.toInt)) := by
      rw [← hnv]; cases ps.n <;> cases ps.v <;> rfl
    rw [e1, hz, beq_int]
    cases h1 : decide (x.toInt < y.toInt) <;> cases h2 : decide (x.toInt = y.toInt) <;>
      cases h3 : decide (y.toInt < x.toInt) <;> simp_all <;> omega

theorem slt_zero32 (x : BitVec 32) : (x.signExtend 64).slt 0 = x.msb := by
  rw [BitVec.slt, BitVec.msb_eq_toInt, BitVec.toInt_signExtend_of_le (by omega)]; simp

theorem toInt_sext32 (x : BitVec 32) : (x.signExtend 64).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by omega)

theorem toNat_zext32 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  simp [BitVec.toNat_setWidth]; omega

theorem zext32_beq (u v : BitVec 32) : (u.setWidth 64 == v.setWidth 64) = (u == v) := by
  rw [beq_nat, beq_nat, toNat_zext32, toNat_zext32]

theorem zext32_ult (u v : BitVec 32) : (u.setWidth 64).ult (v.setWidth 64) = u.ult v := by
  simp only [BitVec.ult, toNat_zext32]

theorem sext32_slt (u v : BitVec 32) :
    (u.signExtend 64).slt (v.signExtend 64) = decide (u.toInt < v.toInt) := by
  simp only [BitVec.slt, toInt_sext32]

theorem xor_v (n v lt : Bool) (h : (n != v) = lt) : v = (n ^^ lt) := by
  cases n <;> cases v <;> simp_all

theorem rep_subFlags {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width)
    {a b : Tm} {x y : Word} (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    ∃ ps, (evalAddSub w .SUBS x y).2 = some ps ∧ Rep ρ (subFlags σ w a b) (s.setPState ps) := by
  cases w
  · simp only [WEq] at ha hb
    generalize ex : (a.W ρ).setWidth 32 = X at ha
    generalize ey : (b.W ρ).setWidth 32 = Y at hb
    have xs : x.truncate 32 = X := by rw [BitVec.truncate_eq_setWidth, ha]
    have ys : y.truncate 32 = Y := by rw [BitVec.truncate_eq_setWidth, hb]
    obtain ⟨hn, hz, hc, hnv, hhi, hgt⟩ := sub32_flags X Y
    refine ⟨(AddWithCarry32 X (~~~Y) true).2, by simp only [evalAddSub, xs, ys, ite_true], ?_⟩
    generalize (AddWithCarry32 X (~~~Y) true).2 = ps at *
    have zxa : (zx32T a).W ρ = X.setWidth 64 := by rw [zx32T_W, ex]
    have zxb : (zx32T b).W ρ = Y.setWidth 64 := by rw [zx32T_W, ey]
    have sxa : (sx32T a).W ρ = X.signExtend 64 := by rw [sx32T_W, ex]
    have sxb : (sx32T b).W ρ = Y.signExtend 64 := by rw [sx32T_W, ey]
    have sub : (nf (.rwop .subw a b)).W ρ = (X - Y).signExtend 64 := by
      rw [nf_W]; simp [evalRW, w32, ex, ey]
    simp only [subFlags]
    apply rep_setFl h <;> intro _ <;>
      simp only [B_nfBr, B_nfNot, B_xorB, evalBr, zxa, zxb, sxa, sxb, sub, Tm.W_lit, zext32_beq,
        zext32_ult, sext32_slt, slt_zero32] <;>
      first | exact hn.symm | exact hz.symm | exact hc.symm | exact hnv.symm | exact hhi.symm | exact hgt.symm | (rw [xor_v _ _ _ hnv, hn])
  · simp only [WEq] at ha hb
    subst ha hb
    obtain ⟨hn, hz, hc, hnv, hhi, hgt⟩ := sub_flags (a.W ρ) (b.W ρ)
    refine ⟨(AddWithCarry64 (a.W ρ) (~~~(b.W ρ)) true).2, by simp only [evalAddSub, ite_true], ?_⟩
    generalize (AddWithCarry64 (a.W ρ) (~~~(b.W ρ)) true).2 = ps at *
    simp only [subFlags]
    apply rep_setFl h <;> intro _ <;>
      simp only [B_nfBr, B_nfNot, B_xorB, evalBr, nf_W, Tm.W_rop, evalR, Tm.W_lit] <;>
      first | exact hn.symm | exact hz.symm | exact hc.symm | exact hnv.symm | exact hhi.symm | exact hgt.symm | (rw [xor_v _ _ _ hnv, hn])

theorem add_carry (x y : Word) : (x + y).ult x = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  rw [BitVec.ult]; apply decide_eq_decide.2
  simp only [BitVec.toNat_add]; have := x.isLt; have := y.isLt; omega

theorem add_carry32 (x y : BitVec 32) :
    ((x + y).setWidth 64).ult (x.setWidth 64) = decide (2 ^ 32 ≤ x.toNat + y.toNat) := by
  rw [zext32_ult, BitVec.ult]; apply decide_eq_decide.2
  simp only [BitVec.toNat_add]; have := x.isLt; have := y.isLt; omega

theorem add_flags (x y : Word) :
    let ps := (AddWithCarry64 x y false).2
    ps.n = (x + y).slt 0 ∧ ps.z = (x + y == 0) ∧ ps.c = (x + y).ult x ∧
      (ps.n != ps.v) = decide (x.toInt + y.toInt < 0) := by
  intro ps
  refine ⟨by rw [slt_zero, ← awc64_add x y, awc64_n], ?_, ?_, add64_nv x y⟩
  · show (AddWithCarry64 x y false).2.z = _
    rw [awc64_z, awc64_add]; rfl
  · show (AddWithCarry64 x y false).2.c = _
    rw [add64_c, add_carry]

theorem add32_flags (x y : BitVec 32) :
    let ps := (AddWithCarry32 x y false).2
    ps.n = (x + y).msb ∧ ps.z = (x + y == 0) ∧
      ps.c = ((x + y).setWidth 64).ult (x.setWidth 64) ∧
      (ps.n != ps.v) = decide (x.toInt + y.toInt < 0) := by
  intro ps
  refine ⟨by rw [← awc32_add x y, awc32_n], ?_, ?_, add32_nv x y⟩
  · show (AddWithCarry32 x y false).2.z = _
    rw [awc32_z, awc32_add]; rfl
  · show (AddWithCarry32 x y false).2.c = _
    rw [add32_c, add_carry32]

theorem posLit_some {bits : Nat} {b : Tm} {k : Word} (h : posLit bits b = some k) :
    b = .lit k ∧ 0 < k.toNat ∧ k.toNat < 2 ^ bits := by
  unfold posLit at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

theorem toInt_cond64 (x : Word) :
    x.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else x.toNat - 2 ^ 64 := by
  rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; split <;> split <;> omega

theorem toInt_cond32 (x : BitVec 32) :
    x.toInt = if x.toNat < 2 ^ 31 then (x.toNat : Int) else x.toNat - 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; split <;> split <;> omega

theorem toInt_neg_small (k : Word) (hk : 0 < k.toNat ∧ k.toNat < 2 ^ 63) :
    (-k).toInt = -(k.toNat : Int) := by
  rw [toInt_cond64, BitVec.toNat_neg]; split <;> omega

theorem toNat_neg_pos (k : Word) (hk : 0 < k.toNat) : (-k).toNat = 2 ^ 64 - k.toNat := by
  rw [BitVec.toNat_neg]; have := k.isLt; omega

theorem toNat_w0 : (0 : Word).toNat = 0 := rfl

theorem cmn_lt (x k : Word) (hk0 : 0 < k.toNat) (hk1 : k.toNat < 2 ^ 63) :
    x.slt (-k) = decide (x.toInt + k.toInt < 0) := by
  rw [BitVec.slt, toInt_neg_small k ⟨hk0, hk1⟩]
  have : k.toInt = (k.toNat : Int) := by rw [toInt_cond64]; split <;> omega
  rw [this]; apply decide_eq_decide.2; omega

theorem cmn_hi (x k : Word) (hk0 : 0 < k.toNat) :
    (-k).ult x = ((x + k).ult x && !(x + k == 0)) := by
  rw [BitVec.ult, BitVec.ult, beq_nat, toNat_neg_pos k hk0, BitVec.toNat_add, toNat_w0]
  have := x.isLt; have := k.isLt
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem cmn_gt (x k : Word) (hk0 : 0 < k.toNat) (hk1 : k.toNat < 2 ^ 63) :
    (-k).slt x = (!(x + k == 0) && !decide (x.toInt + k.toInt < 0)) := by
  rw [BitVec.slt, toInt_neg_small k ⟨hk0, hk1⟩, beq_nat, BitVec.toNat_add, toNat_w0]
  have hki : k.toInt = (k.toNat : Int) := by rw [toInt_cond64]; split <;> omega
  rw [hki, toInt_cond64 x]
  have := x.isLt
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  split <;> omega

theorem cmn_lt32 (X : BitVec 32) (k : Word) (Y : BitVec 32) (hY : Y.toNat = k.toNat)
    (hk0 : 0 < k.toNat) (hk1 : k.toNat < 2 ^ 31) :
    (X.signExtend 64).slt (-k) = decide (X.toInt + Y.toInt < 0) := by
  rw [BitVec.slt, toInt_sext32, toInt_neg_small k ⟨hk0, by omega⟩, toInt_cond32 Y, hY]
  apply decide_eq_decide.2; split <;> omega

theorem cmn_hi32 (X Y : BitVec 32) (k : Word) (hY : Y.toNat = k.toNat) (hk0 : 0 < k.toNat)
    (hk1 : k.toNat < 2 ^ 31) :
    (BitVec.ofNat 64 (2 ^ 32) - k).ult (X.setWidth 64) =
      (((X + Y).setWidth 64).ult (X.setWidth 64) && !((X + Y).setWidth 64 == 0)) := by
  have h2 : (BitVec.ofNat 64 (2 ^ 32) - k).toNat = 2 ^ 32 - k.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.ult, BitVec.ult, beq_nat, h2, toNat_zext32, toNat_zext32, toNat_w0,
    BitVec.toNat_add, hY]
  have := X.isLt
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem cmn_gt32 (X Y : BitVec 32) (k : Word) (hY : Y.toNat = k.toNat) (hk0 : 0 < k.toNat)
    (hk1 : k.toNat < 2 ^ 31) :
    (-k).slt (X.signExtend 64) =
      (!((X + Y).setWidth 64 == 0) && !decide (X.toInt + Y.toInt < 0)) := by
  rw [BitVec.slt, toInt_sext32, toInt_neg_small k ⟨hk0, by omega⟩, beq_nat, toNat_zext32,
    toNat_w0, BitVec.toNat_add, toInt_cond32 X, toInt_cond32 Y, hY]
  have := X.isLt
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  split <;> omega


theorem nv_beq {n v d : Bool} (h : (n != v) = d) : (n == v) = !d := by
  rw [← h]; cases n <;> cases v <;> rfl

theorem unk_isB : (unk).isB = false := rfl

theorem rep_addFlags {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width)
    {a b : Tm} {x y : Word} (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    ∃ ps, (evalAddSub w .ADDS x y).2 = some ps ∧ Rep ρ (addFlags σ w a b) (s.setPState ps) := by
  cases w
  · simp only [WEq] at ha hb
    generalize ex : (a.W ρ).setWidth 32 = X at ha
    generalize ey : (b.W ρ).setWidth 32 = Y at hb
    have xs : x.truncate 32 = X := by rw [BitVec.truncate_eq_setWidth, ha]
    have ys : y.truncate 32 = Y := by rw [BitVec.truncate_eq_setWidth, hb]
    obtain ⟨hn, hz, hc, hnv⟩ := add32_flags X Y
    refine ⟨(AddWithCarry32 X Y false).2, by simp only [evalAddSub, xs, ys]; rfl, ?_⟩
    generalize (AddWithCarry32 X Y false).2 = ps at *
    have r32 : ((nf (.rop .add a b)).W ρ).setWidth 32 = X + Y := by
      rw [nf_W]; simp only [Tm.W_rop, evalR, ← ex, ← ey]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add]
    have zxr : (zx32T (nf (.rop .add a b))).W ρ = (X + Y).setWidth 64 := by rw [zx32T_W, r32]
    have sxr : (sx32T (nf (.rop .add a b))).W ρ = (X + Y).signExtend 64 := by rw [sx32T_W, r32]
    have zxa : (zx32T a).W ρ = X.setWidth 64 := by rw [zx32T_W, ex]
    have sxa : (sx32T a).W ρ = X.signExtend 64 := by rw [sx32T_W, ex]
    have hz' : ((X + Y).setWidth 64 == 0) = ps.z := by rw [hz]; exact zext32_beq (X + Y) 0
    simp only [addFlags]
    cases hk : posLit 31 b with
    | none =>
      apply rep_setFl h <;> intro hb' <;>
        simp only [B_nfBr, B_nfNot, B_andB, evalBr, zxr, sxr, zxa, sxa, Tm.W_lit,
          slt_zero32, unk_isB] at hb' ⊢
      · exact hn.symm
      · exact hz'
      · exact hc.symm
      · cases hb'
      · cases hb'
      · rw [hz', hc]
      · cases hb'
    | some k =>
      obtain ⟨rfl, hk0, hk1⟩ := posLit_some hk
      have hYn : Y.toNat = k.toNat := by rw [← ey]; simp [BitVec.toNat_setWidth]; omega
      apply rep_setFl h <;> intro _ <;>
        simp only [B_nfBr, B_nfNot, B_xorB, evalBr, zxr, sxr, zxa, sxa, Tm.W_lit, slt_zero32]
      · exact hn.symm
      · exact hz'
      · exact hc.symm
      · rw [xor_v _ _ _ hnv, hn, cmn_lt32 X k Y hYn hk0 hk1] <;> exact rfl
      · rw [hnv, cmn_lt32 X k Y hYn hk0 hk1] <;> exact rfl
      · rw [cmn_hi32 X Y k hYn hk0 hk1, hc, hz'] <;> exact rfl
      · rw [cmn_gt32 X Y k hYn hk0 hk1, ← hz', nv_beq hnv] <;> exact rfl
  · simp only [WEq] at ha hb
    subst ha hb
    obtain ⟨hn, hz, hc, hnv⟩ := add_flags (a.W ρ) (b.W ρ)
    refine ⟨(AddWithCarry64 (a.W ρ) (b.W ρ) false).2, by simp only [evalAddSub]; rfl, ?_⟩
    generalize (AddWithCarry64 (a.W ρ) (b.W ρ) false).2 = ps at *
    simp only [addFlags]
    cases hk : posLit 63 b with
    | none =>
      apply rep_setFl h <;> intro hb' <;>
        simp only [B_nfBr, B_nfNot, B_andB, evalBr, nf_W, Tm.W_rop, evalR, Tm.W_lit, unk_isB] at hb' ⊢
      · exact hn.symm
      · exact hz.symm
      · exact hc.symm
      · cases hb'
      · cases hb'
      · rw [hz, hc]
      · cases hb'
    | some k =>
      obtain ⟨rfl, hk0, hk1⟩ := posLit_some hk
      simp only [Tm.W_lit] at hn hz hc hnv
      apply rep_setFl h <;> intro _ <;>
        simp only [B_nfBr, B_nfNot, B_xorB, evalBr, nf_W, Tm.W_rop, evalR, Tm.W_lit]
      · exact hn.symm
      · exact hz.symm
      · exact hc.symm
      · rw [xor_v _ _ _ hnv, hn, cmn_lt _ k hk0 hk1] <;> exact rfl
      · rw [hnv, cmn_lt _ k hk0 hk1] <;> exact rfl
      · rw [cmn_hi _ k hk0, hc, hz] <;> exact rfl
      · rw [cmn_gt _ k hk0 hk1, hz, nv_beq hnv] <;> exact rfl

end NoCompiler.A64.Rel
