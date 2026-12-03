import NoCompiler.A64.Rel.SoundVec3
import NoCompiler.A64.Rel.VecMem

/-!
Vector loads and stores (`ldr`/`str` of a d or q register, `ld1`/`st1` of one to four
registers): the loaded lanes are loads of their bytes, and the stored memory is the stores of
the register's lanes.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

theorem simdBytes_cases {sz : SimdMemSize} (h : simdBytes sz ≠ 0) :
    (sz = .D64 ∧ simdBytes sz = 8) ∨ (sz = .Q128 ∧ simdBytes sz = 16) := by
  cases sz <;> simp_all [simdBytes]

theorem readSimdSized_readLE (m : Memory) {sz : SimdMemSize} (h : simdBytes sz ≠ 0) (a : Word) :
    (m.readSimdSized sz a).toNat = readLE (view m) a (simdBytes sz) := by
  rcases simdBytes_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact read64z_readLE m a
  · exact read128_readLE m a

theorem view_writeSimdSized (m : Memory) {sz : SimdMemSize} (h : simdBytes sz ≠ 0) (a : Word)
    (V : BitVec 128) : view (m.writeSimdSized sz a V) = writeLE (view m) a V.toNat (simdBytes sz) := by
  rcases simdBytes_cases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · simp only [Memory.writeSimdSized, view_write64, simdBytes]
    rw [show (V.truncate 64).toNat = V.toNat % 256 ^ 8 by rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth],
      writeLE_mod _ _ _ (by decide)]
  · exact view_write128 m a V

theorem addK_W (ρ : Env) (ea : Tm) (k : Nat) : (addK ea k).W ρ = ea.W ρ + BitVec.ofNat 64 k := by
  simp [addK, nf_W, Tm.W_rop, evalR, Tm.W_lit]

theorem ld_W' {ld : LdOp → Tm → Tm → Tm} {ρ : Env}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ) (op : LdOp) (M a : Tm) :
    (ld op M a).W ρ = loadVal op (M.M ρ) (a.W ρ) := by
  rw [Tm.W, hld, ← Tm.W, Tm.W_ld]

/-- The lanes of a load. -/
theorem vLoad_W {ld : LdOp → Tm → Tm → Tm} {ρ : Env}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ) {M ea : Tm} {m : Memory}
    (hM : M.M ρ = view m) {nb e : Nat} (he : okE e = true) (hnb : nb = 8 ∨ nb = 16)
    {V : BitVec 128} (hV : V.toNat = readLE (view m) (ea.W ρ) nb) (i : Nat) :
    (vLoad ld M ea nb e i).W ρ = laneN V e i := by
  rw [laneN_readLE hV he hnb]
  unfold vLoad
  split
  · rw [ld_W' hld, hM, addK_W, loadVal_ldOfWidth _ _ (okE_bytes he).2]
  · rfl

/-- The memory after the stores of lanes `0 … K-1`. -/
theorem vStore_M {ρ : Env} {M ea : Tm} {e : Nat} (he : okE e = true) {f : Nat → Tm}
    {V : BitVec 128} : ∀ K, K * (e / 8) ≤ 16 → (∀ j, j < K → (f j).W ρ = laneN V e j) →
    (vStore M ea e f K).M ρ = writeLE (M.M ρ) (ea.W ρ) V.toNat (K * (e / 8)) := by
  obtain ⟨he8, hb⟩ := okE_bytes he
  intro K
  induction K with
  | zero => intro _ _; simp [vStore, writeLE]
  | succ K ih =>
    intro hK hf
    have hK' : K * (e / 8) + e / 8 ≤ 16 := by rw [Nat.succ_mul] at hK; exact hK
    simp only [vStore, Tm.M_st]
    rw [ih (by omega) (fun j hj => hf j (by omega)), Nat.succ_mul,
      writeLE_add _ _ _ (by omega), addK_W, hf K (by omega)]
    conv => rhs; rw [← writeLE_mod _ _ _ (n := e / 8) (by omega)]
    congr 1
    have hle : 2 ^ e ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (okE_le he)
    have hx : V.toNat / 2 ^ (e * K) % 2 ^ e < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos e)) hle
    simp only [laneN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    generalize e / 8 = b at he8 hb
    subst he8
    rw [show 2 ^ (8 * b * K) = 256 ^ (K * b) by
        rw [show 8 * b * K = 8 * (K * b) by rw [Nat.mul_assoc, Nat.mul_comm b K], Nat.pow_mul],
      show 2 ^ (8 * b) = 256 ^ b by rw [Nat.pow_mul]]

theorem stores_bytes {nb e : Nat} (he : okE e = true) (hnb : nb = 8 ∨ nb = 16) :
    nb * 8 / e * (e / 8) = nb := by
  rcases okE_cases he with rfl | rfl | rfl | rfl <;> rcases hnb with rfl | rfl <;> rfl

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

/-! ## `ldr`/`str` of a d or q register -/

theorem exec_ldrSimd_ok (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) (s : Arm64.State)
    (hs : (exec (.ldrSimd sz vt addr) s).status = .Running) (hs0 : s.status = .Running) :
    exec (.ldrSimd sz vt addr) s =
      ((wbS s (evalAddrMode s addr).2).writeVReg128 vt
        (s.mem.readSimdSized sz (evalAddrMode s addr).1)).advancePC := by
  simp only [A64.exec, execInstWithSvc] at hs ⊢
  split at hs
  · simp [State.setStatus] at hs
  · rename_i ha
    rw [if_neg ha]
    split at hs
    · simp [State.setStatus] at hs
    · rename_i hr
      rw [if_neg hr]
      cases (evalAddrMode s addr).2 <;> rfl

theorem exec_strSimd_ok (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) (s : Arm64.State)
    (hs : (exec (.strSimd sz vt addr) s).status = .Running) (hs0 : s.status = .Running) :
    exec (.strSimd sz vt addr) s =
      (wbS (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)))
        (evalAddrMode s addr).2).advancePC := by
  simp only [A64.exec, execInstWithSvc] at hs ⊢
  split at hs
  · simp [State.setStatus] at hs
  · rename_i ha
    rw [if_neg ha]
    split at hs
    · simp [State.setStatus] at hs
    · rename_i hr
      rw [if_neg hr]
      cases (evalAddrMode s addr).2 <;> rfl

theorem cov_ldrSimd (C : Ctx ld ρ σ s p) (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode)
    (hs : (exec (.ldrSimd sz vt addr) s).status = .Running) :
    Cov ρ (exec (.ldrSimd sz vt addr) s) (step1 ld p (.ldrSimd sz vt addr) σ) := by
  by_cases hb : simdBytes sz = 0
  · simp only [step1, hb, if_true]; trivial
  rw [exec_ldrSimd_ok sz vt addr s hs C.rep.2.1]
  simp only [step1, hb, if_false]
  have hok := addrT_ok C.rep addr
  have hw := rep_wb C.rep hok
  have hnb : simdBytes sz = 8 ∨ simdBytes sz = 16 := by
    rcases simdBytes_cases hb with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have r := rep_wrV' hw vt (e := 64) (by decide) (f := vLoad ld σ.mem (addrT σ addr).1 (simdBytes sz) 64)
    (V := s.mem.readSimdSized sz (evalAddrMode s addr).1)
    (fun i _ => vLoad_W C.ld C.rep.memEq (by decide) hnb
      (by rw [readSimdSized_readLE _ hb, hok.1]) i)
  exact rep_advance r (p := p) (by simp only [State.writeVReg128]; rw [wbS_pc, C.pc])

theorem cov_strSimd (C : Ctx ld ρ σ s p) (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode)
    (hs : (exec (.strSimd sz vt addr) s).status = .Running) :
    Cov ρ (exec (.strSimd sz vt addr) s) (step1 ld p (.strSimd sz vt addr) σ) := by
  by_cases hs32 : sz = .S32
  · subst sz
    rw [exec_strSimd_ok .S32 vt addr s hs C.rep.2.1]
    simp only [step1, ↓reduceIte]
    have hok := addrT_ok C.rep addr
    have hm : (Tm.st 4 σ.mem (addrT σ addr).1 (rdL σ vt.toNat 32 0)).M ρ =
        view (s.mem.writeSimdSized .S32 (evalAddrMode s addr).1 (s.readVReg128 vt)) := by
      rw [Tm.M_st, C.rep.memEq, hok.1, rdL_V C vt (by decide) (by decide)]
      rw [← view_writeSized _ .W32]
      congr 1
      simp only [Memory.writeSized, Memory.writeSimdSized]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [laneN, BitVec.truncate_eq_setWidth, Nat.mod_mod]
    exact rep_advance
      (rep_wb (σ := { σ with mem := .st 4 σ.mem (addrT σ addr).1 (rdL σ vt.toNat 32 0) })
        (rep_setMem C.rep hm) (p := addrT σ addr) hok)
      (p := p) (by rw [wbS_pc, ← C.pc]; rfl)
  by_cases hb : simdBytes sz = 0
  · simp only [step1, hs32, hb, ite_false, ite_true]; trivial
  rw [exec_strSimd_ok sz vt addr s hs C.rep.2.1]
  simp only [step1, hs32, hb, ite_false]
  have hok := addrT_ok C.rep addr
  have hnb : simdBytes sz = 8 ∨ simdBytes sz = 16 := by
    rcases simdBytes_cases hb with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have he := esOf_ok (σ.regs (vL vt.toNat))
  generalize esOf (σ.regs (vL vt.toNat)) = e at he ⊢
  have hm : (vStore σ.mem (addrT σ addr).1 e (rdL σ vt.toNat e) (simdBytes sz * 8 / e)).M ρ =
      view (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)) := by
    rw [vStore_M he _ (by rw [stores_bytes he hnb]; omega)
      (fun j hj => rdL_V C vt he (by
        rcases okE_cases he with rfl | rfl | rfl | rfl <;> rcases hnb with h | h <;> rw [h] at hj <;>
          simp at hj ⊢ <;> omega)),
      stores_bytes he hnb, C.rep.memEq, hok.1, view_writeSimdSized _ hb]
  generalize hMv : vStore σ.mem (addrT σ addr).1 e (rdL σ vt.toNat e) (simdBytes sz * 8 / e) = Mv at hm ⊢
  have h1 := rep_setMem C.rep hm
  have hw := rep_wb (σ := { σ with mem := Mv }) h1 (p := addrT σ addr) hok
  exact rep_advance hw (p := p) (by rw [wbS_pc, ← C.pc]; rfl)

end

/-! ## `ld1`/`st1` of one to four registers -/

/-- Upstream's end of `ld1`/`st1`: the post-index write-back, then the next pc. -/
def fin1 (s : Arm64.State) (q : Bool) (nregs : Nat) (rn : Arm64.Reg) (postIdx : Bool) (rm : BitVec 5)
    (s' : Arm64.State) : Arm64.State :=
  if postIdx then
    (s'.writeReg64 rn (s.readReg64 rn + (if rm == 31#5 then BitVec.ofNat 64 (nregs * (SimdMemSize.ofQ q).bytes)
      else s.readReg64 (Reg.fromZRBits rm)))).advancePC
  else s'.advancePC

theorem exec_ld1_ok (q : Bool) (size : BitVec 2) (nregs : Nat) (rn : Arm64.Reg) (postIdx : Bool)
    (rm vt : BitVec 5) (s : Arm64.State)
    (hs : (exec (.simdLdSt1Multi true q size nregs rn postIdx rm vt) s).status = .Running) :
    exec (.simdLdSt1Multi true q size nregs rn postIdx rm vt) s =
      fin1 s q nregs rn postIdx rm (simdLoadRegs (SimdMemSize.ofQ q) s.mem nregs vt (s.readReg64 rn) s) := by
  simp only [A64.exec, execInstWithSvc] at hs ⊢
  split at hs
  · simp [State.setStatus] at hs
  · rename_i ha
    rw [if_neg ha]
    simp only [if_true] at hs ⊢
    split at hs
    · simp [State.setStatus] at hs
    · rename_i hr
      rw [if_neg hr]; rfl

theorem exec_st1_ok (q : Bool) (size : BitVec 2) (nregs : Nat) (rn : Arm64.Reg) (postIdx : Bool)
    (rm vt : BitVec 5) (s : Arm64.State)
    (hs : (exec (.simdLdSt1Multi false q size nregs rn postIdx rm vt) s).status = .Running) :
    exec (.simdLdSt1Multi false q size nregs rn postIdx rm vt) s =
      fin1 s q nregs rn postIdx rm
        (s.setMem (simdStoreRegs (SimdMemSize.ofQ q) s.readVReg128 nregs vt (s.readReg64 rn) s.mem)) := by
  simp only [A64.exec, execInstWithSvc] at hs ⊢
  split at hs
  · simp [State.setStatus] at hs
  · rename_i ha
    rw [if_neg ha]
    simp only [Bool.false_eq_true, if_false] at hs ⊢
    split at hs
    · simp [State.setStatus] at hs
    · rename_i hr
      rw [if_neg hr]; rfl

theorem ofQ_bytes (q : Bool) : (SimdMemSize.ofQ q).bytes = if q then 16 else 8 := by
  cases q <;> rfl

theorem ofQ_simdBytes (q : Bool) : simdBytes (SimdMemSize.ofQ q) = if q then 16 else 8 := by
  cases q <;> rfl

theorem simdLoadRegs_pc (sz : SimdMemSize) (m : Memory) :
    ∀ k vt a (s : Arm64.State), (simdLoadRegs sz m k vt a s).pc = s.pc
  | 0, _, _, _ => rfl
  | k + 1, vt, a, s => by simp only [simdLoadRegs]; rw [simdLoadRegs_pc sz m k]; rfl

theorem rep_loadRegs {ld : LdOp → Tm → Tm → Tm} {ρ : Env}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ) {M : Tm} {m : Memory}
    (hM : M.M ρ = view m) (q : Bool) {e : Nat} (he : okE e = true) :
    ∀ k vt (ea : Tm) (a : Word) (σ' : Side) (s' : Arm64.State), Rep ρ σ' s' → ea.W ρ = a →
      Rep ρ (vLoadRegs ld M (if q then 16 else 8) e k vt ea σ')
        (simdLoadRegs (SimdMemSize.ofQ q) m k vt a s')
  | 0, _, _, _, _, _, h, _ => h
  | k + 1, vt, ea, a, σ', s', h, ha => by
    simp only [vLoadRegs, simdLoadRegs]
    apply rep_loadRegs hld hM q he k
    · refine rep_wrV' h vt he fun i _ => vLoad_W hld hM he (by cases q <;> simp) ?_ i
      rw [readSimdSized_readLE _ (by cases q <;> decide), ha, ofQ_simdBytes]
    · rw [addK_W, ha, ofQ_bytes]

theorem storeRegs_M {ρ : Env} {σ : Side} {s : Arm64.State} (hv : VRep ρ σ.regs s) (q : Bool)
    {e : Nat} (he : okE e = true) :
    ∀ k vt (ea M : Tm) (a : Word) (m : Memory), ea.W ρ = a → M.M ρ = view m →
      (vStoreRegs σ (if q then 16 else 8) e k vt ea M).M ρ =
        view (simdStoreRegs (SimdMemSize.ofQ q) s.readVReg128 k vt a m)
  | 0, _, _, _, _, _, _, hM => hM
  | k + 1, vt, ea, M, a, m, ha, hM => by
    simp only [vStoreRegs, simdStoreRegs]
    have hnb : (if q then 16 else 8) = 8 ∨ (if q then 16 else 8) = 16 := by cases q <;> simp
    apply storeRegs_M hv q he k
    · rw [addK_W, ha, ofQ_bytes]
    · rw [vStore_M he _ (by rw [stores_bytes he hnb]; cases q <;> simp)
        (fun j hj => by
          rw [rdL_W hv vt.isLt he (by
            rcases okE_cases he with rfl | rfl | rfl | rfl <;> cases q <;> simp at hj ⊢ <;> omega),
            vreg_toNat]),
        stores_bytes he hnb, hM, ha, view_writeSimdSized _ (by cases q <;> decide), ofQ_simdBytes]

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_fin1 (C : Ctx ld ρ σ s p) (q : Bool) (nregs : Nat) (rn : Arm64.Reg) (postIdx : Bool)
    (rm : BitVec 5) {σ' : Side} {s' : Arm64.State} (h : Rep ρ σ' s') (hpc : s'.pc = p) :
    Cov ρ (fin1 s q nregs rn postIdx rm s')
      (if postIdx then
        Res.next { wr64 σ' rn (nf (.rop .add (rd64 σ rn)
          (if rm = 31#5 then .lit (BitVec.ofNat 64 (nregs * (if q then 16 else 8)))
            else rd64 σ (Arm64.Reg.fromZRBits rm)))) with pc := some (p + 4) }
      else Res.next { σ' with pc := some (p + 4) }) := by
  unfold fin1
  cases postIdx
  · exact rep_advance h hpc
  · simp only [if_true]
    apply rep_advance (rep_wr64 h rn _) (by rw [writeReg64_pc, hpc])
    rw [nf_W, Tm.W_rop, evalR, rd64_W C.rep]
    by_cases h31 : rm = 31#5
    · simp [h31, Tm.W_lit, ofQ_bytes]
    · simp [h31, rd64_W C.rep]

theorem cov_simdLdSt1Multi (C : Ctx ld ρ σ s p) (isLoad q : Bool) (size : BitVec 2) (nregs : Nat)
    (rn : Arm64.Reg) (postIdx : Bool) (rm vt : BitVec 5)
    (hs : (exec (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s).status = .Running) :
    Cov ρ (exec (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s)
      (step1 ld p (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) σ) := by
  have he := okE_size size
  cases isLoad
  · rw [exec_st1_ok q size nregs rn postIdx rm vt s hs]
    simp only [step1, Bool.false_eq_true, if_false]
    have hm := storeRegs_M C.rep.vrep q he nregs vt (rd64 σ rn) σ.mem (s.readReg64 rn) s.mem
      (rd64_W C.rep rn) C.rep.memEq
    exact cov_fin1 C q nregs rn postIdx rm (rep_setMem C.rep hm) C.pc
  · rw [exec_ld1_ok q size nregs rn postIdx rm vt s hs]
    simp only [step1, if_true]
    have r := rep_loadRegs C.ld C.rep.memEq q he nregs vt (rd64 σ rn) (s.readReg64 rn) σ s C.rep
      (rd64_W C.rep rn)
    exact cov_fin1 C q nregs rn postIdx rm r (by rw [simdLoadRegs_pc, C.pc])

end

/-! ## `ldp`/`stp` of d and q registers -/

theorem exec_ldpSimd_ok (sz : SimdMemSize) (vt1 vt2 : BitVec 5) (addr : AddrMode) (s : Arm64.State)
    (hb : simdBytes sz ≠ 0)
    (hs : (exec (.ldpSimd sz vt1 vt2 addr) s).status = .Running) :
    exec (.ldpSimd sz vt1 vt2 addr) s =
      (((wbS s (evalAddrMode s addr).2).writeVReg128 vt1
        (s.mem.readSimdSized sz (evalAddrMode s addr).1)).writeVReg128 vt2
        (s.mem.readSimdSized sz ((evalAddrMode s addr).1 + BitVec.ofNat 64 (simdBytes sz)))).advancePC := by
  rcases simdBytes_cases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
  · simp only [A64.exec, execInstWithSvc] at hs ⊢
    split at hs
    · simp [State.setStatus] at hs
    · rename_i ha
      rw [if_neg ha]
      split at hs
      · simp [State.setStatus] at hs
      · rename_i hr
        rw [if_neg hr]
        cases (evalAddrMode s addr).2 <;> rfl

theorem exec_stpSimd_ok (sz : SimdMemSize) (vt1 vt2 : BitVec 5) (addr : AddrMode) (s : Arm64.State)
    (hb : simdBytes sz ≠ 0)
    (hs : (exec (.stpSimd sz vt1 vt2 addr) s).status = .Running) :
    exec (.stpSimd sz vt1 vt2 addr) s =
      (wbS (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized
        sz ((evalAddrMode s addr).1 + BitVec.ofNat 64 (simdBytes sz)) (s.readVReg128 vt2)))
        (evalAddrMode s addr).2).advancePC := by
  rcases simdBytes_cases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
  · simp only [A64.exec, execInstWithSvc] at hs ⊢
    split at hs
    · simp [State.setStatus] at hs
    · rename_i ha
      rw [if_neg ha]
      split at hs
      · simp [State.setStatus] at hs
      · rename_i hr
        rw [if_neg hr]
        cases (evalAddrMode s addr).2 <;> rfl

theorem simdBytes_nb {sz : SimdMemSize} (hb : simdBytes sz ≠ 0) : simdBytes sz = 8 ∨ simdBytes sz = 16 := by
  rcases simdBytes_cases hb with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

/-- The stores of a register's lanes at its layout. -/
theorem vStore_reg {ρ : Env} {σ : Side} {s : Arm64.State} (hv : VRep ρ σ.regs s) (vt : BitVec 5)
    {nb : Nat} (hnb : nb = 8 ∨ nb = 16) (M ea : Tm) :
    (vStore M ea (esOf (σ.regs (vL vt.toNat))) (rdL σ vt.toNat (esOf (σ.regs (vL vt.toNat))))
      (nb * 8 / esOf (σ.regs (vL vt.toNat)))).M ρ = writeLE (M.M ρ) (ea.W ρ) (s.readVReg128 vt).toNat nb := by
  have he := esOf_ok (σ.regs (vL vt.toNat))
  generalize esOf (σ.regs (vL vt.toNat)) = e at he ⊢
  rw [vStore_M he _ (by rw [stores_bytes he hnb]; omega)
    (fun j hj => by
      rw [rdL_W hv vt.isLt he (by
        rcases okE_cases he with rfl | rfl | rfl | rfl <;> rcases hnb with h | h <;> rw [h] at hj <;>
          simp at hj ⊢ <;> omega), vreg_toNat]),
    stores_bytes he hnb]

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_ldpSimd (C : Ctx ld ρ σ s p) (sz : SimdMemSize) (vt1 vt2 : BitVec 5) (addr : AddrMode)
    (hs : (exec (.ldpSimd sz vt1 vt2 addr) s).status = .Running) :
    Cov ρ (exec (.ldpSimd sz vt1 vt2 addr) s) (step1 ld p (.ldpSimd sz vt1 vt2 addr) σ) := by
  by_cases hb : simdBytes sz = 0
  · simp only [step1, hb, if_true]; trivial
  rw [exec_ldpSimd_ok sz vt1 vt2 addr s hb hs]
  simp only [step1, hb, if_false]
  have hok := addrT_ok C.rep addr
  have hw := rep_wb C.rep hok
  have hnb := simdBytes_nb hb
  have r1 := rep_wrV' hw vt1 (e := 64) (by decide) (f := vLoad ld σ.mem (addrT σ addr).1 (simdBytes sz) 64)
    (V := s.mem.readSimdSized sz (evalAddrMode s addr).1)
    (fun i _ => vLoad_W C.ld C.rep.memEq (by decide) hnb
      (by rw [readSimdSized_readLE _ hb, hok.1]) i)
  have r2 := rep_wrV' r1 vt2 (e := 64) (by decide)
    (f := vLoad ld σ.mem (addK (addrT σ addr).1 (simdBytes sz)) (simdBytes sz) 64)
    (V := s.mem.readSimdSized sz ((evalAddrMode s addr).1 + BitVec.ofNat 64 (simdBytes sz)))
    (fun i _ => vLoad_W C.ld C.rep.memEq (by decide) hnb
      (by rw [readSimdSized_readLE _ hb, addK_W, hok.1]) i)
  exact rep_advance r2 (p := p) (by simp only [State.writeVReg128]; rw [wbS_pc, C.pc])

theorem cov_stpSimd (C : Ctx ld ρ σ s p) (sz : SimdMemSize) (vt1 vt2 : BitVec 5) (addr : AddrMode)
    (hs : (exec (.stpSimd sz vt1 vt2 addr) s).status = .Running) :
    Cov ρ (exec (.stpSimd sz vt1 vt2 addr) s) (step1 ld p (.stpSimd sz vt1 vt2 addr) σ) := by
  by_cases hb : simdBytes sz = 0
  · simp only [step1, hb, if_true]; trivial
  rw [exec_stpSimd_ok sz vt1 vt2 addr s hb hs]
  simp only [step1, hb, if_false]
  have hok := addrT_ok C.rep addr
  have hnb := simdBytes_nb hb
  generalize hMv : vStore (vStore σ.mem (addrT σ addr).1 (esOf (σ.regs (vL vt1.toNat)))
    (rdL σ vt1.toNat (esOf (σ.regs (vL vt1.toNat)))) (simdBytes sz * 8 / esOf (σ.regs (vL vt1.toNat))))
    (addK (addrT σ addr).1 (simdBytes sz)) (esOf (σ.regs (vL vt2.toNat)))
    (rdL σ vt2.toNat (esOf (σ.regs (vL vt2.toNat)))) (simdBytes sz * 8 / esOf (σ.regs (vL vt2.toNat))) = Mv
  have hm : Mv.M ρ = view ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized
      sz ((evalAddrMode s addr).1 + BitVec.ofNat 64 (simdBytes sz)) (s.readVReg128 vt2)) := by
    rw [← hMv, vStore_reg C.rep.vrep vt2 hnb, vStore_reg C.rep.vrep vt1 hnb, addK_W, C.rep.memEq,
      hok.1, view_writeSimdSized _ hb, view_writeSimdSized _ hb]
  have h1 := rep_setMem C.rep hm
  have hw := rep_wb (σ := { σ with mem := Mv }) h1 (p := addrT σ addr) hok
  exact rep_advance hw (p := p) (by rw [wbS_pc, ← C.pc]; rfl)

end

end NoCompiler.A64.Rel
