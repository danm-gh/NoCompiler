import NoCompiler.ISA.Armv7EM.Rel.SoundBase

/-!
Soundness of the ARMv7E-M symbolic step (`Armv7em.Rel.sym`) against `Armv7em.Step prof c Perm32.top`,
delivering `Rel.Gen.Sym (mach prof) (isa prof)` for the shared relational checker `Rel.Gen`.

Covers mixed-width Thumb-2 fetch (`Code.instr`), profile feature gates, IT placement checks,
IT conditional execution/skipping/advance and flag suppression, 32-bit ALU/shifts/logical/mul,
loads/stores (`ldr`/`str`/`ldrLit`/`ldrd`/`strd`/`push`/`pop`/`ldm`/`stm`), branches (`b`/`bCond`/`cbz`),
and ABI returns (`bx lr`, `pop {..., pc}`, `ldm {..., pc}`, `ldr pc, ...`).
-/

namespace NoCompiler.Armv7em.Rel

open NoCompiler
open NoCompiler.Rel
open NoCompiler.Rel.Gen

/-! ## Arithmetic & IT helpers -/

private theorem addWithCarry_add (x y : Word32) : (addWithCarry x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [addWithCarry, BitVec.toNat_add]

private theorem addWithCarry_sub (x y : Word32) : (addWithCarry x (~~~y) true).1 = x - y :=
  (sub_flags_arith x y).1

private theorem addWithCarry_comm (a b : Word32) (c : Bool) :
    addWithCarry a b c = addWithCarry b a c := by
  unfold addWithCarry
  have hs : a.toNat + b.toNat + (if c then 1 else 0) = b.toNat + a.toNat + (if c then 1 else 0) := by omega
  have hi : a.toInt + b.toInt + Int.ofNat (if c then 1 else 0) =
      b.toInt + a.toInt + Int.ofNat (if c then 1 else 0) := by omega
  simp only [hs, hi]

private theorem shiftCarryT_ok {ρ : Env} (x : Word32) (st : ShiftType) (amt : Nat) (cin : Bool) :
    match shiftCarryT amt with
    | some ct => ct.isB = true → ct.B ρ = (shiftC x st amt cin).2
    | none => (shiftC x st amt cin).2 = cin := by
  unfold shiftCarryT
  by_cases h0 : amt = 0
  · subst h0; simp [shiftC]
  · simp [beq_false_of_ne h0, unk, Tm.isB]

private theorem optCarry_ok {ρ : Env} (c? : Option Bool) (cin : Bool) :
    match c?.map Tm.blit with
    | some ct => ct.isB = true → ct.B ρ = c?.getD cin
    | none => c?.getD cin = cin := by
  cases c? <;> simp [Option.getD]

private theorem finish_eq (s : State) (pc' : Addr32) (it : BitVec 8) (hit : s.itState = it) :
    (s.setPc pc').advanceIT =
      { s with pc := pc', itState := if (it.toNat &&& 0xF) != 0 then State.itAdvance it else it } := by
  unfold State.advanceIT State.inITBlock State.setPc
  simp only [hit]
  split <;> rfl

private theorem rep_finish {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) {p' : Addr32} {it : BitVec 8} (hit : s.itState = it)
    {nextPc : Word} (hnp : p'.zeroExtend 64 = nextPc) :
    Rep prof ρ
      (setIT { σ with pc := some nextPc } (if (it.toNat &&& 0xF) != 0 then State.itAdvance it else it))
      ((s.setPc p').advanceIT) := by
  rw [finish_eq s p' it hit, ← hnp]
  exact rep_setPc_setIT h

private theorem rep_bx_finish {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) {t : Tm} {v : Word32} (ht : t.W ρ = v.zeroExtend 64)
    {tgt : Addr32} (hbx : bxWritePC v = some tgt) {it : BitVec 8} (hit : s.itState = it) :
    Cov prof ρ ((s.setPc tgt).advanceIT)
      (bxRes σ (if (it.toNat &&& 0xF) != 0 then State.itAdvance it else it) t) := by
  rw [finish_eq s tgt it hit]
  exact bxRes_sound h ht hbx _

private theorem itIllegal_eq (i : Instr) (s : State) :
    itIllegal i s = itIllegalT i s.itState := by
  unfold itIllegal itIllegalT State.inITBlock State.lastInITBlock
  rfl

private theorem lit32_trunc (ρ : Env) (x : Word32) : ((lit32 x).W ρ).truncate 32 = x := by
  rw [lit32, Tm.W_lit, truncate_zeroExtend_eq]

private theorem rep_add32_trunc {ρ : Env} {a b : Tm} {x y : Word32}
    (ha : a.W ρ = x.zeroExtend 64) (hb : b.W ρ = y.zeroExtend 64) :
    ((nf (.rop .add a b)).W ρ).truncate 32 = x + y := by
  rw [nf_W, Tm.W_rop, ha, hb]
  exact add_zeroExtend_trunc x y

private theorem rep_sub32_trunc {ρ : Env} {a b : Tm} {x y : Word32}
    (ha : a.W ρ = x.zeroExtend 64) (hb : b.W ρ = y.zeroExtend 64) :
    ((nf (.rop .sub a b)).W ρ).truncate 32 = x - y := by
  rw [nf_W, Tm.W_rop, ha, hb]
  exact sub_zeroExtend_trunc x y

private theorem rep_mul32_trunc {ρ : Env} {a b : Tm} {x y : Word32}
    (ha : a.W ρ = x.zeroExtend 64) (hb : b.W ρ = y.zeroExtend 64) :
    ((nf (.rop .mul a b)).W ρ).truncate 32 = x * y := by
  rw [nf_W, Tm.W_rop, ha, hb]
  exact mul_zeroExtend_trunc x y

private theorem rep_add4_W {ρ : Env} {ea : Tm} {a : Addr32} (hea : ea.W ρ = a.zeroExtend 64) :
    (zx32T (nf (.rop .add ea (.lit 4#64)))).W ρ = (a + 4#32).zeroExtend 64 := by
  rw [zx32T_W, nf_W, Tm.W_rop, hea, Tm.W_lit]
  exact congrArg (BitVec.zeroExtend 64) (add_zeroExtend_trunc a 4#32)

private theorem aligned32_add4 {a : Addr32} (h : aligned32 a 4) : aligned32 (a + 4#32) 4 := by
  unfold aligned32 at h ⊢
  have := a.isLt
  simp [BitVec.toNat_add]; omega

private theorem setReg_itState (s : State) (r : Reg4) (v : Word32) :
    (s.setReg r v).itState = s.itState := by
  unfold State.setReg; split <;> rfl

private theorem setReg_flagC (s : State) (r : Reg4) (v : Word32) :
    (s.setReg r v).flagC = s.flagC := by
  unfold State.setReg; split <;> rfl

private theorem loadRegs_itState : ∀ (rs : List Reg4) (s : State) (m : Addr32 → Byte) (base : Addr32),
    (loadRegs s m base rs).1.itState = s.itState
  | [], _, _, _ => rfl
  | r :: rs, s, m, base => by
    unfold loadRegs
    split
    · exact loadRegs_itState rs s m (base + 4#32)
    · rw [loadRegs_itState, setReg_itState]

private theorem pow32_lt_pow64 : (2 ^ 32 : Nat) < 2 ^ 64 := by decide

/-! ## Instruction execution soundness (`stepExec_sound`) -/

theorem stepExec_sound {prof : Profile} {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s s' : State}
    {p : Word} {i : Instr}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    (hrep : Rep prof ρ σ s) (hp : σ.pc = some p)
    (hfeat : prof.allowsFeature i.feature = true)
    (hilleg : itIllegal i s = false)
    (htaken : s.inITBlock = false ∨ condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true)
    (hex : exec prof i s = some s') :
    let it := s.itState
    let inIT := (it.toNat &&& 0xF) != 0
    let nextPc : Word := (p.truncate 32 + BitVec.ofNat 32 i.width).zeroExtend 64
    let nextIT : BitVec 8 := if inIT then State.itAdvance it else it
    Cov prof ρ s' (stepExec ld p inIT nextPc nextIT i σ) := by
  intro it inIT nextPc nextIT
  have hpc32 : s.pc = p.truncate 32 := hrep.pc32 hp
  have hnextPc : (s.pc + BitVec.ofNat 32 i.width).zeroExtend 64 = nextPc := by
    simp only [nextPc, hpc32]
  have hnotSkip : (s.inITBlock && !condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV) = false := by
    rcases htaken with h | h <;> simp [h]
  unfold exec at hex
  simp only [hfeat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hilleg, hnotSkip] at hex
  -- a step exists only if the SP write is aligned (`spWriteGuard`); the symbolic step is the same
  cases hsg : spWriteGuard i s
  · simp [hsg] at hex
  simp only [hsg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
  have hinIT_eq : s.inITBlock = inIT := rfl
  cases i with
  | movImm rd imm sf sup c? width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have h1 : Rep prof ρ (wr32Raw σ rd (lit32 imm)) (s.setReg rd imm) :=
        rep_wr32Raw hrep rd rfl
      by_cases hf : (sf && !(sup && inIT)) = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 : Rep prof ρ (nzcFlags32 (wr32Raw σ rd (lit32 imm)) (lit32 imm) (c?.map Tm.blit))
            ((s.setReg rd imm).setNZC imm.msb (imm == 0#32) (c?.getD s.flagC)) := by
          rw [← setReg_flagC s rd imm]
          exact rep_nzcFlags32 h1 (by simp [lit32, Tm.W_lit, truncate_zeroExtend_eq])
            (optCarry_ok c? (s.setReg rd imm).flagC)
        exact rep_finish h2 (setReg_itState s rd imm) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd imm) hnextPc
  | movt rd imm16 =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc || rd == Reg4.sp) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have h1 : Rep prof ρ (wr32 σ rd (nf (.rop .or (nf (.rop .and (rd32 p σ rd) (.lit 0xFFFF#64)))
          (.lit ((imm16.zeroExtend 32 <<< 16).zeroExtend 64)))))
          (s.setReg rd (imm16 ++ (s.reg rd).extractLsb' 0 16)) := by
        apply rep_wr32 hrep rd
        rw [nf_W, Tm.W_rop, nf_W, Tm.W_rop, rd32_W hrep hp rd, Tm.W_lit, Tm.W_lit]
        exact movt_val_eq (s.reg rd) imm16
      exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | movReg rd rm sf width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp only [hrd, ↓reduceIte] at hex ⊢
      by_cases hsf : sf = true
      · simp [hsf] at hex
      · simp [hsf, Cov, Rel.Gen.Covers]
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hrm := rd32_W hrep hp rm
      have h1 := rep_wr32Raw hrep rd hrm
      by_cases hf : sf = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 : Rep prof ρ (nzcFlags32 (wr32Raw σ rd (rd32 p σ rm)) (rd32 p σ rm) none)
            ((s.setReg rd (s.reg rm)).setNZC (s.reg rm).msb (s.reg rm == 0#32) s.flagC) := by
          rw [← setReg_flagC s rd (s.reg rm)]
          exact rep_nzcFlags32 h1 (by rw [hrm, truncate_zeroExtend_eq]) rfl
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | mvnImm rd imm sf c? =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have h1 := rep_wr32Raw hrep rd (t := lit32 (~~~imm)) (v := ~~~imm) rfl
      by_cases hsf : sf = true
      · simp only [hsf, ↓reduceIte]
        have h2 : Rep prof ρ (nzcFlags32 (wr32Raw σ rd (lit32 (~~~imm))) (lit32 (~~~imm)) (c?.map Tm.blit))
            ((s.setReg rd (~~~imm)).setNZC (~~~imm).msb (~~~imm == 0#32) (c?.getD s.flagC)) := by
          rw [← setReg_flagC s rd (~~~imm)]
          exact rep_nzcFlags32 h1 (by simp [lit32, Tm.W_lit, truncate_zeroExtend_eq])
            (optCarry_ok c? (s.setReg rd (~~~imm)).flagC)
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | mvnReg rd rm sh amt sf sup width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hsv := shiftValT_W ρ (rd32_W hrep hp rm) sh amt s.flagC
      have hv : (zx32T (nf (.rop .xor (shiftValT (rd32 p σ rm) sh amt) (.lit mask32)))).W ρ =
          (~~~(shiftC (s.reg rm) sh amt s.flagC).1).zeroExtend 64 := by
        rw [zx32T_W, nf_W, Tm.W_rop, hsv, Tm.W_lit]; dsimp only [evalR]; rw [not_zeroExtend_eq]
      have h1 := rep_wr32Raw hrep rd hv
      by_cases hf : (sf && !(sup && inIT)) = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 := rep_nzcFlags32 h1 (by rw [hv, truncate_zeroExtend_eq])
          (by rw [setReg_flagC]; exact shiftCarryT_ok (s.reg rm) sh amt s.flagC)
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | adr rd imm width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simpa [hrd, Cov, Rel.Gen.Covers]
  | addImm rd rn imm sf sup width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hrn := rd32_W hrep hp rn
      have h1 : Rep prof ρ (wr32 σ rd (nf (.rop .add (rd32 p σ rn) (lit32 imm))))
          (s.setReg rd (addWithCarry (s.reg rn) imm false).1) := by
        rw [addWithCarry_add]; exact rep_wr32 hrep rd (rep_add32_trunc hrn rfl)
      by_cases hf : (sf && !(sup && inIT)) = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 := rep_addFlags32 h1 (by rw [hrn, truncate_zeroExtend_eq]) (lit32_trunc ρ imm)
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | subImm rd rn imm sf sup width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hrn := rd32_W hrep hp rn
      have h1 : Rep prof ρ (wr32 σ rd (nf (.rop .sub (rd32 p σ rn) (lit32 imm))))
          (s.setReg rd (addWithCarry (s.reg rn) (~~~imm) true).1) := by
        rw [addWithCarry_sub]; exact rep_wr32 hrep rd (rep_sub32_trunc hrn rfl)
      by_cases hf : (sf && !(sup && inIT)) = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 := rep_subFlags32 h1 (by rw [hrn, truncate_zeroExtend_eq]) (lit32_trunc ρ imm)
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | rsbImm rd rn imm sf sup width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hrn := rd32_W hrep hp rn
      rw [addWithCarry_comm (~~~s.reg rn) imm true]
      have h1 : Rep prof ρ (wr32 σ rd (nf (.rop .sub (lit32 imm) (rd32 p σ rn))))
          (s.setReg rd (addWithCarry imm (~~~s.reg rn) true).1) := by
        rw [addWithCarry_sub]; exact rep_wr32 hrep rd (rep_sub32_trunc rfl hrn)
      by_cases hf : (sf && !(sup && inIT)) = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 := rep_subFlags32 h1 (lit32_trunc ρ imm) (by rw [hrn, truncate_zeroExtend_eq])
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | addReg rd rn rm sh amt sf sup width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hrn := rd32_W hrep hp rn
      have hsv := shiftValT_W ρ (rd32_W hrep hp rm) sh amt s.flagC
      have h1 : Rep prof ρ (wr32 σ rd (nf (.rop .add (rd32 p σ rn) (shiftValT (rd32 p σ rm) sh amt))))
          (s.setReg rd (addWithCarry (s.reg rn) (shiftC (s.reg rm) sh amt s.flagC).1 false).1) := by
        rw [addWithCarry_add]; exact rep_wr32 hrep rd (rep_add32_trunc hrn hsv)
      by_cases hf : (sf && !(sup && inIT)) = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 := rep_addFlags32 h1 (by rw [hrn, truncate_zeroExtend_eq])
          (by rw [hsv, truncate_zeroExtend_eq])
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | subReg rd rn rm sh amt sf sup width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hrn := rd32_W hrep hp rn
      have hsv := shiftValT_W ρ (rd32_W hrep hp rm) sh amt s.flagC
      have h1 : Rep prof ρ (wr32 σ rd (nf (.rop .sub (rd32 p σ rn) (shiftValT (rd32 p σ rm) sh amt))))
          (s.setReg rd (addWithCarry (s.reg rn) (~~~(shiftC (s.reg rm) sh amt s.flagC).1) true).1) := by
        rw [addWithCarry_sub]; exact rep_wr32 hrep rd (rep_sub32_trunc hrn hsv)
      by_cases hf : (sf && !(sup && inIT)) = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 := rep_subFlags32 h1 (by rw [hrn, truncate_zeroExtend_eq])
          (by rw [hsv, truncate_zeroExtend_eq])
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | rsbReg rd rn rm sh amt sf =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hrn := rd32_W hrep hp rn
      have hsv := shiftValT_W ρ (rd32_W hrep hp rm) sh amt s.flagC
      rw [addWithCarry_comm (~~~s.reg rn) (shiftC (s.reg rm) sh amt s.flagC).1 true]
      have h1 : Rep prof ρ (wr32 σ rd (nf (.rop .sub (shiftValT (rd32 p σ rm) sh amt) (rd32 p σ rn))))
          (s.setReg rd (addWithCarry (shiftC (s.reg rm) sh amt s.flagC).1 (~~~s.reg rn) true).1) := by
        rw [addWithCarry_sub]; exact rep_wr32 hrep rd (rep_sub32_trunc hsv hrn)
      by_cases hsf : sf = true
      · simp only [hsf, ↓reduceIte]
        have h2 := rep_subFlags32 h1 (by rw [hsv, truncate_zeroExtend_eq])
          (by rw [hrn, truncate_zeroExtend_eq])
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | logImm op rd rn imm sf c? =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hres := logOpT_W ρ (rd32_W hrep hp rn) (b := lit32 imm) (y := imm) rfl op
      have h1 := rep_wr32Raw hrep rd hres
      by_cases hsf : sf = true
      · simp only [hsf, ↓reduceIte]
        have h2 := rep_nzcFlags32 h1 (by rw [hres, truncate_zeroExtend_eq])
          (by rw [setReg_flagC]; exact optCarry_ok c? s.flagC)
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | logReg op rd rn rm sh amt sf sup width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hsv := shiftValT_W ρ (rd32_W hrep hp rm) sh amt s.flagC
      have hres := logOpT_W ρ (rd32_W hrep hp rn) hsv op
      have h1 := rep_wr32Raw hrep rd hres
      by_cases hf : (sf && !(sup && inIT)) = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 := rep_nzcFlags32 h1 (by rw [hres, truncate_zeroExtend_eq])
          (by rw [setReg_flagC]; exact shiftCarryT_ok (s.reg rm) sh amt s.flagC)
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | shiftImm op rd rm amt sf sup width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hres := shiftValT_W ρ (rd32_W hrep hp rm) op amt s.flagC
      have h1 := rep_wr32Raw hrep rd hres
      by_cases hf : (sf && !(sup && inIT)) = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 := rep_nzcFlags32 h1 (by rw [hres, truncate_zeroExtend_eq])
          (by rw [setReg_flagC]; exact shiftCarryT_ok (s.reg rm) op amt s.flagC)
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | mul rd rn rm sf sup width =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      let rt := zx32T (nf (.rop .mul (rd32 p σ rn) (rd32 p σ rm)))
      have hres : rt.W ρ = (s.reg rn * s.reg rm).zeroExtend 64 := by
        dsimp only [rt]; rw [zx32T_W, rep_mul32_trunc (rd32_W hrep hp rn) (rd32_W hrep hp rm)]
      have h1 := rep_wr32Raw hrep rd hres
      by_cases hf : (sf && !(sup && inIT)) = true
      · simp only [hinIT_eq, hf, ↓reduceIte]
        have h2 : Rep prof ρ (nzcFlags32 (wr32Raw σ rd rt) rt none)
            ((s.setReg rd (s.reg rn * s.reg rm)).setNZC
              (s.reg rn * s.reg rm).msb (s.reg rn * s.reg rm == 0#32) s.flagC) := by
          rw [← setReg_flagC s rd (s.reg rn * s.reg rm)]
          exact rep_nzcFlags32 h1 (by rw [hres, truncate_zeroExtend_eq]) rfl
        exact rep_finish h2 (setReg_itState s rd _) hnextPc
      · simp only [hinIT_eq, hf, Bool.false_eq_true, ↓reduceIte]
        exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | mla rd rn rm ra =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hm := rep_mul32_trunc (rd32_W hrep hp rn) (rd32_W hrep hp rm)
      have h1 : Rep prof ρ (wr32 σ rd (nf (.rop .add (nf (.rop .mul (rd32 p σ rn) (rd32 p σ rm))) (rd32 p σ ra))))
          (s.setReg rd (s.reg rn * s.reg rm + s.reg ra)) := by
        apply rep_wr32 hrep rd
        rw [nf_W, Tm.W_rop, rd32_W hrep hp ra]
        have h1' := congrArg BitVec.toNat hm
        apply BitVec.eq_of_toNat_eq
        simp [evalR, BitVec.toNat_setWidth, BitVec.toNat_add,
          Nat.mod_eq_of_lt (s.reg ra).isLt] at h1' ⊢
        omega
      exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | mls rd rn rm ra =>
    dsimp only [stepExec]
    by_cases hrd : (rd == Reg4.pc) = true
    · simp [hrd] at hex
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      have hm := rep_mul32_trunc (rd32_W hrep hp rn) (rd32_W hrep hp rm)
      have h1 : Rep prof ρ (wr32 σ rd (nf (.rop .sub (rd32 p σ ra) (nf (.rop .mul (rd32 p σ rn) (rd32 p σ rm))))))
          (s.setReg rd (s.reg ra - s.reg rn * s.reg rm)) := by
        apply rep_wr32 hrep rd
        rw [nf_W, Tm.W_rop, rd32_W hrep hp ra]
        have h1' := congrArg BitVec.toNat hm
        have hra := (s.reg ra).isLt
        have hpr := (s.reg rn * s.reg rm).isLt
        apply BitVec.eq_of_toNat_eq
        simp [evalR, BitVec.toNat_setWidth, BitVec.toNat_sub,
          Nat.mod_eq_of_lt hra, Nat.mod_eq_of_lt (Nat.lt_trans hra pow32_lt_pow64)] at h1' ⊢
        omega
      exact rep_finish h1 (setReg_itState s rd _) hnextPc
  | ldr mw signed rt rn mode width =>
    dsimp only [stepExec]
    have ⟨hea, hwb⟩ := evalAddrModeT_ok hrep hp rn mode
    by_cases hal : aligned32 (evalAddrMode s rn mode).1 mw.bytes
    · simp only [hal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
      have hv := loadValT_W hld hrep.memEq hea mw signed hal
      cases hwbT : (evalAddrModeT p σ rn mode).2 <;> cases hwbV : (evalAddrMode s rn mode).2
      · simp only [hwbV] at hex
        by_cases hrt : (rt == Reg4.pc) = true
        · simp only [hrt, ↓reduceIte] at hex ⊢
          by_cases hmw : (mw != .w) = true
          · simp [hmw] at hex
          · simp only [hmw, Bool.false_eq_true, ↓reduceIte] at hex ⊢
            cases hbx : bxWritePC (loadMemVal s.mem (evalAddrMode s rn mode).1 mw signed) with
            | none => simp [hbx] at hex
            | some tgt =>
              simp only [hbx, Option.map_some, Option.some.injEq] at hex; subst hex
              exact rep_bx_finish hrep hv hbx rfl
        · simp only [hrt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢; subst hex
          exact rep_finish (rep_wr32Raw hrep rt hv) (setReg_itState s rt _) hnextPc
      · simp [hwbT, hwbV] at hwb
      · simp [hwbT, hwbV] at hwb
      · rename_i wbT wbV
        simp only [hwbT, hwbV] at hwb
        simp only [hwbV] at hex
        have h1 : Rep prof ρ (if rn == Reg4.pc then σ else wr32Raw σ rn wbT)
            (if rn == Reg4.pc then s else s.setReg rn wbV) := by
          split
          · exact hrep
          · exact rep_wr32Raw hrep rn hwb
        have hit1' : (if rn == Reg4.pc then s else s.setReg rn wbV).itState = it := by
          split
          · rfl
          · exact setReg_itState s rn wbV
        by_cases hrt : (rt == Reg4.pc) = true
        · simp only [hrt, ↓reduceIte] at hex ⊢
          by_cases hmw : (mw != .w) = true
          · simp [hmw] at hex
          · simp only [hmw, Bool.false_eq_true, ↓reduceIte] at hex ⊢
            cases hbx : bxWritePC (loadMemVal s.mem (evalAddrMode s rn mode).1 mw signed) with
            | none => simp [hbx] at hex
            | some tgt =>
              simp only [hbx, Option.map_some, Option.some.injEq] at hex; subst hex
              exact rep_bx_finish h1 hv hbx hit1'
        · simp only [hrt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢; subst hex
          exact rep_finish (rep_wr32Raw h1 rt hv) (by rw [setReg_itState, hit1']) hnextPc
    · simp [hal] at hex
  | str mw rt rn mode width =>
    dsimp only [stepExec]
    by_cases hrt : (rt == Reg4.pc) = true
    · simp [hrt] at hex
    · simp only [hrt, Bool.false_eq_true, Bool.or_false, ↓reduceIte] at hex ⊢
      by_cases hal : aligned32 (evalAddrMode s rn mode).1 mw.bytes
      · simp only [hal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex
        subst hex
        have ⟨hea, hwb⟩ := evalAddrModeT_ok hrep hp rn mode
        have hnw : (evalAddrMode s rn mode).1.toNat + mw.bytes ≤ 2 ^ 32 :=
          aligned32_noWrap (by cases mw <;> simp [MemWidth.bytes]) hal
        have hrv := rd32_W hrep hp rt
        have hrv64 : (s.reg rt).toNat < 2 ^ 64 := Nat.lt_trans (s.reg rt).isLt pow32_lt_pow64
        have hst : (Tm.st mw.bytes σ.mem (evalAddrModeT p σ rn mode).1 (rd32 p σ rt)).M ρ =
            embedMem (Armv7em.writeLE s.mem (evalAddrMode s rn mode).1 (s.reg rt).toNat mw.bytes) := by
          rw [Tm.M_st, hrep.memEq, hea, hrv]
          simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hrv64]
          exact (writeLE_embedMem s.mem (s.reg rt).toNat mw.bytes _ hnw).symm
        have h1 := rep_setMem hrep hst
        let σ1 : Side := { σ with mem := .st mw.bytes σ.mem (evalAddrModeT p σ rn mode).1 (rd32 p σ rt) }
        let s1 : State := s.setMem (Armv7em.writeLE s.mem (evalAddrMode s rn mode).1 (s.reg rt).toNat mw.bytes)
        cases hwbT : (evalAddrModeT p σ rn mode).2 <;> cases hwbV : (evalAddrMode s rn mode).2
        · exact rep_finish h1 rfl hnextPc
        · simp [hwbT, hwbV] at hwb
        · simp [hwbT, hwbV] at hwb
        · rename_i wbT wbV
          simp only [hwbT, hwbV] at hwb
          have h2 : Rep prof ρ (if rn == Reg4.pc then σ1 else wr32Raw σ1 rn wbT)
              (if rn == Reg4.pc then s1 else s1.setReg rn wbV) := by
            split
            · exact h1
            · exact rep_wr32Raw h1 rn hwb
          have hit2 : (if rn == Reg4.pc then s1 else s1.setReg rn wbV).itState = it := by
            split
            · rfl
            · exact setReg_itState s1 rn wbV
          exact rep_finish h2 hit2 hnextPc
      · simp [hal] at hex
  | ldrLit mw signed rt imm width =>
    dsimp only [stepExec]
    rw [← hpc32]
    by_cases hal : aligned32 (alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm) mw.bytes
    · simp only [hal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex ⊢
      have hv := loadValT_W hld hrep.memEq (a := alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm)
        (at_ := lit32 _) rfl mw signed hal
      by_cases hrt : (rt == Reg4.pc) = true
      · simp only [hrt, ↓reduceIte] at hex ⊢
        by_cases hmw : (mw != .w) = true
        · simp [hmw] at hex
        · simp only [hmw, Bool.false_eq_true, ↓reduceIte] at hex ⊢
          cases hbx : bxWritePC (loadMemVal s.mem (alignDown4 (s.pc + 4#32) + BitVec.ofInt 32 imm) mw signed) with
          | none => simp [hbx] at hex
          | some tgt =>
            simp only [hbx, Option.map_some, Option.some.injEq] at hex
            subst hex
            exact rep_bx_finish hrep hv hbx rfl
      · simp only [hrt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
        subst hex
        have h1 := rep_wr32Raw hrep rt hv
        exact rep_finish h1 (setReg_itState s rt _) hnextPc
    · simp [hal] at hex
  | ldrd rt rt2 rn mode =>
    dsimp only [stepExec]
    by_cases hbad : (rt == Reg4.pc || rt2 == Reg4.pc || rt == rt2) = true
    · rcases Bool.or_eq_true_iff.1 hbad with h12 | h3
      · rcases Bool.or_eq_true_iff.1 h12 with h1 | h2
        · simp [h1] at hex
        · simp [h2] at hex
      · simp [h3] at hex
    · have hbad' : (rt == Reg4.pc) = false ∧ (rt2 == Reg4.pc) = false ∧ (rt == rt2) = false := by
        cases h1 : (rt == Reg4.pc) <;> cases h2 : (rt2 == Reg4.pc) <;> cases h3 : (rt == rt2) <;>
          simp [h1, h2, h3] at hbad ⊢
      simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      simp only [hbad'.1, hbad'.2.1, hbad'.2.2, Bool.or_false] at hex
      by_cases hal : aligned32 (evalDualMode s rn mode).1 4
      · simp only [hal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex
        subst hex
        have ⟨hea, hwb⟩ := evalDualModeT_ok hrep hp rn mode
        have hea2 := rep_add4_W hea
        have hal2 := aligned32_add4 hal
        have hv1 : (ld .lwu σ.mem (evalDualModeT p σ rn mode).1).W ρ =
            (Armv7em.read32 s.mem (evalDualMode s rn mode).1).zeroExtend 64 := by
          simpa [loadValT, loadMemVal] using loadValT_W hld hrep.memEq hea .w false hal
        have hv2 : (ld .lwu σ.mem (zx32T (nf (.rop .add (evalDualModeT p σ rn mode).1 (.lit 4#64))))).W ρ =
            (Armv7em.read32 s.mem ((evalDualMode s rn mode).1 + 4#32)).zeroExtend 64 := by
          simpa [loadValT, loadMemVal] using loadValT_W hld hrep.memEq hea2 .w false hal2
        cases hwbT : (evalDualModeT p σ rn mode).2 <;> cases hwbV : (evalDualMode s rn mode).2
        · exact rep_finish (rep_wr32Raw (rep_wr32Raw hrep rt hv1) rt2 hv2)
            (by rw [setReg_itState, setReg_itState]) hnextPc
        · simp [hwbT, hwbV] at hwb
        · simp [hwbT, hwbV] at hwb
        · rename_i wbT wbV
          simp only [hwbT, hwbV] at hwb
          have h1 : Rep prof ρ (if rn == Reg4.pc then σ else wr32Raw σ rn wbT)
              (if rn == Reg4.pc then s else s.setReg rn wbV) := by
            split
            · exact hrep
            · exact rep_wr32Raw hrep rn hwb
          have hit1 : (if rn == Reg4.pc then s else s.setReg rn wbV).itState = it := by
            split
            · rfl
            · exact setReg_itState s rn wbV
          exact rep_finish (rep_wr32Raw (rep_wr32Raw h1 rt hv1) rt2 hv2)
            (by rw [setReg_itState, setReg_itState, hit1]) hnextPc
      · simp [hal] at hex
  | strd rt rt2 rn mode =>
    dsimp only [stepExec]
    by_cases hbad : (rt == Reg4.pc || rt2 == Reg4.pc) = true
    · rcases Bool.or_eq_true_iff.1 hbad with h1 | h2
      · simp [h1] at hex
      · simp [h2] at hex
    · have hbad' : (rt == Reg4.pc) = false ∧ (rt2 == Reg4.pc) = false := by
        cases h1 : (rt == Reg4.pc) <;> cases h2 : (rt2 == Reg4.pc) <;> simp [h1, h2] at hbad ⊢
      simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      simp only [hbad'.1, hbad'.2, Bool.or_false] at hex
      by_cases hal : aligned32 (evalDualMode s rn mode).1 4
      · simp only [hal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex
        subst hex
        have ⟨hea, hwb⟩ := evalDualModeT_ok hrep hp rn mode
        have hea2 := rep_add4_W hea
        have hal2 := aligned32_add4 hal
        have hnw1 := aligned32_noWrap (Or.inr (Or.inr rfl)) hal
        have hnw2 := aligned32_noWrap (Or.inr (Or.inr rfl)) hal2
        have hrt1 := rd32_W hrep hp rt
        have hrt2 := rd32_W hrep hp rt2
        have hm1 : (Tm.st 4 σ.mem (evalDualModeT p σ rn mode).1 (rd32 p σ rt)).M ρ =
            embedMem (Armv7em.writeLE s.mem (evalDualMode s rn mode).1 (s.reg rt).toNat 4) := by
          rw [Tm.M_st, hrep.memEq, hea, hrt1]
          simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (s.reg rt).isLt pow32_lt_pow64)]
          exact (writeLE_embedMem s.mem (s.reg rt).toNat 4 _ hnw1).symm
        have hm2 : (Tm.st 4 (Tm.st 4 σ.mem (evalDualModeT p σ rn mode).1 (rd32 p σ rt))
            (zx32T (nf (.rop .add (evalDualModeT p σ rn mode).1 (.lit 4#64)))) (rd32 p σ rt2)).M ρ =
            embedMem (Armv7em.writeLE (Armv7em.writeLE s.mem (evalDualMode s rn mode).1 (s.reg rt).toNat 4)
              ((evalDualMode s rn mode).1 + 4#32) (s.reg rt2).toNat 4) := by
          rw [Tm.M_st, hm1, hea2, hrt2]
          simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (s.reg rt2).isLt pow32_lt_pow64)]
          exact (writeLE_embedMem _ (s.reg rt2).toNat 4 _ hnw2).symm
        have h1 := rep_setMem hrep hm2
        let σ1 : Side := { σ with mem := (.st 4 (.st 4 σ.mem (evalDualModeT p σ rn mode).1 (rd32 p σ rt))
            (zx32T (nf (.rop .add (evalDualModeT p σ rn mode).1 (.lit 4#64)))) (rd32 p σ rt2)) }
        let s1 : State := s.setMem (Armv7em.writeLE (Armv7em.writeLE s.mem (evalDualMode s rn mode).1 (s.reg rt).toNat 4)
            ((evalDualMode s rn mode).1 + 4#32) (s.reg rt2).toNat 4)
        cases hwbT : (evalDualModeT p σ rn mode).2 <;> cases hwbV : (evalDualMode s rn mode).2
        · exact rep_finish h1 rfl hnextPc
        · simp [hwbT, hwbV] at hwb
        · simp [hwbT, hwbV] at hwb
        · rename_i wbT wbV
          simp only [hwbT, hwbV] at hwb
          have h2 : Rep prof ρ (if rn == Reg4.pc then σ1 else wr32Raw σ1 rn wbT)
              (if rn == Reg4.pc then s1 else s1.setReg rn wbV) := by
            split
            · exact h1
            · exact rep_wr32Raw h1 rn hwb
          have hit2 : (if rn == Reg4.pc then s1 else s1.setReg rn wbV).itState = it := by
            split
            · rfl
            · exact setReg_itState s1 rn wbV
          exact rep_finish h2 hit2 hnextPc
      · simp [hal] at hex
  | push rl width =>
    dsimp only [stepExec]
    by_cases hbad : (rl.getLsbD 13 || rl.getLsbD 15) = true
    · simp only [hbad, ↓reduceIte] at hex; cases hex
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hex ⊢
      by_cases hal : aligned32 (s.reg Reg4.sp - BitVec.ofNat 32 (4 * popcount16 rl)) 4
      · simp only [hal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex
        subst hex
        have hsp : (zx32T (nf (.rop .sub (rd32 p σ Reg4.sp) (lit32 (BitVec.ofNat 32 (4 * popcount16 rl)))))).W ρ =
            (s.reg Reg4.sp - BitVec.ofNat 32 (4 * popcount16 rl)).zeroExtend 64 := by
          rw [zx32T_W, rep_sub32_trunc (rd32_W hrep hp Reg4.sp) rfl]
        have hm' := storeRegsT_ok hrep hp (regListIndices rl) σ.mem s.mem _ _ hrep.memEq hsp hal
        have h1 := rep_wr32Raw (rep_setMem hrep hm') Reg4.sp hsp
        exact rep_finish h1 (setReg_itState (s.setMem _) Reg4.sp _) hnextPc
      · simp [hal] at hex
  | pop rl width =>
    dsimp only [stepExec]
    by_cases hbad : rl.getLsbD 13 = true
    · simp only [hbad, ↓reduceIte] at hex; cases hex
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hex ⊢
      by_cases hal : aligned32 (s.reg Reg4.sp) 4
      · simp only [hal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
        have hsp0 := rd32_W hrep hp Reg4.sp
        have hnewSp : (zx32T (nf (.rop .add (rd32 p σ Reg4.sp) (lit32 (BitVec.ofNat 32 (4 * popcount16 rl)))))).W ρ =
            (s.reg Reg4.sp + BitVec.ofNat 32 (4 * popcount16 rl)).zeroExtend 64 := by
          rw [zx32T_W, rep_add32_trunc hsp0 rfl]
        have ⟨h1, hpcv⟩ := loadRegsT_ok hld σ.mem s.mem hrep.memEq (regListIndices rl) σ s _ _ hrep hsp0 hal
        have h2 := rep_wr32Raw h1 Reg4.sp hnewSp
        have hit2 : ((loadRegs s s.mem (s.reg Reg4.sp) (regListIndices rl)).1.setReg Reg4.sp
            (s.reg Reg4.sp + BitVec.ofNat 32 (4 * popcount16 rl))).itState = it := by
          rw [setReg_itState, loadRegs_itState]
        cases hT : (loadRegsT ld σ σ.mem (rd32 p σ Reg4.sp) (regListIndices rl)).2 <;>
          cases hV : (loadRegs s s.mem (s.reg Reg4.sp) (regListIndices rl)).2
        · simp only [hV, Option.some.injEq] at hex; subst hex
          exact rep_finish h2 hit2 hnextPc
        · simp [hT, hV] at hpcv
        · simp [hT, hV] at hpcv
        · rename_i t v
          simp only [hT, hV] at hpcv
          simp only [hV] at hex
          cases hbx : bxWritePC v with
          | none => simp [hbx] at hex
          | some tgt =>
            simp only [hbx, Option.map_some, Option.some.injEq] at hex
            subst hex
            exact rep_bx_finish h2 hpcv hbx hit2
      · simp [hal] at hex
  | ldm rn rl wb width =>
    dsimp only [stepExec]
    by_cases hrn : (rn == Reg4.pc) = true
    · simp only [hrn, ↓reduceIte] at hex; cases hex
    · simp only [hrn, Bool.false_eq_true, ↓reduceIte] at hex ⊢
      by_cases hal : aligned32 (s.reg rn) 4
      · simp only [hal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
        have hbase := rd32_W hrep hp rn
        have hnewB : (zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofNat 32 (4 * popcount16 rl)))))).W ρ =
            (s.reg rn + BitVec.ofNat 32 (4 * popcount16 rl)).zeroExtend 64 := by
          rw [zx32T_W, rep_add32_trunc hbase rfl]
        have ⟨h1, hpcv⟩ := loadRegsT_ok hld σ.mem s.mem hrep.memEq (regListIndices rl) σ s _ _ hrep hbase hal
        have h2 : Rep prof ρ
            (if wb && !rl.getLsbD rn.val then
              wr32Raw (loadRegsT ld σ σ.mem (rd32 p σ rn) (regListIndices rl)).1 rn
                (zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofNat 32 (4 * popcount16 rl))))))
            else (loadRegsT ld σ σ.mem (rd32 p σ rn) (regListIndices rl)).1)
            (if wb && !rl.getLsbD rn.val then
              (loadRegs s s.mem (s.reg rn) (regListIndices rl)).1.setReg rn
                (s.reg rn + BitVec.ofNat 32 (4 * popcount16 rl))
            else (loadRegs s s.mem (s.reg rn) (regListIndices rl)).1) := by
          split
          · exact rep_wr32Raw h1 rn hnewB
          · exact h1
        have hit2 : (if wb && !rl.getLsbD rn.val then
              (loadRegs s s.mem (s.reg rn) (regListIndices rl)).1.setReg rn
                (s.reg rn + BitVec.ofNat 32 (4 * popcount16 rl))
            else (loadRegs s s.mem (s.reg rn) (regListIndices rl)).1).itState = it := by
          split
          · rw [setReg_itState, loadRegs_itState]
          · exact loadRegs_itState _ _ _ _
        cases hT : (loadRegsT ld σ σ.mem (rd32 p σ rn) (regListIndices rl)).2 <;>
          cases hV : (loadRegs s s.mem (s.reg rn) (regListIndices rl)).2
        · simp only [hV, Option.some.injEq] at hex; subst hex
          exact rep_finish h2 hit2 hnextPc
        · simp [hT, hV] at hpcv
        · simp [hT, hV] at hpcv
        · rename_i t v
          simp only [hT, hV] at hpcv
          simp only [hV] at hex
          cases hbx : bxWritePC v with
          | none => simp [hbx] at hex
          | some tgt =>
            simp only [hbx, Option.map_some, Option.some.injEq] at hex
            subst hex
            exact rep_bx_finish h2 hpcv hbx hit2
      · simp [hal] at hex
  | stm rn rl wb width =>
    dsimp only [stepExec]
    by_cases hbad : (rn == Reg4.pc || rl.getLsbD 15) = true
    · simp only [hbad, ↓reduceIte] at hex; cases hex
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hex ⊢
      by_cases hal : aligned32 (s.reg rn) 4
      · simp only [hal, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex
        subst hex
        have hbase := rd32_W hrep hp rn
        have hm' := storeRegsT_ok hrep hp (regListIndices rl) σ.mem s.mem _ _ hrep.memEq hbase hal
        have h1 := rep_setMem hrep hm'
        have hnewB : (zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofNat 32 (4 * popcount16 rl)))))).W ρ =
            (s.reg rn + BitVec.ofNat 32 (4 * popcount16 rl)).zeroExtend 64 := by
          rw [zx32T_W, rep_add32_trunc hbase rfl]
        have h2 : Rep prof ρ
            (if wb then wr32Raw { σ with mem := storeRegsT p σ.mem (rd32 p σ rn) σ (regListIndices rl) } rn
              (zx32T (nf (.rop .add (rd32 p σ rn) (lit32 (BitVec.ofNat 32 (4 * popcount16 rl))))))
            else { σ with mem := storeRegsT p σ.mem (rd32 p σ rn) σ (regListIndices rl) })
            (if wb then (s.setMem (storeRegs s.mem (s.reg rn) s (regListIndices rl))).setReg rn
              (s.reg rn + BitVec.ofNat 32 (4 * popcount16 rl))
            else s.setMem (storeRegs s.mem (s.reg rn) s (regListIndices rl))) := by
          split
          · exact rep_wr32Raw h1 rn hnewB
          · exact h1
        have hit2 : (if wb then (s.setMem (storeRegs s.mem (s.reg rn) s (regListIndices rl))).setReg rn
              (s.reg rn + BitVec.ofNat 32 (4 * popcount16 rl))
            else s.setMem (storeRegs s.mem (s.reg rn) s (regListIndices rl))).itState = it := by
          split
          · exact setReg_itState _ _ _
          · rfl
        exact rep_finish h2 hit2 hnextPc
      · simp [hal] at hex
  | b imm width =>
    dsimp only [stepExec]
    rw [← hpc32]
    by_cases hodd : ((s.pc + 4#32) + BitVec.ofInt 32 imm).getLsbD 0 = true
    · simp only [hodd, ↓reduceIte] at hex; cases hex
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hex ⊢
      subst hex
      exact rep_finish hrep rfl rfl
  | bx rm =>
    dsimp only [stepExec]
    cases hbx : bxWritePC (s.reg rm) with
    | none => simp [hbx] at hex
    | some tgt =>
      simp only [hbx, Option.map_some, Option.some.injEq] at hex
      subst hex
      exact rep_bx_finish hrep (rd32_W hrep hp rm) hbx rfl
  | it firstCond mask =>
    dsimp only [stepExec]
    by_cases hbad : (firstCond == 0xF#4 || mask == 0#4) = true
    · simp [hbad] at hex
    · simpa [hbad, Cov, Rel.Gen.Covers]
  | fpUnsupported _ => simp at hex
  | sysUnsupported _ _ => simp at hex
  | _ => exact trivial

private theorem flowPc_sound {prof : Profile} {ρ : Env} {σ : Side}
    {s : Shared.MState 32 Lower.Reg Lower.Aux} (hrep : Rep prof ρ σ (Lower.unview s))
    {u : Tm} (hu : σ.pc.map Tm.lit = some u) : (u.W ρ).setWidth 32 = s.pc := by
  cases hp : σ.pc with
  | none => simp [hp] at hu
  | some p =>
    simp only [hp, Option.map_some, Option.some.injEq] at hu
    subst u
    exact (Rep.pc32 hrep hp).symm

private abbrev ScratchHolds (ρ : Env) (scratch : Option Tm)
    (s : Shared.MState 32 Lower.Reg Lower.Aux) : Prop :=
  ∀ {u : Tm}, scratch = some u → (u.W ρ).setWidth 32 = s.reg none

private abbrev AlignedWords (ρ : Env) (words : List Tm) : Prop :=
  ∀ word ∈ words, ((word.W ρ).setWidth 32).toNat % 4 = 0

private abbrev FlowHolds (prof : Profile) (ρ : Env) (q : FlowState)
    (s : Shared.MState 32 Lower.Reg Lower.Aux) : Prop :=
  Rep prof ρ q.side (Lower.unview s) ∧ ScratchHolds ρ q.scratch s ∧ AlignedWords ρ q.aligned

private theorem flowReg_sound {prof : Profile} {ρ : Env} {σ : Side}
    {s : Shared.MState 32 Lower.Reg Lower.Aux} {scratch : Option Tm}
    (hrep : Rep prof ρ σ (Lower.unview s)) (hs : ScratchHolds ρ scratch s)
    {r : Lower.Reg} {u : Tm} (hu : flowReg σ scratch r = some u) : (u.W ρ).setWidth 32 = s.reg r := by
  cases r with
  | none => exact hs hu
  | some r =>
    by_cases hlt : r.val < 15
    · simp only [flowReg, hlt, ↓reduceIte, Option.some.injEq] at hu
      subst u
      have hr : r.val < 32 := by omega
      rw [Rep.regEq hrep hr]
      simp [regN, hlt, Lower.unview]
    · simp [flowReg, hlt] at hu

private theorem flowFlag_sound {prof : Profile} {ρ : Env} {σ : Side}
    {s : Shared.MState 32 Lower.Reg Lower.Aux} (hrep : Rep prof ρ σ (Lower.unview s))
    {f : Shared.FlagBit} {u : Tm} (hu : flowFlag σ f = some u) :
    u.B ρ = s.flags.get f := by
  have get {index : Nat} (hi : index < 7) (h : flagT σ (32 + index) = some u) :
      u.B ρ = flagOf (Lower.unview s) index := by
    dsimp only [flagT] at h
    split at h
    · rename_i hb
      cases h
      exact hrep.2.2.2.1 index hi hb
    · cases h
  cases f with
  | n => exact get (index := 0) (by decide) hu
  | z => exact get (index := 1) (by decide) hu
  | c => exact get (index := 2) (by decide) hu
  | v => exact get (index := 3) (by decide) hu
  | q => cases hu

private theorem flowWord_sound {prof : Profile} {ρ : Env} {σ : Side}
    {s : Shared.MState 32 Lower.Reg Lower.Aux}
    {scratch : Option Tm} {e : Shared.VExp 32 Lower.Reg} {t : Tm}
    (hrep : Rep prof ρ σ (Lower.unview s)) (hs : ScratchHolds ρ scratch s)
    (hword : flowWord σ scratch e = some t) : (t.W ρ).truncate 32 = e.eval s :=
  Generic.Rel.wordUsing_sound (by decide : 32 ≤ 64) (flowReg_sound hrep hs)
    (flowPc_sound hrep) (flowFlag_sound hrep) hword

private theorem loadAccess32_value (acc : Shared.Access) (mem : Addr32 → Byte) (addr : Addr32) :
    Shared.loadVal mem (loadAccess32 acc) addr = Shared.loadVal mem acc addr := by
  cases hs : acc.signed <;> by_cases hb : acc.bytes = 4 <;>
    simp [loadAccess32, Shared.loadVal, hs, hb]
  rw [hb, BitVec.signExtend_eq_setWidth_of_le _ (by decide)]
  simp

private theorem smallAligned_sound {acc : Shared.Access} (h : smallAligned acc = true) :
    acc.align = acc.bytes ∧ (acc.bytes = 1 ∨ acc.bytes = 2 ∨ acc.bytes = 4) := by
  obtain ⟨halign, hwidth⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨eq_of_beq halign, by simpa using List.contains_iff_mem.mp hwidth⟩

private theorem accessAligned_sound {prof : Profile} {ρ : Env} {q : Side}
    {s : Shared.MState 32 Lower.Reg Lower.Aux} {scratch : Option Tm} {known : List Tm}
    (hq : Rep prof ρ q (Lower.unview s)) (hs : ScratchHolds ρ scratch s) (hk : AlignedWords ρ known)
    {acc : Shared.Access} {ea : Shared.VExp 32 Lower.Reg} {a : Tm}
    (ha : flowWord q scratch ea = some a)
    (h : accessAligned q scratch known acc ea = true)
    (hA : decide ((ea.eval s).toNat % acc.align = 0) = true) :
    (acc.bytes = 1 ∨ acc.bytes = 2 ∨ acc.bytes = 4) ∧
      (ea.eval s).toNat + acc.bytes ≤ 2 ^ 32 := by
  rcases Bool.or_eq_true_iff.mp h with hsmall | hoffset
  · obtain ⟨halign, hbytes⟩ := smallAligned_sound hsmall
    exact ⟨hbytes, aligned32_noWrap hbytes (halign ▸ of_decide_eq_true hA)⟩
  · obtain ⟨h4, hKnown⟩ := Bool.and_eq_true_iff.mp hoffset
    have h4 : acc.bytes = 4 := eq_of_beq h4
    change ((flowWord q scratch ea).any fun a => known.any fun b =>
      Generic.Rel.alignedOffset 4 b a) = true at hKnown
    rw [ha] at hKnown
    obtain ⟨base, hm, hoff⟩ := List.any_eq_true.mp hKnown
    have hmod := Generic.Rel.alignedOffset_mod (w := 32) (by decide : 4 ∣ 2 ^ 32)
      (by decide : 4 ∣ 2 ^ 64) hoff ρ
    have hal : aligned32 (ea.eval s) 4 := by
      have ha' := flowWord_sound hq hs ha
      change (a.W ρ).setWidth 32 = ea.eval s at ha'
      rw [ha', hk base hm] at hmod
      exact hmod
    exact ⟨Or.inr (Or.inr h4), h4 ▸ aligned32_noWrap (Or.inr (Or.inr rfl)) hal⟩

private theorem guardAlignment_sound {prof : Profile} {ρ : Env} {q : Side}
    {s : Shared.MState 32 Lower.Reg Lower.Aux} {scratch : Option Tm}
    (hq : Rep prof ρ q (Lower.unview s)) (hs : ScratchHolds ρ scratch s)
    {c : Shared.CExp 32 Lower.Reg} {u : Tm}
    (ha : guardAlignment q scratch c = some u) (hc : c.eval s = true) :
    ((u.W ρ).setWidth 32).toNat % 4 = 0 := by
  unfold guardAlignment at ha
  split at ha
  · split at ha
    · rename_i hm
      obtain ⟨rfl, rfl⟩ := hm
      have hu := flowWord_sound hq hs ha
      change (u.W ρ).setWidth 32 = _ at hu
      rw [hu]
      change (Lower.alignedWord _).eval s = true at hc
      rw [Lower.alignedWord_sound] at hc
      exact of_decide_eq_true hc
    · cases ha
  · cases ha

private theorem flowJump_sound {prof : Profile} {ρ : Env} {q q' : Side} {s : State}
    {target : Tm} {addr : Addr32} (hq : Rep prof ρ q s)
    (haddr : (target.W ρ).truncate 32 = addr) (hjump : flowJump q target = some q') :
    Rep prof ρ q' (s.setPc addr) := by
  unfold flowJump at hjump
  split at hjump
  · cases hjump
    refine ⟨?_, hq.2⟩
    exact congrArg (BitVec.zeroExtend 64) haddr.symm
  · rename_i t _
    split at hjump
    · rename_i hret
      cases hjump
      refine ⟨?_, hq.2⟩
      change addr.zeroExtend 64 = retPc32 (ρ.w 14)
      have heq : (retPc32 (ρ.w 14)).truncate 32 = addr := by
        rw [← isEntryRetPc32_sound hret]; exact haddr
      rw [← heq, zeroExtend_truncate_eq]
      unfold retPc32
      rw [BitVec.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (show (0xFFFFFFFE#64).toNat < 2 ^ 32 by decide)
    · cases hjump

private theorem rep_writeIT {prof : Profile} {ρ : Env} {σ : Side} {s : State}
    (h : Rep prof ρ σ s) (it : BitVec 8) :
    Rep prof ρ (setIT σ it) { s with itState := it } := by
  obtain ⟨hpc, hlive, hreg, hfl, hmem, _⟩ := h
  refine ⟨hpc, hlive, ?_, ?_, hmem, ?_⟩
  · intro r hr
    have hne : r ≠ slotIT := by dsimp [slotIT]; omega
    simpa only [setIT, Gen.get, Gen.set, hne, ↓reduceIte, mach, regN] using hreg r hr
  · intro k hk hb
    have hk7 : k < 7 := hk
    have hne : 32 + k ≠ slotIT := by dsimp [slotIT]; omega
    simp only [setIT, Gen.get, Gen.set, hne, ↓reduceIte] at hb ⊢
    exact hfl k hk hb
  · change itRep ρ (setIT σ it).regs { s with itState := it }
    simp [itRep, setIT, Gen.set]

private theorem flowCarry_sound {prof : Profile} {ρ : Env} {q : Side}
    {s : Shared.MState 32 Lower.Reg Lower.Aux} {scratch : Option Tm}
    (hq : Rep prof ρ q (Lower.unview s)) (hs : ScratchHolds ρ scratch s)
    (c : Shared.CExp 32 Lower.Reg) :
    match flowCarry q scratch c with
    | some ct => ct.isB = true → ct.B ρ = c.eval s
    | none => c.eval s = (Lower.unview s).flagC := by
  have fallback (c : Shared.CExp 32 Lower.Reg) :
      let term := (Generic.Rel.condition (flowReg q scratch) (q.pc.map Tm.lit) (flowFlag q) c).getD unk
      term.isB = true → term.B ρ = c.eval s := by
    intro term hb
    cases hc : Generic.Rel.condition (flowReg q scratch) (q.pc.map Tm.lit) (flowFlag q) c with
    | none => simp [term, hc, unk, Tm.isB] at hb
    | some u =>
      simpa [term, hc] using Generic.Rel.condition_sound (by decide : 32 ≤ 64)
        (flowReg_sound hq hs) (flowPc_sound hq) (flowFlag_sound hq) hc
  cases c
  case flag f => cases f <;> first | exact rfl | exact fallback _
  all_goals exact fallback _

private theorem flowLoad_sound {prof : Profile} {ρ : Env} {q : Side} {s : Shared.MState 32 Lower.Reg Lower.Aux}
    {ld : LdOp → Tm → Tm → Tm} {scratch : Option Tm} {known : List Tm}
    {acc : Shared.Access} {ea : Shared.VExp 32 Lower.Reg} {word : Tm}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    (hq : Rep prof ρ q (Lower.unview s)) (hs : ScratchHolds ρ scratch s)
    (hk : AlignedWords ρ known) (habs : flowLoad ld q scratch known acc ea = some word)
    (hA : decide ((ea.eval s).toNat % acc.align = 0) = true) :
    word.W ρ = (Shared.loadVal s.mem acc (ea.eval s)).zeroExtend 64 := by
  unfold flowLoad at habs
  split at habs
  · rename_i hsmall
    obtain ⟨a, ha, habs⟩ := Option.bind_eq_some_iff.mp habs
    obtain ⟨value, hvalue, heq⟩ := Option.bind_eq_some_iff.mp habs
    change some (if (loadAccess32 acc).signed then zx32T value else value) = some word at heq
    cases heq
    obtain ⟨hbytes, hspan⟩ := accessAligned_sound hq hs hk ha hsmall hA
    have haddr : (Generic.Rel.low 32 a).W ρ = (ea.eval s).zeroExtend 64 := by
      have h := flowWord_sound hq hs ha
      change (a.W ρ).setWidth 32 = ea.eval s at h
      rw [Generic.Rel.low_sound, h]
    have hmem : ∀ x : Addr32, q.mem.M ρ (x.setWidth 64) = s.mem x := by
      intro x
      rw [Rep.memEq hq]
      exact embedMem_widen s.mem x
    have hv := Generic.Rel.loadTerm_lowWidth (by decide : 32 ≤ 64) hld hvalue
      hmem haddr hspan
    rw [loadAccess32_value] at hv
    cases hsign : (loadAccess32 acc).signed
    · have hb := Generic.Rel.loadTerm_unsigned_bound hld hvalue hsign
      have hb : (value.W ρ).toNat < 2 ^ 32 := by
        change (value.W ρ).toNat < 2 ^ (8 * acc.bytes) at hb
        rcases hbytes with h | h | h <;> rw [h] at hb <;> omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hv]
      exact (zeroExtend_truncate_eq hb).symm
    · simp only [↓reduceIte, zx32T_W]
      exact congrArg (BitVec.zeroExtend 64) hv
  · cases habs

private theorem wideProduct_sound (ρ : Env) (signed : Bool) (a b : Tm) :
    (wideProduct signed a b).W ρ =
      mulWideWord signed ((a.W ρ).setWidth 32) ((b.W ρ).setWidth 32) := by
  cases signed <;>
    simp only [wideProduct, mulWideWord, Bool.false_eq_true, ↓reduceIte, nf_W,
      Tm.W_rop, evalR, zx32T_W, sx32T_W, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]

private theorem wideAccumulate_sound (ρ : Env) (p lo hi : Tm) :
    (wideAccumulate p lo hi).W ρ =
      p.W ρ + (((hi.W ρ).setWidth 32) ++ ((lo.W ρ).setWidth 32)) := by
  simp only [wideAccumulate, nf_W, Tm.W_rop, evalR, nfSh_W, evalSh,
    zx32T_W, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  rw [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]

private theorem wideMultiplyTerm_sound (ρ : Env) (signed accumulate : Bool)
    {args : List Tm} {p : Tm} (h : wideMultiplyTerm signed accumulate args = some p) :
    Lower.wideMultiplyWords signed accumulate (args.map fun u => (u.W ρ).setWidth 32) =
      Lower.splitWideWord (p.W ρ) := by
  unfold wideMultiplyTerm at h
  split at h
  · cases h
    simp only [List.map_cons, List.map_nil, Lower.wideMultiplyWords, wideProduct_sound]
  · cases h
    simp only [List.map_cons, List.map_nil, Lower.wideMultiplyWords, wideAccumulate_sound,
      wideProduct_sound]
  · cases h

private theorem flowRegs_sound {prof : Profile} {ρ : Env} {σ : Side}
    {s : Shared.MState 32 Lower.Reg Lower.Aux} {scratch : Option Tm}
    (hrep : Rep prof ρ σ (Lower.unview s)) (hs : ScratchHolds ρ scratch s)
    {src : List Lower.Reg} {args : List Tm} (h : src.mapM (flowReg σ scratch) = some args) :
    args.map (fun u => (u.W ρ).setWidth 32) = src.map s.reg := by
  induction src generalizing args with
  | nil => cases h; rfl
  | cons r rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨words, hw, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [List.map_cons, flowReg_sound hrep hs hu, ih hw]

private theorem flowWideMultiply_sound {prof : Profile} {ρ : Env} {q q' : Side}
    {s t : Shared.MState 32 Lower.Reg Lower.Aux} {scratch : Option Tm}
    {signed accumulate : Bool} {lo hi : Reg4} {src : List Lower.Reg}
    {es : List (Shared.Ev 32)} (hq : Rep prof ρ q (Lower.unview s))
    (hs : ScratchHolds ρ scratch s)
    (habs : flowWideMultiply q scratch signed accumulate lo hi src = some q')
    (hrun : Shared.MOp.step Lower.sem s
      (.opaque (.wideMultiply signed accumulate) [some lo, some hi] src) = (.ok t, es)) :
    Rep prof ρ q' (Lower.unview t) ∧ t.reg none = s.reg none := by
  unfold flowWideMultiply at habs
  split at habs
  · cases habs
  rename_i hpc
  have hlo : lo ≠ Reg4.pc := fun h => hpc (.inl h)
  have hhi : hi ≠ Reg4.pc := fun h => hpc (.inr h)
  obtain ⟨args, hargs, habs⟩ := Option.bind_eq_some_iff.mp habs
  obtain ⟨p, hp, habs⟩ := Option.bind_eq_some_iff.mp habs
  cases habs
  have hout := wideMultiplyTerm_sound ρ signed accumulate hp
  rw [flowRegs_sound hq hs hargs] at hout
  simp only [Shared.MOp.step, Lower.sem, hout, Lower.splitWideWord, Shared.MState.setRegs,
    Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
  obtain ⟨rfl, _⟩ := hrun
  have hlow : (zx32T p).W ρ = ((p.W ρ).extractLsb' 0 32).zeroExtend 64 := by
    rw [zx32T_W, BitVec.truncate_eq_setWidth,
      ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have hhigh : (zx32T (nfSh .srli p 32)).W ρ = ((p.W ρ).extractLsb' 32 32).zeroExtend 64 := by
    rw [zx32T_W, nfSh_W, BitVec.truncate_eq_setWidth,
      ← BitVec.setWidth_ushiftRight_eq_extractLsb]
    rfl
  exact ⟨by simpa [Lower.unview, Shared.MState.setReg, State.setReg, hlo, hhi] using
    rep_wr32Raw (rep_wr32Raw hq lo hlow) hi hhigh, by simp [Shared.MState.setReg]⟩

private theorem halfSext64_sound (ρ : Env) (t : Tm) (top : Bool) :
    (halfSext64 t top).W ρ = signExtendHalf64 ((t.W ρ).setWidth 32) top := by
  have hbv (w : BitVec 64) :
      ((w <<< (if top then 32 else 48)).sshiftRight 48) =
        signExtendHalf64 (w.setWidth 32) top := by
    cases top
    · dsimp only [signExtendHalf64, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hlt
      by_cases hi : i < 16
      · simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
          hlt, hi, show ¬ 64 ≤ i by omega, show 48 + i < 64 by omega,
          show ¬ 48 + i < 48 by omega, show i < 32 by omega]
      · simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
          BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
          hlt, hi, show ¬ 64 ≤ i by omega, show ¬ 48 + i < 64 by omega]
    · dsimp only [signExtendHalf64, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hlt
      by_cases hi : i < 16
      · simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
          hlt, hi, show ¬ 64 ≤ i by omega, show 48 + i < 64 by omega,
          show ¬ 48 + i < 32 by omega, show 16 + i < 32 by omega,
          show 48 + i - 32 = 16 + i by omega]
      · simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
          BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
          hlt, hi, show ¬ 64 ≤ i by omega, show ¬ 48 + i < 64 by omega]
  cases top <;> simp only [halfSext64, nfSh_W, evalSh, Bool.false_eq_true, ↓reduceIte] <;>
    exact hbv (t.W ρ)

private theorem wideHalfMultiplyTerm_sound (ρ : Env) (nTop mTop : Bool)
    {args : List Tm} {p : Tm} (h : wideHalfMultiplyTerm nTop mTop args = some p) :
    Lower.wideHalfMultiplyWords nTop mTop (args.map fun u => (u.W ρ).setWidth 32) =
      Lower.splitWideWord (p.W ρ) := by
  unfold wideHalfMultiplyTerm at h
  split at h
  · cases h
    simp only [List.map_cons, List.map_nil, Lower.wideHalfMultiplyWords, mulHalfWide,
      wideAccumulate_sound, nf_W, Tm.W_rop, evalR, halfSext64_sound]
  · cases h

private theorem wideDualMultiplyTerm_sound (ρ : Env) (swap : Bool)
    {args : List Tm} {p : Tm} (h : wideDualMultiplyTerm swap args = some p) :
    Lower.wideDualMultiplyWords swap (args.map fun u => (u.W ρ).setWidth 32) =
      Lower.splitWideWord (p.W ρ) := by
  unfold wideDualMultiplyTerm at h
  split at h
  · cases h
    simp only [List.map_cons, List.map_nil, Lower.wideDualMultiplyWords, mulDualWide,
      wideAccumulate_sound, nf_W, Tm.W_rop, evalR, halfSext64_sound]
  · cases h

private theorem flowWideHalfMultiply_sound {prof : Profile} {ρ : Env} {q q' : Side}
    {s t : Shared.MState 32 Lower.Reg Lower.Aux} {scratch : Option Tm}
    {nTop mTop : Bool} {lo hi : Reg4} {src : List Lower.Reg}
    {es : List (Shared.Ev 32)} (hq : Rep prof ρ q (Lower.unview s))
    (hs : ScratchHolds ρ scratch s)
    (habs : flowWideHalfMultiply q scratch nTop mTop lo hi src = some q')
    (hrun : Shared.MOp.step Lower.sem s
      (.opaque (.wideHalfMultiply nTop mTop) [some lo, some hi] src) = (.ok t, es)) :
    Rep prof ρ q' (Lower.unview t) ∧ t.reg none = s.reg none := by
  unfold flowWideHalfMultiply at habs
  split at habs
  · cases habs
  rename_i hpc
  have hlo : lo ≠ Reg4.pc := fun h => hpc (.inl h)
  have hhi : hi ≠ Reg4.pc := fun h => hpc (.inr h)
  obtain ⟨args, hargs, habs⟩ := Option.bind_eq_some_iff.mp habs
  obtain ⟨p, hp, habs⟩ := Option.bind_eq_some_iff.mp habs
  cases habs
  have hout := wideHalfMultiplyTerm_sound ρ nTop mTop hp
  rw [flowRegs_sound hq hs hargs] at hout
  simp only [Shared.MOp.step, Lower.sem, hout, Lower.splitWideWord, Shared.MState.setRegs,
    Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
  obtain ⟨rfl, _⟩ := hrun
  have hlow : (zx32T p).W ρ = ((p.W ρ).extractLsb' 0 32).zeroExtend 64 := by
    rw [zx32T_W, BitVec.truncate_eq_setWidth,
      ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have hhigh : (zx32T (nfSh .srli p 32)).W ρ = ((p.W ρ).extractLsb' 32 32).zeroExtend 64 := by
    rw [zx32T_W, nfSh_W, BitVec.truncate_eq_setWidth,
      ← BitVec.setWidth_ushiftRight_eq_extractLsb]
    rfl
  exact ⟨by simpa [Lower.unview, Shared.MState.setReg, State.setReg, hlo, hhi] using
    rep_wr32Raw (rep_wr32Raw hq lo hlow) hi hhigh, by simp [Shared.MState.setReg]⟩

private theorem flowWideDualMultiply_sound {prof : Profile} {ρ : Env} {q q' : Side}
    {s t : Shared.MState 32 Lower.Reg Lower.Aux} {scratch : Option Tm}
    {swap : Bool} {lo hi : Reg4} {src : List Lower.Reg}
    {es : List (Shared.Ev 32)} (hq : Rep prof ρ q (Lower.unview s))
    (hs : ScratchHolds ρ scratch s)
    (habs : flowWideDualMultiply q scratch swap lo hi src = some q')
    (hrun : Shared.MOp.step Lower.sem s
      (.opaque (.wideDualMultiply swap) [some lo, some hi] src) = (.ok t, es)) :
    Rep prof ρ q' (Lower.unview t) ∧ t.reg none = s.reg none := by
  unfold flowWideDualMultiply at habs
  split at habs
  · cases habs
  rename_i hpc
  have hlo : lo ≠ Reg4.pc := fun h => hpc (.inl h)
  have hhi : hi ≠ Reg4.pc := fun h => hpc (.inr h)
  obtain ⟨args, hargs, habs⟩ := Option.bind_eq_some_iff.mp habs
  obtain ⟨p, hp, habs⟩ := Option.bind_eq_some_iff.mp habs
  cases habs
  have hout := wideDualMultiplyTerm_sound ρ swap hp
  rw [flowRegs_sound hq hs hargs] at hout
  simp only [Shared.MOp.step, Lower.sem, hout, Lower.splitWideWord, Shared.MState.setRegs,
    Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
  obtain ⟨rfl, _⟩ := hrun
  have hlow : (zx32T p).W ρ = ((p.W ρ).extractLsb' 0 32).zeroExtend 64 := by
    rw [zx32T_W, BitVec.truncate_eq_setWidth,
      ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have hhigh : (zx32T (nfSh .srli p 32)).W ρ = ((p.W ρ).extractLsb' 32 32).zeroExtend 64 := by
    rw [zx32T_W, nfSh_W, BitVec.truncate_eq_setWidth,
      ← BitVec.setWidth_ushiftRight_eq_extractLsb]
    rfl
  exact ⟨by simpa [Lower.unview, Shared.MState.setReg, State.setReg, hlo, hhi] using
    rep_wr32Raw (rep_wr32Raw hq lo hlow) hi hhigh, by simp [Shared.MState.setReg]⟩

private theorem flowStep_sound {prof : Profile} {ρ : Env}
    {ld : LdOp → Tm → Tm → Tm}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    {q q' : Side} {scratch : Option Tm} {known : List Tm} {op : Lower.Op}
    {s t : Shared.MState 32 Lower.Reg Lower.Aux} {es : List (Shared.Ev 32)}
    (hq : Rep prof ρ q (Lower.unview s)) (hs : ScratchHolds ρ scratch s)
    (hk : AlignedWords ρ known)
    (habs : flowStep ld q scratch known op = some q')
    (hrun : Shared.MOp.step Lower.sem s op = (.ok t, es)) :
    Rep prof ρ q' (Lower.unview t) ∧ t.reg none = s.reg none := by
  unfold flowStep at habs
  split at habs
  · obtain ⟨target, hw, hjump⟩ := Option.bind_eq_some_iff.mp habs
    have htarget := flowWord_sound hq hs hw
    simp only [Shared.MOp.step, Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
    obtain ⟨rfl, _⟩ := hrun
    exact ⟨flowJump_sound hq htarget hjump, rfl⟩
  · rename_i r e
    split at habs
    · cases habs
    · rename_i hpc
      obtain ⟨word, hw, heq⟩ := Option.map_eq_some_iff.mp habs
      subst q'
      have hv := flowWord_sound hq hs hw
      have hw' : (Generic.Rel.low 32 word).W ρ = (e.eval s).zeroExtend 64 := by
        change (word.W ρ).setWidth 32 = e.eval s at hv
        rw [Generic.Rel.low_sound, hv]
      simp only [Shared.MOp.step, Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
      obtain ⟨rfl, _⟩ := hrun
      refine ⟨?_, rfl⟩
      have hout := rep_wr32Raw hq r hw'
      simpa [Lower.unview, Shared.MState.setReg, State.setReg, hpc] using hout
  · rename_i d acc ea
    split at habs
    · cases habs
    · rename_i hne
      obtain ⟨word, hw, heq⟩ := Option.map_eq_some_iff.mp habs
      subst q'
      simp only [Shared.MOp.step, Lower.sem_accessOk, Bool.true_and] at hrun
      split at hrun
      · rename_i hA
        have ht := Shared.Out.ok.inj (Prod.mk.inj hrun).1
        subst t
        have hword := flowLoad_sound hld hq hs hk hw hA
        refine ⟨?_, rfl⟩
        have hout := rep_wr32Raw hq d hword
        simpa [Lower.unview, Shared.MState.setReg, State.setReg, hne] using hout
      · cases hrun
  · rename_i acc ea e
    split at habs
    · rename_i hsmall
      obtain ⟨a, ha, habs⟩ := Option.bind_eq_some_iff.mp habs
      obtain ⟨value, hvalue, heq⟩ := Option.bind_eq_some_iff.mp habs
      change some { q with mem :=
        Generic.Rel.storeTerm acc q.mem (Generic.Rel.low 32 a) (Generic.Rel.low 32 value) } =
        some q' at heq
      cases heq
      simp only [Shared.MOp.step, Lower.sem_accessOk, Lower.sem_storeAux, Bool.true_and] at hrun
      split at hrun
      · rename_i hA
        have ht := Shared.Out.ok.inj (Prod.mk.inj hrun).1
        subst t
        obtain ⟨hbytes, hspan⟩ := accessAligned_sound hq hs hk ha hsmall hA
        have haddr : (Generic.Rel.low 32 a).W ρ = (ea.eval s).zeroExtend 64 := by
          have h := flowWord_sound hq hs ha
          change (a.W ρ).setWidth 32 = ea.eval s at h
          rw [Generic.Rel.low_sound, h]
        have hval : (Generic.Rel.low 32 value).W ρ = (e.eval s).zeroExtend 64 := by
          have h := flowWord_sound hq hs hvalue
          change (value.W ρ).setWidth 32 = e.eval s at h
          rw [Generic.Rel.low_sound, h]
        refine ⟨rep_setMem hq ?_, rfl⟩
        funext x
        by_cases hx : x.toNat < 2 ^ 32
        · have hmem : ∀ y : Addr32, q.mem.M ρ (y.setWidth 64) = s.mem y := by
            intro y
            rw [Rep.memEq hq]
            exact embedMem_widen s.mem y
          have h := Generic.Rel.storeTerm_lowWidth (by decide : 32 ≤ 64) acc
            hmem haddr hval hspan (x.truncate 32)
          rw [← zeroExtend_truncate_eq hx]
          rw [embedMem_widen]
          exact h
        · rw [Generic.Rel.storeTerm_outsideWidth (by decide : 32 ≤ 64) acc haddr hspan
            (Nat.le_of_not_gt hx), Rep.memEq hq]
          simp [embedMem, hx]
      · cases hrun
    · cases habs
  · split at habs
    · cases habs
    · cases habs
    · cases habs
      simp only [Shared.MOp.step] at hrun
      split at hrun
      · cases hrun
        exact ⟨hq, rfl⟩
      · cases hrun
  · rename_i value carry
    obtain ⟨term, hterm, heq⟩ := Option.map_eq_some_iff.mp habs
    subst q'
    simp only [Shared.MOp.step, Shared.FlagExp.eval, Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
    obtain ⟨rfl, _⟩ := hrun
    exact ⟨rep_nzcFlags32 hq (flowWord_sound hq hs hterm) (flowCarry_sound hq hs carry), rfl⟩
  · rename_i x y
    obtain ⟨a, ha, habs⟩ := Option.bind_eq_some_iff.mp habs
    obtain ⟨b, hb, heq⟩ := Option.map_eq_some_iff.mp habs
    subst q'
    simp only [Shared.MOp.step, Shared.FlagExp.eval, Shared.CExp.eval, Bool.not_true,
      Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
    obtain ⟨rfl, _⟩ := hrun
    refine ⟨?_, rfl⟩
    have h := rep_addFlags32 hq (flowWord_sound hq hs ha) (flowWord_sound hq hs hb)
    simpa only [Lower.addWithCarry_flags, Lower.unview, State.setNZCV] using h
  · rename_i x y
    obtain ⟨a, ha, habs⟩ := Option.bind_eq_some_iff.mp habs
    obtain ⟨b, hb, heq⟩ := Option.map_eq_some_iff.mp habs
    subst q'
    simp only [Shared.MOp.step, Shared.FlagExp.eval, Shared.CExp.eval, Prod.mk.injEq,
      Shared.Out.ok.injEq] at hrun
    obtain ⟨rfl, _⟩ := hrun
    refine ⟨?_, rfl⟩
    have h := rep_subFlags32 hq (flowWord_sound hq hs ha) (flowWord_sound hq hs hb)
    simpa only [Shared.VExp.eval, BitVec.not_not, Lower.addWithCarry_flags, Lower.unview,
      State.setNZCV] using h
  · exact flowWideMultiply_sound hq hs habs hrun
  · exact flowWideHalfMultiply_sound hq hs habs hrun
  · exact flowWideDualMultiply_sound hq hs habs hrun
  · simp only [Option.some.injEq] at habs
    subst q'
    simp only [Shared.MOp.step, Lower.sem, Shared.MState.setRegs,
      Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
    obtain ⟨rfl, _⟩ := hrun
    exact ⟨hq, rfl⟩
  · rename_i it
    simp only [Option.some.injEq] at habs
    subst q'
    simp only [Shared.MOp.step, Lower.sem, Shared.MState.setRegs,
      Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
    obtain ⟨rfl, _⟩ := hrun
    exact ⟨rep_writeIT hq it, rfl⟩
  · simp only [Option.some.injEq] at habs
    subst q'
    simp only [Shared.MOp.step, Lower.sem, Shared.MState.setRegs,
      Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
    obtain ⟨rfl, _⟩ := hrun
    have hit := Rep.itEq hq
    change s.aux.1 = itOf q at hit
    refine ⟨?_, rfl⟩
    let it := if ((itOf q).toNat &&& 0xF) != 0 then State.itAdvance (itOf q) else itOf q
    change Rep prof ρ (setIT q it)
      { Lower.unview s with itState := if (s.aux.1.toNat &&& 0xF) != 0
        then State.itAdvance s.aux.1 else s.aux.1 }
    rw [hit]
    cases hp : q.pc with
    | none =>
      have hpc : s.pc.zeroExtend 64 = retPc32 (ρ.w 14) := by
        simpa [hp, mach, Lower.unview] using hq.1
      have h := rep_ret_setIT hq (p' := s.pc) (it' := it) hpc
      have hqEq : { q with pc := none } = q := by cases q; simp_all
      simpa only [hqEq, it, Lower.unview] using h
    | some p =>
      have hpc : s.pc.zeroExtend 64 = p := by
        simpa [hp, mach, Lower.unview] using hq.1
      have h := rep_setPc_setIT hq (p' := s.pc) (it' := it)
      have hqEq : { q with pc := some (s.pc.zeroExtend 64) } = q := by
        rw [hpc]
        cases q
        simp_all
      simpa only [hqEq, it, Lower.unview] using h
  · cases habs

private theorem recordAlignment_sound {prof : Profile} {ρ : Env} {q : FlowState}
    {s t : Shared.MState 32 Lower.Reg Lower.Aux} {es : List (Shared.Ev 32)}
    (hq : FlowHolds prof ρ q s) {op : Lower.Op} {u : Tm}
    (ha : recordAlignment q op = some u) (hrun : Shared.MOp.step Lower.sem s op = (.ok t, es)) :
    ((u.W ρ).setWidth 32).toNat % 4 = 0 := by
  have access {ea : Shared.VExp 32 Lower.Reg} (h : flowWord q.side q.scratch ea = some u)
      (halign : aligned32 (ea.eval s) 4) : ((u.W ρ).setWidth 32).toNat % 4 = 0 := by
    have hword := flowWord_sound hq.1 hq.2.1 h
    change (u.W ρ).setWidth 32 = ea.eval s at hword
    rw [hword]
    exact halign
  unfold recordAlignment at ha
  split at ha
  · rename_i c
    have hc : c.eval s = true := by
      simp only [Shared.MOp.step] at hrun
      split at hrun
      · assumption
      · cases hrun
    exact guardAlignment_sound hq.1 hq.2.1 ha hc
  · split at ha
    · rename_i halign
      simp only [Shared.MOp.step, Lower.sem_accessOk, Bool.true_and, halign] at hrun
      split at hrun
      · rename_i hok
        exact access ha (of_decide_eq_true hok)
      · cases hrun
    · cases ha
  · split at ha
    · rename_i halign
      simp only [Shared.MOp.step, Lower.sem_accessOk, Bool.true_and, halign] at hrun
      split at hrun
      · rename_i hok
        exact access ha (of_decide_eq_true hok)
      · cases hrun
    · cases ha
  · cases ha

private theorem symbolicFlow_sound (prof : Profile) (ρ : Env)
    (ld : LdOp → Tm → Tm → Tm)
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ) :
    Generic.Rel.Symbolic.Sound (symbolicFlow ld) Lower.sem (fun t => t.B ρ)
      (FlowHolds prof ρ) where
  cond := by
    intro q c v s hq hc
    obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.mp hc
    subst v
    have hcond := Generic.Rel.condition_sound (by decide : 32 ≤ 64)
      (flowReg_sound hq.1 hq.2.1) (flowPc_sound hq.1) (flowFlag_sound hq.1) hu
    cases u <;> exact hcond
  step := by
    intro q q' op s t es hq habs hrun
    change scratchStep ld q op = some q' at habs
    unfold scratchStep at habs
    split at habs
    · obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.mp habs
      cases h
      simp only [Shared.MOp.step, Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
      obtain ⟨rfl, _⟩ := hrun
      refine ⟨hq.1, ?_, hq.2.2⟩
      intro v hv
      cases hv
      exact flowWord_sound hq.1 hq.2.1 hu
    · rename_i acc ea
      obtain ⟨u, hu, heq⟩ := Option.map_eq_some_iff.mp habs
      cases heq
      have hstep := hrun
      simp only [Shared.MOp.step, Lower.sem_accessOk, Bool.true_and] at hrun
      split at hrun
      · rename_i hA
        have ht := Shared.Out.ok.inj (Prod.mk.inj hrun).1
        subst t
        refine ⟨hq.1, ?_, ?_⟩
        · intro v hv
          cases hv
          have hw := flowLoad_sound hld hq.1 hq.2.1 hq.2.2 hu hA
          simpa [Shared.MState.setReg] using congrArg (fun w : Word => w.setWidth 32) hw
        · intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · have ha : recordAlignment q (.load none acc ea) = some u := by
              cases ha : recordAlignment q (.load none acc ea) with
              | none => simp [ha] at hu
              | some word => simpa [ha, eq_comm] using hu
            exact recordAlignment_sound hq ha hstep
          · exact hq.2.2 u hu
      · cases hrun
    · cases habs
      simp only [Shared.MOp.step, Lower.sem, Shared.MState.setRegs,
        Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
      obtain ⟨rfl, _⟩ := hrun
      refine ⟨hq.1, ?_, hq.2.2⟩
      intro u hu
      cases hu
      have hit := Rep.itEq hq.1
      change s.aux.1 = itOf q.side at hit
      rw [hit]
      split <;> rfl
    · rename_i branch
      obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.mp habs
      cases h
      simp only [Shared.MOp.step, Lower.sem, Shared.MState.setRegs,
        Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
      obtain ⟨rfl, _⟩ := hrun
      refine ⟨hq.1, ?_, hq.2.2⟩
      intro v hv
      cases hv
      have hit := Rep.itEq hq.1
      change s.aux.1 = itOf q.side at hit
      dsimp only [flowITDecision] at hu
      split at hu
      · rename_i hzero
        cases hu
        simp [hit, hzero, Shared.MState.setReg]
      · rename_i hzero
        split at hu
        · rename_i hbranch
          cases hu
          simp [hit, hzero, hbranch, Shared.MState.setReg]
        · rename_i hbranch
          obtain ⟨term, hterm, heq⟩ := Option.map_eq_some_iff.mp hu
          subst u
          have hc := condT_B hq.1 hterm
          change term.B ρ = condHolds _ s.flags.n s.flags.z s.flags.c s.flags.v at hc
          have hbr : (branch && (itOf q.side).toNat &&& 15 != 8) = false :=
            Bool.eq_false_iff.2 hbranch
          simp only [Tm.W_b2w, nfNot_B, hc, hit, hzero, hbr, Bool.false_eq_true, ↓reduceIte]
          split <;> rename_i h <;> simp [h, bool64, Shared.MState.setReg]
    · obtain ⟨u, hu, h⟩ := Option.map_eq_some_iff.mp habs
      cases h
      simp only [Shared.MOp.step, Lower.sem, Shared.MState.setRegs,
        Prod.mk.injEq, Shared.Out.ok.injEq] at hrun
      obtain ⟨rfl, _⟩ := hrun
      refine ⟨hq.1, ?_, hq.2.2⟩
      intro v hv
      cases hv
      have hc := condT_B hq.1 hu
      change u.B ρ = condHolds _ s.flags.n s.flags.z s.flags.c s.flags.v at hc
      simp only [Tm.W_b2w, hc]
      split <;> rename_i h <;> simp [h, bool64, Shared.MState.setReg]
    · obtain ⟨side, hside, h⟩ := Option.map_eq_some_iff.mp habs
      cases h
      obtain ⟨hrep, hs⟩ := flowStep_sound hld hq.1 hq.2.1 hq.2.2 hside hrun
      refine ⟨hrep, ?_, ?_⟩
      · intro u hu
        rw [hs]
        exact hq.2.1 hu
      · intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · have ha : recordAlignment q op = some u := by
            cases ha : recordAlignment q op with
            | none => simp [ha] at hu
            | some word => simpa [ha, eq_comm] using hu
          exact recordAlignment_sound hq ha hrun
        · exact hq.2.2 u hu

private theorem nopViaLowering_sound {prof : Profile} {ρ : Env} {σ : Side} {s t : State}
    {width : Nat} (hrep : Rep prof ρ σ s) (hex : exec prof (.nop width) s = some t) :
    Cov prof ρ t (nopViaLowering prof width σ) := by
  have hr : Rep prof ρ σ (Lower.unview (Lower.view s)) := by
    rw [Lower.unview_view]
    exact hrep
  have h := Generic.Rel.sym_sound (Lower.isa prof) (symbolicFlow Tm.ld)
    (symbolicFlow_sound prof ρ Tm.ld (fun _ _ _ => rfl)) 2
    (s := s) (t := t) (i := .nop width) (q := { side := σ }) ⟨hr, (fun h => by cases h), by simp [AlignedWords]⟩ hex
  refine Generic.Rel.Result.covers_finish (mach prof) (finish := fun q => some q.side) ?_ h
  intro q side hq hf
  cases hf
  have hp := hq.1
  change Rep prof ρ q.side (Lower.unview (Lower.view t)) at hp
  simpa only [Lower.unview_view] using hp

private theorem takenViaLowering_sound {prof : Profile} {ρ : Env} {σ : Side} {s t : State}
    {i : Instr} {ld : LdOp → Tm → Tm → Tm}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    (hrep : Rep prof ρ σ s) (hout : s.inITBlock = false)
    (hex : exec prof i s = some t) (allowBranch : Bool) (fuel : Nat) :
    Cov prof ρ t (takenViaLowering prof ld i allowBranch fuel σ) := by
  unfold takenViaLowering
  split
  · exact True.intro
  · rename_i lowered hl
    split
    · rename_i body hbody
      have hr := (Lower.isa prof).exec_view (s := s) (s' := t) hl hex
      change (Shared.MOp.run Lower.sem lowered (Lower.view s)).1.toOption =
        some (Lower.view t) at hr
      rw [Lower.takenBody_run hbody (by simp [hout]) (by simp [hout])] at hr
      cases hrun : Shared.MOp.run Lower.sem body (Lower.view s) with
      | mk out events =>
        cases out with
        | fault => simp [hrun, Shared.seqR, Shared.Out.toOption] at hr
        | trap => simp [hrun, Shared.seqR, Shared.Out.toOption] at hr
        | ok m =>
          have hView : m.setReg none 0 = Lower.view t := by
            simpa only [hrun, Shared.seqR, Shared.Out.toOption, Option.some.injEq] using hr
          have hunview : Lower.unview m = t := by
            rw [← Lower.unview_view t, ← hView]
            rfl
          have hrep' : Rep prof ρ σ (Lower.unview (Lower.view s)) := by
            simpa only [Lower.unview_view] using hrep
          have h := Generic.Rel.Symbolic.run_sound (symbolicFlow_sound prof ρ ld hld) fuel true (q := { side := σ }) ⟨hrep', (fun h => by cases h), by simp [AlignedWords]⟩ hrun
          refine Generic.Rel.Result.covers_finish (mach prof) (finish := fun q => some q.side) ?_ h
          intro q side hq hf
          cases hf
          simpa only [hunview] using hq.1
    · exact True.intro

private theorem finishFlow_sound {prof : Profile} {ρ : Env} {q : FlowState}
    {side : Side} {t : State} (hq : FlowHolds prof ρ q (Lower.view t))
    (hf : finishFlow q = some side) : Rep prof ρ side t := by
  cases hf
  have hp := hq.1
  change Rep prof ρ q.side (Lower.unview (Lower.view t)) at hp
  rw [Lower.unview_view] at hp
  have eq : { t with itState := itOf q.side } = t := by rw [← Rep.itEq hp]
  simpa only [eq] using rep_writeIT hp (itOf q.side)

private theorem fullViaLowering_sound {prof : Profile} {ρ : Env}
    {σ : Side} {s t : State} {i : Instr} {ld : LdOp → Tm → Tm → Tm}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    (hrep : Rep prof ρ σ s) (hex : exec prof i s = some t) :
    Cov prof ρ t (fullViaLowering prof ld i σ) := by
  have hr : FlowHolds prof ρ { side := σ } ((Lower.isa prof).view s) := by
    refine ⟨?_, (fun h => by cases h), by simp [AlignedWords]⟩
    change Rep prof ρ σ (Lower.unview (Lower.view s))
    simpa only [Lower.unview_view] using hrep
  have h := Generic.Rel.sym_sound (Lower.isa prof) (symbolicFlow ld)
    (symbolicFlow_sound prof ρ ld hld) 64 (s := s) (t := t) (i := i) hr hex
  exact Generic.Rel.Result.covers_finish (mach prof) finishFlow_sound h

private theorem joinFlow_sound {prof : Profile} {ρ : Env}
    {test : Tm} {yes no merged : FlowState} {s : Shared.MState 32 Lower.Reg Lower.Aux}
    (hm : joinFlow test yes no = some merged)
    (hs : if test.B ρ then FlowHolds prof ρ yes s else FlowHolds prof ρ no s) :
    FlowHolds prof ρ merged s := by
  unfold joinFlow at hm
  split at hm
  · rename_i heq
    cases hm
    let chosen := if test.B ρ then yes.side else no.side
    have hr : Rep prof ρ chosen (Lower.unview s) := by
      cases ht : test.B ρ <;> simp [chosen, ht] at hs ⊢ <;> exact hs.1
    have hpc : chosen.pc = yes.side.pc := by
      cases ht : test.B ρ <;> simp [chosen, ht, heq.1]
    have hmem : chosen.mem = yes.side.mem := by
      cases ht : test.B ρ <;> simp [chosen, ht, heq.2.1]
    have hit : itOf chosen = itOf yes.side := by
      cases ht : test.B ρ <;> simp [chosen, ht, heq.2.2]
    have hterm (r : Nat) : (nfIte test (yes.side.regs r) (no.side.regs r)).eval ρ =
        (chosen.regs r).eval ρ := by
      rw [NoCompiler.Rel.nfIte_eval]
      cases ht : test.B ρ <;> simp [chosen, ht, Tm.eval]
    refine ⟨⟨?_, hr.2.1, ?_, ?_, ?_, ?_⟩, (fun h => by cases h), by simp [AlignedWords]⟩
    · simpa [setIT, Gen.set, hpc] using hr.1
    · intro r hlt
      have hne : r ≠ slotIT := by unfold slotIT; omega
      have hw : (nfIte test (yes.side.regs r) (no.side.regs r)).W ρ = (chosen.regs r).W ρ :=
        congrArg NoCompiler.Rel.V.W (hterm r)
      simpa [Gen.get, setIT, Gen.set, hne, hlt, hw] using hr.2.2.1 r hlt
    · intro k hlt hb
      have hne : 32 + k ≠ slotIT := by change k < 7 at hlt; unfold slotIT; omega
      simp [Gen.get, setIT, Gen.set, hne] at hb ⊢
      split at hb
      · rename_i hflags
        have hknown : (chosen.regs (32 + k)).isB = true := by
          rcases hflags with hbad | ⟨hyes, hno⟩
          · omega
          · cases ht : test.B ρ <;> simp [chosen, ht, hyes, hno]
        have hval := congrArg NoCompiler.Rel.V.B (hterm (32 + k))
        rw [if_pos hflags]
        exact hval.trans (hr.2.2.2.1 k hlt hknown)
      · cases hb
    · simpa [setIT, Gen.set, hmem] using hr.2.2.2.2.1
    · change (Lower.unview s).itState.zeroExtend 64 = (itOf yes.side).zeroExtend 64
      rw [Rep.itEq hr, hit]
  · cases hm

private theorem nestedViaLowering_sound {prof : Profile} {ρ : Env}
    {ld : LdOp → Tm → Tm → Tm}
    (hld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ)
    {σ : Side} {s t : State} {i : Instr} (hrep : Rep prof ρ σ s)
    (hex : exec prof i s = some t) : Cov prof ρ t (nestedViaLowering prof ld i σ) := by
  have hr : FlowHolds prof ρ { side := σ } (Lower.view s) :=
    ⟨by simpa only [Lower.unview_view] using hrep, (fun h => by cases h), by simp [AlignedWords]⟩
  have h := Generic.Rel.symWithin_sound (Lower.isa prof) (symbolicFlow ld)
    (symbolicFlow_sound prof ρ ld hld) joinFlow_sound 64 (nestedBudget i) (s := s) (t := t) (i := i) hr hex
  exact Generic.Rel.Result.covers_finish (mach prof) finishFlow_sound h

private theorem onStuck_sound {prof : Profile} {ρ : Env} {t : State}
    {result : Res} {fallback : Unit → Res} (hresult : Cov prof ρ t result)
    (hfallback : Cov prof ρ t (fallback ())) : Cov prof ρ t (onStuck result fallback) := by
  cases result <;> assumption

/-! ## `Rel.Gen.Sym` instance -/

theorem sym_sound (prof : Profile) : Rel.Gen.Sym (mach prof) (isa prof) where
  ra_lt := by dsimp [isa]; decide
  sp_lt := by dsimp [isa]; decide
  inDom_iff := fun _ _ => decide_eq_true_iff
  cutOk_sound := by
    intro ρ σL σR uL uR hcut hL hR
    simp only [isa, cutOk, Bool.and_eq_true, beq_iff_eq] at hcut
    exact ⟨(Rep.itEq hL).trans hcut.1, (Rep.itEq hR).trans hcut.2⟩
  sound := by
    intro c ld ρ σ (s : State) (s' : State) p hld hrep hp _ _ hstep
    cases hstep
    rename_i i _ hinstr _ hex
    have hpc32 : s.pc = p.truncate 32 := Rep.pc32 hrep hp
    have hit : s.itState = itOf σ := Rep.itEq hrep
    dsimp only [isa, sym]
    rw [← hpc32, hinstr, hpc32]
    dsimp only
    by_cases hfeat : prof.allowsFeature i.feature = true
    · simp only [hfeat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hilleg_eq : itIllegalT i (itOf σ) = itIllegal i s := by
        rw [← hit, itIllegal_eq]
      rw [hilleg_eq]
      by_cases hilleg : itIllegal i s = true
      · unfold exec at hex
        simp [hfeat, hilleg] at hex
      · have hillegF : itIllegal i s = false := Bool.eq_false_iff.2 hilleg
        simp only [hillegF, Bool.false_eq_true, ↓reduceIte]
        rw [← hit]
        by_cases hin : ((s.itState.toNat &&& 0xF) != 0) = true
        · simp only [hin, ↓reduceIte]
          split
          · exact nestedViaLowering_sound hld hrep hex
          · split
            · exact fullViaLowering_sound hld hrep hex
            · have legacy : Cov prof ρ s'
                  (itLegacy ld p ((p.truncate 32 + BitVec.ofNat 32 i.width).zeroExtend 64)
                    s.itState (State.itAdvance s.itState) i σ) := by
                unfold itLegacy
                dsimp only
                cases hc : condT σ (BitVec.ofNat 4 (s.itState.toNat >>> 4)) with
                | none => exact trivial
                | some cnd =>
                  simp only
                  have hcur : s.currentCond = BitVec.ofNat 4 (s.itState.toNat >>> 4) := by
                    unfold State.currentCond State.inITBlock; simp [hin]
                  have hcB : cnd.B ρ = condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV := by
                    rw [hcur]; exact condT_B hrep hc
                  cases hres : stepExec ld p true ((p.truncate 32 + BitVec.ofNat 32 i.width).zeroExtend 64)
                      (State.itAdvance s.itState) i σ with
                  | next σT =>
                    simp only [Rel.Gen.Covers]
                    by_cases hcond : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = true
                    · left
                      refine ⟨by rw [hcB, hcond], ?_⟩
                      have hcov := stepExec_sound hld hrep hp hfeat hillegF (Or.inr hcond) hex
                      simp only [hin, ↓reduceIte, hres, Cov, Rel.Gen.Covers] at hcov
                      exact hcov
                    · right
                      have hcondF : condHolds s.currentCond s.flagN s.flagZ s.flagC s.flagV = false :=
                        Bool.eq_false_iff.2 hcond
                      refine ⟨by rw [hcB, hcondF], ?_⟩
                      unfold exec at hex
                      have hinIT : s.inITBlock = true := hin
                      simp only [hfeat, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                        hillegF, hinIT, hcondF, Bool.and_true, Option.some.injEq] at hex
                      subst hex
                      rw [← hpc32]
                      have hfin := rep_finish hrep (p' := s.pc + BitVec.ofNat 32 i.width) rfl rfl
                      simpa [hin] using hfin
                  | _ => exact trivial
              split
              · exact onStuck_sound (fullViaLowering_sound hld hrep hex) legacy
              · exact legacy
        · have hinF : ((s.itState.toNat &&& 0xF) != 0) = false := Bool.eq_false_iff.2 hin
          simp only [hinF, Bool.false_eq_true, ↓reduceIte]
          unfold outsideSym
          split
          · exact nopViaLowering_sound hrep hex
          · split
            · have hcov := stepExec_sound hld hrep hp hfeat hillegF (Or.inl hinF) hex
              simpa [hinF, Cov] using hcov
            · exact takenViaLowering_sound hld hrep hinF hex true 3
          · split
            · exact trivial
            · exact fullViaLowering_sound hld hrep hex
          · split
            · exact trivial
            · exact fullViaLowering_sound hld hrep hex
          · split
            · exact takenViaLowering_sound hld hrep hinF hex true 3
            · have hcov := stepExec_sound hld hrep hp hfeat hillegF (Or.inl hinF) hex
              simpa only [hinF, Bool.false_eq_true, ↓reduceIte, Cov, stepExec] using hcov
          · split
            · have hcov := stepExec_sound hld hrep hp hfeat hillegF (Or.inl hinF) hex
              simpa [hinF, Cov] using hcov
            · exact takenViaLowering_sound hld hrep hinF hex false 4
          · split
            · have hcov := stepExec_sound hld hrep hp hfeat hillegF (Or.inl hinF) hex
              simpa [hinF, Cov] using hcov
            · exact fullViaLowering_sound hld hrep hex
          · dsimp only
            split
            · have hcov := stepExec_sound hld hrep hp hfeat hillegF (Or.inl hinF) hex
              simpa [hinF, Cov] using hcov
            · exact takenViaLowering_sound hld hrep hinF hex false 3
          · have hlegacy := stepExec_sound hld hrep hp hfeat hillegF (Or.inl hinF) hex
            simp only [hinF, ↓reduceIte] at hlegacy
            split
            · split
              · exact takenViaLowering_sound hld hrep hinF hex false 4
              · exact onStuck_sound (fullViaLowering_sound hld hrep hex) hlegacy
            · exact hlegacy
          · have hlegacy := stepExec_sound hld hrep hp hfeat hillegF (Or.inl hinF) hex
            simp only [hinF, ↓reduceIte] at hlegacy
            split
            · split
              · exact takenViaLowering_sound hld hrep hinF hex false 5
              · exact onStuck_sound (fullViaLowering_sound hld hrep hex) hlegacy
            · exact hlegacy
          all_goals try exact fullViaLowering_sound hld hrep hex
          all_goals try exact nestedViaLowering_sound hld hrep hex
          · split
            · exact takenViaLowering_sound hld hrep hinF hex false 8
            · split
              · exact fullViaLowering_sound hld hrep hex
              · split
                · have hcov := stepExec_sound hld hrep hp hfeat hillegF (Or.inl hinF) hex
                  simp only [hinF, ↓reduceIte] at hcov
                  exact onStuck_sound (fullViaLowering_sound hld hrep hex) hcov
                · have hcov := stepExec_sound hld hrep hp hfeat hillegF (Or.inl hinF) hex
                  simpa [hinF, Cov] using hcov
    · unfold exec at hex
      simp [hfeat] at hex

end NoCompiler.Armv7em.Rel
