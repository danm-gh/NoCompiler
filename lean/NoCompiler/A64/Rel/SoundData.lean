import NoCompiler.A64.Rel.SoundOps

/-!
Data-processing instructions: the symbolic step's result against upstream's evaluator.
Each class is one lemma: the state after the instruction is represented by the symbolic state
(the register written, the flags, the pc advanced).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-! ## Add and subtract -/

/-- What upstream's add/subtract does with its operands `x`, `y`. -/
def asState (w : Width) (op : AddSubOp) (rd : Arm64.Reg) (x y : Word) (s : Arm64.State) : Arm64.State :=
  let r := evalAddSub w op x y none
  (match r.2 with
   | some ps => (s.writeReg w rd r.1).setPState ps
   | none => s.writeReg w rd r.1).advancePC

theorem exec_addSubImm (w : Width) (op : AddSubOp) (rd rn : Arm64.Reg) (imm : BitVec 12)
    (sh : Bool) (s : Arm64.State) :
    exec (.addSubImm w op rd rn imm sh) s =
      asState w op rd (s.readReg w rn) (if sh then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64) s := by
  simp only [A64.exec, execInstWithSvc, execAddSubImm, asState]; rfl

theorem exec_addSubShift (w : Width) (op : AddSubOp) (rd rn rm : Arm64.Reg) (st : ShiftType)
    (amt : Nat) (s : Arm64.State) :
    exec (.addSubShift w op rd rn rm st amt) s =
      asState w op rd (s.readReg w rn) (shiftVal w (s.readReg w rm) st amt) s := by
  simp only [A64.exec, execInstWithSvc, execAddSubShift, asState]; rfl

theorem exec_addSubExt (w : Width) (op : AddSubOp) (rd rn rm : Arm64.Reg) (ext : ExtendType)
    (amt : Nat) (s : Arm64.State) :
    exec (.addSubExt w op rd rn rm ext amt) s =
      asState w op rd (s.readReg w rn) (extendVal w (s.readReg64 rm) ext amt) s := by
  simp only [A64.exec, execInstWithSvc, execAddSubExt, asState]; rfl

theorem evalAddSub_fst (ρ : Env) (w : Width) (op : AddSubOp) {a b : Tm} {x y : Word}
    (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    WEq w ((addSubT op a b).W ρ) (evalAddSub w op x y none).1 := by
  have hadd : (addSubT .ADD a b).W ρ = a.W ρ + b.W ρ := by simp [addSubT, nf_W, evalR]
  have hsub : (addSubT .SUB a b).W ρ = a.W ρ - b.W ρ := by simp [addSubT, nf_W, evalR]
  have e : (addSubT op a b).W ρ =
      (match op with | .ADD | .ADDS => a.W ρ + b.W ρ | .SUB | .SUBS => a.W ρ - b.W ρ) := by
    cases op
    · exact hadd
    · exact hadd
    · exact hsub
    · exact hsub
  rw [e]
  cases w
  · simp only [WEq] at ha hb ⊢
    cases op <;>
      simp only [evalAddSub, awc32_add, awc32_sub, BitVec.truncate_eq_setWidth, setWidth32_zext,
        setWidth32_add, setWidth32_sub, ha, hb, Bool.false_eq_true, ite_false, ite_true]
  · simp only [WEq] at ha hb ⊢
    subst ha hb
    cases op <;> simp only [evalAddSub, awc64_add, awc64_sub, Bool.false_eq_true, ite_false, ite_true]

theorem rep_asState {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {p : Word}
    (hp : s.pc = p) (w : Width) (op : AddSubOp) (rd : Arm64.Reg) {a b : Tm} {x y : Word}
    (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    Rep ρ { addSubRes σ w op rd a b with pc := some (p + 4) } (asState w op rd x y s) := by
  have h1 := rep_wrW h w rd (evalAddSub_fst ρ w op ha hb)
  have hp1 : (s.writeReg w rd (evalAddSub w op x y none).1).pc = p := by
    rw [← hp]; cases rd <;> rfl
  unfold asState addSubRes
  cases op
  · have e : (evalAddSub w .ADD x y none).2 = none := by cases w <;> rfl
    simp only [e]
    exact rep_advance h1 hp1
  · obtain ⟨ps, hps, hr⟩ := rep_addFlags h1 w ha hb
    simp only [hps]
    exact rep_advance hr hp1
  · have e : (evalAddSub w .SUB x y none).2 = none := by cases w <;> rfl
    simp only [e]
    exact rep_advance h1 hp1
  · obtain ⟨ps, hps, hr⟩ := rep_subFlags h1 w ha hb
    simp only [hps]
    exact rep_advance hr hp1

/-! ## Logical operations -/

def lgState (w : Width) (op : LogicalOp) (rd : Arm64.Reg) (x y : Word) (s : Arm64.State) : Arm64.State :=
  let r := evalLogical w op x y s.pstate
  (match r.2 with
   | some ps => (s.writeReg w rd r.1).setPState ps
   | none => s.writeReg w rd r.1).advancePC

theorem exec_logicalImm (w : Width) (op : LogicalOp) (rd rn : Arm64.Reg) (mask : Word)
    (s : Arm64.State) :
    exec (.logicalImm w op rd rn mask) s = lgState w op rd (s.readReg w rn) mask s := by
  simp only [A64.exec, execInstWithSvc, execLogicalImm, lgState]; rfl

theorem exec_logicalShift (w : Width) (op : LogicalOp) (rd rn rm : Arm64.Reg) (st : ShiftType)
    (amt : Nat) (s : Arm64.State) :
    exec (.logicalShift w op rd rn rm st amt) s =
      lgState w op rd (s.readReg w rn) (shiftVal w (s.readReg w rm) st amt) s := by
  simp only [A64.exec, execInstWithSvc, execLogicalShift, lgState]; rfl

/-- The 64-bit result of a logical operation, before its width. -/
def lraw (op : LogicalOp) (x y : Word) : Word :=
  match op with
  | .AND | .ANDS => x &&& y
  | .BIC | .BICS => x &&& ~~~y
  | .ORR => x ||| y
  | .ORN => x ||| ~~~y
  | .EOR => x ^^^ y
  | .EON => x ^^^ ~~~y

theorem evalLogical_fst (w : Width) (op : LogicalOp) (x y : Word) (ps : PState) :
    (evalLogical w op x y ps).1 =
      match w with | .W32 => ((lraw op x y).truncate 32).zeroExtend 64 | .W64 => lraw op x y := by
  cases w <;> cases op <;> rfl

/-- The flags of `ands`/`bics` on the result `raw`. -/
def lflags (w : Width) (raw : Word) : PState :=
  match w with
  | .W32 => { n := (raw.truncate 32).msb, z := raw.truncate 32 == 0#32, c := false, v := false }
  | .W64 => { n := raw.msb, z := raw == 0#64, c := false, v := false }

theorem evalLogical_snd (w : Width) (op : LogicalOp) (x y : Word) (ps : PState) :
    (evalLogical w op x y ps).2 =
      match op with
      | .ANDS | .BICS => some (lflags w (lraw op x y))
      | _ => none := by
  cases w <;> cases op <;> rfl

theorem xor_m1 (b : Word) : b ^^^ (-1) = ~~~b := by
  rw [minus_one, BitVec.xor_allOnes]

theorem logicT_weq (ρ : Env) (w : Width) (op : LogicalOp) {a b : Tm} {x y : Word}
    (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    WEq w ((logicT op a b).W ρ) (lraw op x y) := by
  cases op <;> simp only [logicT, lraw, nf_W, Tm.W_rop, evalR, Tm.W_lit, xor_m1]
  · exact weq_and ha hb
  · exact weq_and ha (weq_not hb)
  · exact weq_or ha hb
  · exact weq_or ha (weq_not hb)
  · exact weq_xor ha hb
  · exact weq_xor ha (weq_not hb)
  · exact weq_and ha hb
  · exact weq_and ha (weq_not hb)

theorem msb_setWidth32 (x : Word) : (x.setWidth 32).msb = ((x.setWidth 32).signExtend 64).msb := by
  rw [BitVec.msb_signExtend]; simp

theorem rep_logicFlags {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width)
    {r : Tm} {raw : Word} (hr : WEq w (r.W ρ) raw) :
    Rep ρ (logicFlags σ w r) (s.setPState (lflags w raw)) := by
  cases w
  · simp only [WEq] at hr
    have hs : (sx32T r).W ρ = (raw.setWidth 32).signExtend 64 := by rw [sx32T_W, hr]
    have hz : (zx32T r).W ρ = (raw.setWidth 32).setWidth 64 := by rw [zx32T_W, hr]
    simp only [logicFlags]
    apply rep_setFl h <;> intro _ <;>
      simp only [B_nfBr, B_nfNot, B_andB, evalBr, Tm.W_lit, hs, hz, slt_zero32, Tm.B_blit,
        lflags, BitVec.truncate_eq_setWidth]
    · rw [show (0 : Word) = (0#32).setWidth 64 from rfl, zext32_beq]
    · simp
    · simp
    · rw [show (0 : Word) = (0#32).setWidth 64 from rfl, zext32_beq]
      cases (raw.setWidth 32).msb <;> simp
  · simp only [WEq] at hr
    subst hr
    simp only [logicFlags]
    apply rep_setFl h <;> intro _ <;>
      simp only [B_nfBr, B_nfNot, B_andB, evalBr, Tm.W_lit, slt_zero, Tm.B_blit, lflags]
    · rfl
    · simp
    · simp
    · cases (r.W ρ).msb <;> simp

theorem rep_lgState {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {p : Word}
    (hp : s.pc = p) (w : Width) (op : LogicalOp) (rd : Arm64.Reg) {a b : Tm} {x y : Word}
    (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    Rep ρ { logicRes σ w op rd a b with pc := some (p + 4) } (lgState w op rd x y s) := by
  have hl := logicT_weq ρ w op ha hb
  have hv : WEq w ((logicT op a b).W ρ) (evalLogical w op x y s.pstate).1 := by
    rw [evalLogical_fst]
    cases w
    · exact weq_trans hl weq_zext
    · exact hl
  have h1 := rep_wrW h w rd hv
  have hp1 : (s.writeReg w rd (evalLogical w op x y s.pstate).1).pc = p := by
    rw [← hp]; cases rd <;> rfl
  unfold lgState logicRes
  simp only [evalLogical_snd]
  cases op <;> simp only
  all_goals first
    | exact rep_advance h1 hp1
    | exact rep_advance (rep_logicFlags h1 w hl) hp1

/-! ## Conditions on the flags -/

theorem flagT_sound {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {j : Nat} (hj : j < 7)
    {t : Tm} (ht : flagT σ (32 + j) = some t) : t.B ρ = flagOf s.pstate j := by
  unfold flagT at ht
  simp only at ht
  split at ht
  · cases ht
    exact h.2.2.2.1 j hj (by assumption)
  · cases ht

theorem condT_sound {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {cond : CondCode}
    {c : Tm} (hc : condT σ cond = some c) : c.B ρ = ConditionHolds cond s.pstate := by
  have f := fun j (hj : j < 7) {t : Tm} (ht : flagT σ (32 + j) = some t) => flagT_sound h hj ht
  cases cond <;> simp only [condT, Option.map_eq_some_iff] at hc
  all_goals first
    | (obtain ⟨t, ht, rfl⟩ := hc
       simp only [B_nfNot, ConditionHolds]
       first
       | rw [f 1 (by decide) ht]; rfl
       | rw [f 2 (by decide) ht]; rfl
       | rw [f 0 (by decide) ht]; rfl
       | rw [f 3 (by decide) ht]; rfl
       | rw [f 5 (by decide) ht]; rfl
       | (rw [f 4 (by decide) ht]; simp only [flagOf]; cases s.pstate.n <;> cases s.pstate.v <;> rfl)
       | rw [f 6 (by decide) ht]; rfl)
    | (cases hc; rfl)
    | (simp only [ConditionHolds]
       first
       | rw [f 1 (by decide) hc]; rfl
       | rw [f 2 (by decide) hc]; rfl
       | rw [f 0 (by decide) hc]; rfl
       | rw [f 3 (by decide) hc]; rfl
       | rw [f 5 (by decide) hc]; rfl
       | rw [f 4 (by decide) hc]; rfl
       | rw [f 6 (by decide) hc]; rfl)

/-! ## One register written -/

theorem rep_wr1 {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {p : Word}
    (hp : s.pc = p) (w : Width) (rd : Arm64.Reg) {t : Tm} {v : Word} (hv : WEq w (t.W ρ) v) :
    Rep ρ { wrW σ w rd t with pc := some (p + 4) } (s.writeReg w rd v).advancePC := by
  have hp1 : (s.writeReg w rd v).pc = p := by rw [← hp]; cases rd <;> rfl
  exact rep_advance (rep_wrW h w rd hv) hp1

theorem exec_moveWide (w : Width) (op : MoveWideOp) (rd : Arm64.Reg) (imm : BitVec 16) (hw : Nat)
    (s : Arm64.State) :
    exec (.moveWide w op rd imm hw) s =
      (s.writeReg w rd (match op with
        | .MOVZ => (imm.zeroExtend 64) <<< hw
        | .MOVN => ~~~((imm.zeroExtend 64) <<< hw)
        | .MOVK => (s.readReg w rd &&& ~~~(0xffff#64 <<< hw)) ||| (imm.zeroExtend 64) <<< hw)).advancePC := by
  simp only [A64.exec, execInstWithSvc, execMoveWide]; rfl

theorem moveT_W {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width) (op : MoveWideOp)
    (rd : Arm64.Reg) (imm : BitVec 16) (hw : Nat) :
    (moveT σ w op rd imm hw).W ρ = (match op with
        | .MOVZ => (imm.zeroExtend 64) <<< hw
        | .MOVN => ~~~((imm.zeroExtend 64) <<< hw)
        | .MOVK => (s.readReg w rd &&& ~~~(0xffff#64 <<< hw)) ||| (imm.zeroExtend 64) <<< hw) := by
  cases op <;> simp only [moveT, Tm.W_lit, nf_W, Tm.W_rop, evalR, rdW_W h]

theorem exec_condSelect (w : Width) (op : CondSelectOp) (rd rn rm : Arm64.Reg) (cond : CondCode)
    (s : Arm64.State) :
    exec (.condSelect w op rd rn rm cond) s =
      (s.writeReg w rd (if ConditionHolds cond s.pstate then s.readReg w rn else
        match op with
        | .CSEL => s.readReg w rm
        | .CSINC => s.readReg w rm + 1#64
        | .CSINV => ~~~(s.readReg w rm)
        | .CSNEG => 0#64 - s.readReg w rm)).advancePC := by
  simp only [A64.exec, execInstWithSvc, execCondSelect]; rfl

theorem W_nfSel (ρ : Env) (c a b : Tm) :
    (nfSel c a b).W ρ = if c.B ρ then a.W ρ else b.W ρ := by
  unfold nfSel
  split
  · simp only [Tm.W_b2w, B_nfNot, Tm.W_lit]; cases c.B ρ <;> rfl
  · simp only [Tm.W_b2w, Tm.W_lit]; cases c.B ρ <;> rfl
  · exact W_nfIte ρ c _ _

theorem condSelT_W (ρ : Env) (op : CondSelectOp) (c a m : Tm) :
    (condSelT op c a m).W ρ = (if c.B ρ then a.W ρ else
        match op with
        | .CSEL => m.W ρ
        | .CSINC => m.W ρ + 1#64
        | .CSINV => ~~~(m.W ρ)
        | .CSNEG => 0#64 - m.W ρ) := by
  cases op <;> simp only [condSelT, W_nfSel, nf_W, Tm.W_rop, evalR, Tm.W_lit, xor_m1] <;> rfl

/-- Upstream's two-source result (`execDataProc2`). -/
def dp2res (w : Width) (op : DataProc2Op) (x y : Word) : Word :=
  match w, op with
  | .W32, .UDIV =>
    ((if y.truncate 32 == 0#32 then 0#32 else x.truncate 32 / y.truncate 32).zeroExtend 64)
  | .W64, .UDIV => if y == 0#64 then 0#64 else x / y
  | .W32, .SDIV =>
    ((if y.truncate 32 == 0#32 then 0#32 else BitVec.sdiv (x.truncate 32) (y.truncate 32)).zeroExtend 64)
  | .W64, .SDIV => if y == 0#64 then 0#64 else BitVec.sdiv x y
  | .W32, .LSLV => (shift32 (x.truncate 32) .LSL (y.truncate 32).toNat).zeroExtend 64
  | .W64, .LSLV => shift64 x .LSL y.toNat
  | .W32, .LSRV => (shift32 (x.truncate 32) .LSR (y.truncate 32).toNat).zeroExtend 64
  | .W64, .LSRV => shift64 x .LSR y.toNat
  | .W32, .ASRV => (shift32 (x.truncate 32) .ASR (y.truncate 32).toNat).zeroExtend 64
  | .W64, .ASRV => shift64 x .ASR y.toNat
  | .W32, .RORV => (shift32 (x.truncate 32) .ROR (y.truncate 32).toNat).zeroExtend 64
  | .W64, .RORV => shift64 x .ROR y.toNat

theorem exec_dataProc2 (w : Width) (op : DataProc2Op) (rd rn rm : Arm64.Reg) (s : Arm64.State) :
    exec (.dataProc2 w op rd rn rm) s =
      (s.writeReg w rd (dp2res w op (s.readReg w rn) (s.readReg w rm))).advancePC := by
  cases w <;> cases op <;> rfl

theorem dp2T_weq (ρ : Env) (w : Width) (op : DataProc2Op) {a b : Tm} {x y : Word}
    (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    WEq w ((dp2T w op a b).W ρ) (dp2res w op x y) := by
  unfold dp2res
  cases w
  · simp only [WEq] at ha hb ⊢
    have hz : (zx32T b).W ρ = (y.setWidth 32).setWidth 64 := by rw [zx32T_W, hb]
    have e0 : ((y.setWidth 32).setWidth 64 == (0 : Word)) = (y.setWidth 32 == 0#32) := by
      rw [show (0 : Word) = (0#32).setWidth 64 from rfl, zext32_beq]
    cases op <;>
      simp only [dp2T, W_nfIte, B_nfBr, evalBr, nf_W, Tm.W_rwop, evalRW, w32, Tm.W_lit, hz, e0,
        BitVec.truncate_eq_setWidth, shift32, ha, hb, setWidth32_zext, setWidth32_sext, rvDivu, rvDiv]
    · by_cases hy : y.setWidth 32 = 0#32 <;> simp [hy, setWidth32_sext]
    · by_cases hy : y.setWidth 32 = 0#32 <;> simp [hy, setWidth32_sext]
  · simp only [WEq] at ha hb
    subst ha hb
    cases op <;> simp only [dp2T, W_nfIte, B_nfBr, evalBr, nf_W, Tm.W_rop, evalR, Tm.W_lit,
      shift64, rvDivu, rvDiv, WEq]
    · by_cases hy : b.W ρ = 0#64 <;> simp [hy]
    · by_cases hy : b.W ρ = 0#64 <;> simp [hy]

theorem exec_dataProc3 (w : Width) (op : DataProc3Op) (rd rn rm ra : Arm64.Reg) (s : Arm64.State) :
    exec (.dataProc3 w op rd rn rm ra) s = execDataProc3 w op rd rn rm ra s := rfl

theorem weq_of_eq {w : Width} {a b : Word} (h : a = b) : WEq w a b := WEq.of_eq h

theorem dp3T_weq {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width)
    (op : DataProc3Op) (rn rm ra : Arm64.Reg) :
    WEq w ((dp3T σ op rn rm ra).W ρ)
      (match op with
      | .MADD =>
        match w with
        | .W32 => ((s.readReg32 ra) + (s.readReg32 rn) * (s.readReg32 rm)).zeroExtend 64
        | .W64 => (s.readReg64 ra) + (s.readReg64 rn) * (s.readReg64 rm)
      | .MSUB =>
        match w with
        | .W32 => ((s.readReg32 ra) - (s.readReg32 rn) * (s.readReg32 rm)).zeroExtend 64
        | .W64 => (s.readReg64 ra) - (s.readReg64 rn) * (s.readReg64 rm)
      | .SMADDL => (s.readReg64 ra) + (s.readReg32 rn).signExtend 64 * (s.readReg32 rm).signExtend 64
      | .SMSUBL => (s.readReg64 ra) - (s.readReg32 rn).signExtend 64 * (s.readReg32 rm).signExtend 64
      | .UMADDL => (s.readReg64 ra) + (s.readReg32 rn).zeroExtend 64 * (s.readReg32 rm).zeroExtend 64
      | .UMSUBL => (s.readReg64 ra) - (s.readReg32 rn).zeroExtend 64 * (s.readReg32 rm).zeroExtend 64
      | .SMULH => (((s.readReg64 rn).signExtend 128 * (s.readReg64 rm).signExtend 128) >>> 64).truncate 64
      | .UMULH => (((s.readReg64 rn).zeroExtend 128 * (s.readReg64 rm).zeroExtend 128) >>> 64).truncate 64) := by
  have en := rd64_W h rn
  have em := rd64_W h rm
  have ea := rd64_W h ra
  have ord : ∀ (f : Word → Word → Word), (∀ x y, f x y = f y x) →
      f ((order (rd64 σ rn) (rd64 σ rm)).1.W ρ) ((order (rd64 σ rn) (rd64 σ rm)).2.W ρ) =
        f ((rd64 σ rn).W ρ) ((rd64 σ rm).W ρ) := by
    intro f hf
    unfold order; split
    · exact hf _ _
    · rfl
  have cs : ∀ x y : Word, mulhSS x y = mulhSS y x := by
    intro x y; simp only [mulhSS, BitVec.mul_comm]
  have cu : ∀ x y : Word, mulhUU x y = mulhUU y x := by
    intro x y; simp only [mulhUU, BitVec.mul_comm]
  have osh := ord mulhSS cs
  have ouh := ord mulhUU cu
  cases op <;> simp only [dp3T, nf_W, Tm.W_rop, evalR, osh, ouh] <;>
    simp only [zx32T_W, sx32T_W, en, em, ea, mulhSS, mulhUU, State.readReg32,
      BitVec.truncate_eq_setWidth]
  · cases w
    · show _ = ((_ : BitVec 32).setWidth 64).setWidth 32
      rw [setWidth32_zext, setWidth32_add, setWidth32_mul]
    · rfl
  · cases w
    · show _ = ((_ : BitVec 32).setWidth 64).setWidth 32
      rw [setWidth32_zext, setWidth32_sub, setWidth32_mul]
    · rfl
  all_goals exact WEq.rfl' w _

theorem exec_adr (page : Bool) (rd : Arm64.Reg) (off : Word) (s : Arm64.State) :
    exec (.adr page rd off) s =
      (s.writeReg .W64 rd ((if page then s.pc &&& 0xfffffffffffff000#64 else s.pc) + off)).advancePC := rfl

/-! ## Bitfield moves -/

theorem readReg_w32_idem (s : Arm64.State) (r : Arm64.Reg) :
    ((s.readReg .W32 r).truncate 32).zeroExtend 64 = s.readReg .W32 r := by
  simp only [State.readReg, BitVec.truncate_eq_setWidth]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

theorem srcW_eq (s : Arm64.State) (w : Width) (r : Arm64.Reg) :
    (match w with | .W32 => ((s.readReg w r).truncate 32).zeroExtend 64 | .W64 => s.readReg w r) =
      s.readReg w r := by
  cases w
  · exact readReg_w32_idem s r
  · rfl

theorem sext_bits (x : Word) (k : Nat) (hk : k < 63) :
    (x >>> 0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (k - 0 + 1) - 1)) |||
        ((if x.getLsbD k = true then 18446744073709551615#64 else 0#64) &&&
          ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 (k - 0 + 1) - 1))) =
      (x.setWidth (k + 1)).signExtend 64 := by
  have e : Nat.shiftLeft 1 (k - 0 + 1) - 1 = 2 ^ (k + 1) - 1 := by
    show (1 <<< (k - 0 + 1)) - 1 = _
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.sub_zero]
  rw [e]
  ext i hi
  have hb : (BitVec.ofNat 64 (2 ^ (k + 1) - 1)).getLsbD i = decide (i < k + 1) := by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hi]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hb, BitVec.ushiftRight_zero,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_setWidth', hi]
  by_cases h1 : i < k + 1
  · simp [h1]
  · simp only [h1, decide_false, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_or]
    have hm : (BitVec.setWidth (k + 1) x).msb = x.getLsbD k := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]; simp
    rw [hm]
    have ha : (18446744073709551615#64).getLsbD i = true := by
      rw [show (18446744073709551615#64) = BitVec.allOnes 64 by decide, BitVec.getLsbD_allOnes]; simp [hi]
    cases x.getLsbD k <;> simp [ha]

theorem bop_beq : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false ∧ (BitfieldOp.BFM == BitfieldOp.UBFM) = false ∧
    (BitfieldOp.UBFM == BitfieldOp.SBFM) = false ∧ (BitfieldOp.BFM == BitfieldOp.SBFM) = false ∧
    (BitfieldOp.UBFM == BitfieldOp.UBFM) = true ∧ (BitfieldOp.SBFM == BitfieldOp.SBFM) = true ∧
    (RegWidth.W64 == RegWidth.W64) = true ∧ (RegWidth.W32 == RegWidth.W64) = false := by decide

theorem bitfield_weq {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width)
    (op : BitfieldOp) (rd rn : Arm64.Reg) (immr imms : Nat) {t : Tm}
    (hb : bitfieldT σ w op rd rn immr imms = some t) :
    WEq w (t.W ρ) (evalBitfield w op (s.readReg w rd) (s.readReg w rn) immr imms) := by
  have hsrc := rdW_W h w rn
  have hdst := rdW_W h w rd
  unfold bitfieldT at hb
  unfold evalBitfield
  simp only [srcW_eq] at hb ⊢
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bop_beq
  cases w <;> cases op <;> simp only [b1, b2, b3, b4, b5, b6, b7, b8, beq_self_eq_true, Bool.true_and, Bool.false_and,
    reduceCtorEq, beq_iff_eq, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hb ⊢
  all_goals
    generalize immr % _ = R at hb ⊢
    generalize imms % _ = S at hb ⊢
  iterate 8 (all_goals (try (split at hb <;> rename_i c <;>
    (try simp only [c, ite_true, ite_false, Bool.false_eq_true, Bool.not_eq_true] at ⊢))))
  all_goals (first | (cases hb; done) | (injection hb with e; subst e))
  all_goals simp only [readReg_w32_idem, hsrc, hdst, nf_W, Tm.W_rop, evalR, W_nfSh, W_nfShW,
    evalSh, evalShW, Tm.W_lit, Tm.W_uop, evalU, sx32T_W]
  all_goals first
    | exact WEq.rfl' _ _
    | exact weq_zext
    | (simp only [WEq, BitVec.truncate_eq_setWidth, setWidth32_sext, setWidth32_zext]; done)
    | skip
  all_goals
    rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨rfl, rfl⟩ := c
    exact (sext_bits _ _ (by decide)).symm
theorem exec_bitfield (w : Width) (op : BitfieldOp) (rd rn : Arm64.Reg) (immr imms : Nat)
    (s : Arm64.State) :
    exec (.bitfield w op rd rn immr imms) s =
      (s.writeReg w rd (evalBitfield w op (s.readReg w rd) (s.readReg w rn) immr imms)).advancePC := rfl

/-! ## Conditional compares -/

theorem exec_condCompareReg (w : Width) (isSub : Bool) (rn rm : Arm64.Reg) (nzcv : BitVec 4)
    (cond : CondCode) (s : Arm64.State) :
    exec (.condCompareReg w isSub rn rm nzcv cond) s =
      if ConditionHolds cond s.pstate then
        (match (evalAddSub w (if isSub then .SUBS else .ADDS) (s.readReg w rn) (s.readReg w rm) none).2 with
         | some ps => s.setPState ps
         | none => s).advancePC
      else (s.setPState (PState.ofBits4 nzcv)).advancePC := by
  simp only [A64.exec, execInstWithSvc, execCondCompare]; rfl

theorem exec_condCompareImm (w : Width) (isSub : Bool) (rn : Arm64.Reg) (imm : BitVec 5)
    (nzcv : BitVec 4) (cond : CondCode) (s : Arm64.State) :
    exec (.condCompareImm w isSub rn imm nzcv cond) s =
      if ConditionHolds cond s.pstate then
        (match (evalAddSub w (if isSub then .SUBS else .ADDS) (s.readReg w rn) (imm.zeroExtend 64) none).2 with
         | some ps => s.setPState ps
         | none => s).advancePC
      else (s.setPState (PState.ofBits4 nzcv)).advancePC := by
  simp only [A64.exec, execInstWithSvc, execCondCompare]; rfl

theorem rep_cmpFlags {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width)
    (isSub : Bool) {a b : Tm} {x y : Word} (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    ∃ ps, (evalAddSub w (if isSub then .SUBS else .ADDS) x y none).2 = some ps ∧
      Rep ρ (cmpFlags σ w isSub a b) (s.setPState ps) := by
  cases isSub
  · exact rep_addFlags h w ha hb
  · exact rep_subFlags h w ha hb

theorem pick_ok {ρ : Env} {σt : Side} {st : Arm64.State} (ht : Rep ρ σt st) {c : Tm} {j : Nat}
    (hj : j < 7) (b : Bool) :
    FlOk ρ (pick σt c (32 + j) b) (if c.B ρ then flagOf st.pstate j else b) := by
  intro hb
  unfold pick at hb ⊢
  cases hf : flagT σt (32 + j) with
  | none => rw [hf] at hb; cases hb
  | some t =>
    simp only [B_asB, B_nfIte, Tm.B_blit, flagT_sound ht hj hf]

theorem rep_ccFlags {ρ : Env} {σ σt : Side} {s : Arm64.State} (h : Rep ρ σ s) {c : Tm}
    {cond : CondCode} (hc : c.B ρ = ConditionHolds cond s.pstate) {ps : PState}
    (ht : Rep ρ σt (s.setPState ps)) (nzcv : BitVec 4) :
    Rep ρ (ccFlags σ σt c nzcv)
      (s.setPState (if ConditionHolds cond s.pstate then ps else PState.ofBits4 nzcv)) := by
  have hp : (s.setPState ps).pstate = ps := rfl
  have e : ∀ j (b : Bool), (if c.B ρ then flagOf ps j else b) =
      (if ConditionHolds cond s.pstate then flagOf ps j else b) := by intro j b; rw [hc]
  unfold ccFlags
  apply rep_setFl h
  · have := pick_ok ht (j := 0) (c := c) (by decide) (PState.ofBits4 nzcv).n
    rw [hp, e] at this; intro hb; rw [this hb]; split <;> rfl
  · have := pick_ok ht (j := 1) (c := c) (by decide) (PState.ofBits4 nzcv).z
    rw [hp, e] at this; intro hb; rw [this hb]; split <;> rfl
  · have := pick_ok ht (j := 2) (c := c) (by decide) (PState.ofBits4 nzcv).c
    rw [hp, e] at this; intro hb; rw [this hb]; split <;> rfl
  · have := pick_ok ht (j := 3) (c := c) (by decide) (PState.ofBits4 nzcv).v
    rw [hp, e] at this; intro hb; rw [this hb]; split <;> rfl
  · have := pick_ok ht (j := 4) (c := c) (by decide) ((PState.ofBits4 nzcv).n != (PState.ofBits4 nzcv).v)
    rw [hp, e] at this; intro hb; rw [this hb]; split <;> rfl
  · have := pick_ok ht (j := 5) (c := c) (by decide) ((PState.ofBits4 nzcv).c && !(PState.ofBits4 nzcv).z)
    rw [hp, e] at this; intro hb; rw [this hb]; split <;> rfl
  · have := pick_ok ht (j := 6) (c := c) (by decide)
      (!(PState.ofBits4 nzcv).z && (PState.ofBits4 nzcv).n == (PState.ofBits4 nzcv).v)
    rw [hp, e] at this; intro hb; rw [this hb]; split <;> rfl

theorem rep_ccmp {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {p : Word}
    (hp : s.pc = p) {c : Tm} {cond : CondCode} (hc : c.B ρ = ConditionHolds cond s.pstate)
    (w : Width) (isSub : Bool) {a b : Tm} {x y : Word} (ha : WEq w (a.W ρ) x)
    (hb : WEq w (b.W ρ) y) (nzcv : BitVec 4) :
    Rep ρ { ccFlags σ (cmpFlags σ w isSub a b) c nzcv with pc := some (p + 4) }
      (if ConditionHolds cond s.pstate then
        (match (evalAddSub w (if isSub then .SUBS else .ADDS) x y none).2 with
         | some ps => s.setPState ps
         | none => s).advancePC
      else (s.setPState (PState.ofBits4 nzcv)).advancePC) := by
  obtain ⟨ps, hps, ht⟩ := rep_cmpFlags h w isSub ha hb
  have r := rep_advance (rep_ccFlags h hc ht nzcv) (p := p) hp
  rw [hps]
  split
  · rename_i hh; simpa only [hh, ite_true] using r
  · rename_i hh; simpa only [hh, Bool.false_eq_true, ite_false] using r

end NoCompiler.A64.Rel
