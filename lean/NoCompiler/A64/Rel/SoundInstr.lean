import NoCompiler.A64.Rel.SoundMem

/-!
Each instruction class: the symbolic step covers the machine step (`Gen.Covers`).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

abbrev Cov (ρ : Env) (s' : Arm64.State) (r : Res) : Prop := Rel.Gen.Covers mach 30 ρ s' r

theorem writeReg_pc (s : Arm64.State) (w : Width) (r : Arm64.Reg) (v : Word) :
    (s.writeReg w r v).pc = s.pc := by cases r <;> rfl

theorem writeReg64_pc (s : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (s.writeReg64 r v).pc = s.pc := by cases r <;> rfl

/-- The hypotheses every class lemma takes. -/
structure Ctx (ld : LdOp → Tm → Tm → Tm) (ρ : Env) (σ : Side) (s : Arm64.State) (p : Word) : Prop where
  ld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ
  rep : Rep ρ σ s
  pc : s.pc = p
  uf : ρ.u = fpU

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_ldr (C : Ctx ld ρ σ s p) (w : Width) (sz : MemWidth) (signed : Bool) (rt : Arm64.Reg)
    (addr : AddrMode) (hs : (exec (.ldr w sz signed rt addr) s).status = .Running) :
    Cov ρ (exec (.ldr w sz signed rt addr) s) (step1 ld p (.ldr w sz signed rt addr) σ) := by
  rw [exec_ldr_ok w sz signed rt addr s hs C.rep.2.1]
  have hok := addrT_ok C.rep addr
  have hw := rep_wb C.rep hok
  have hv := ld_W C.ld C.rep sz signed (ea := (addrT σ addr).1) hok.1
  have r := rep_ldDest hw w sz signed rt hv
  have r2 := rep_advance r (p := p) (by rw [writeReg_pc, wbS_pc, C.pc])
  exact r2

theorem cov_str (C : Ctx ld ρ σ s p) (sz : MemWidth) (rt : Arm64.Reg) (addr : AddrMode)
    (hs : (exec (.str sz rt addr) s).status = .Running) :
    Cov ρ (exec (.str sz rt addr) s) (step1 ld p (.str sz rt addr) σ) := by
  rw [exec_str_ok sz rt addr s hs C.rep.2.1]
  have hok := addrT_ok C.rep addr
  have hm : (Tm.st sz.bytes σ.mem (addrT σ addr).1 (rd64 σ rt)).M ρ =
      view (s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)) := by
    rw [Tm.M_st, C.rep.memEq, hok.1, rd64_W C.rep, view_writeSized]
  have h1 := rep_setMem C.rep hm
  have hok' : AddrOk ρ (addrT σ addr) (evalAddrMode s addr) := hok
  have hw := rep_wb (σ := { σ with mem := .st sz.bytes σ.mem (addrT σ addr).1 (rd64 σ rt) }) h1
    (p := (addrT σ addr)) hok'
  exact rep_advance hw (p := p) (by rw [wbS_pc, ← C.pc]; rfl)

theorem cov_ldp (C : Ctx ld ρ σ s p) (w : Width) (signed : Bool) (rt1 rt2 : Arm64.Reg)
    (addr : AddrMode) (hs : (exec (.ldp w signed rt1 rt2 addr) s).status = .Running) :
    Cov ρ (exec (.ldp w signed rt1 rt2 addr) s) (step1 ld p (.ldp w signed rt1 rt2 addr) σ) := by
  rw [exec_ldp_ok w signed rt1 rt2 addr s hs C.rep.2.1]
  have hok := addrT_ok C.rep addr
  have hw := rep_wb C.rep hok
  have hv1 := ld_W C.ld C.rep (pairSz w signed) signed (ea := (addrT σ addr).1) hok.1
  have hea2 : (nf (.rop .add (addrT σ addr).1 (.lit (pairStep w signed)))).W ρ =
      (evalAddrMode s addr).1 + pairStep w signed := by
    rw [nf_W]; simp only [Tm.W_rop, evalR, Tm.W_lit, hok.1]
  have hv2 := ld_W C.ld C.rep (pairSz w signed) signed hea2
  have r1 := rep_ldDest hw (if signed then .W64 else w) (pairSz w signed) signed rt1 hv1
  have r2 := rep_ldDest r1 (if signed then .W64 else w) (pairSz w signed) signed rt2 hv2
  exact rep_advance r2 (p := p) (by rw [writeReg_pc, writeReg_pc, wbS_pc, C.pc])

theorem cov_stp (C : Ctx ld ρ σ s p) (w : Width) (rt1 rt2 : Arm64.Reg) (addr : AddrMode)
    (hs : (exec (.stp w rt1 rt2 addr) s).status = .Running) :
    Cov ρ (exec (.stp w rt1 rt2 addr) s) (step1 ld p (.stp w rt1 rt2 addr) σ) := by
  rw [exec_stp_ok w rt1 rt2 addr s hs C.rep.2.1]
  have hok := addrT_ok C.rep addr
  have hea2 : (nf (.rop .add (addrT σ addr).1 (.lit (pairStep w false)))).W ρ =
      (evalAddrMode s addr).1 + pairStep w false := by
    rw [nf_W]; simp only [Tm.W_rop, evalR, Tm.W_lit, hok.1]
  have hm : (Tm.st (pairSz w false).bytes (.st (pairSz w false).bytes σ.mem (addrT σ addr).1 (rd64 σ rt1))
        (nf (.rop .add (addrT σ addr).1 (.lit (pairStep w false)))) (rd64 σ rt2)).M ρ =
      view ((s.mem.writeSized (pairSz w false) (evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
          (pairSz w false) ((evalAddrMode s addr).1 + pairStep w false) (s.readReg64 rt2)) := by
    rw [Tm.M_st, Tm.M_st, C.rep.memEq, hok.1, hea2, rd64_W C.rep, rd64_W C.rep, view_writeSized,
      view_writeSized]
  have h1 := rep_setMem C.rep hm
  have hw := rep_wb h1 (p := (addrT σ addr)) hok
  exact rep_advance hw (p := p) (by rw [wbS_pc, ← C.pc]; rfl)

/-! ## Data processing -/

theorem cov_addSubImm (C : Ctx ld ρ σ s p) (w : Width) (op : AddSubOp) (rd rn : Arm64.Reg)
    (imm : BitVec 12) (sh : Bool) :
    Cov ρ (exec (.addSubImm w op rd rn imm sh) s) (step1 ld p (.addSubImm w op rd rn imm sh) σ) := by
  rw [exec_addSubImm]
  exact rep_asState C.rep C.pc w op rd (rd64_weq C.rep w rn) (WEq.of_eq rfl)

theorem cov_addSubShift (C : Ctx ld ρ σ s p) (w : Width) (op : AddSubOp) (rd rn rm : Arm64.Reg)
    (st : ShiftType) (amt : Nat) :
    Cov ρ (exec (.addSubShift w op rd rn rm st amt) s)
      (step1 ld p (.addSubShift w op rd rn rm st amt) σ) := by
  rw [exec_addSubShift]
  exact rep_asState C.rep C.pc w op rd (rd64_weq C.rep w rn)
    (shiftT_weq ρ w _ st amt (rd64_weq C.rep w rm))

theorem cov_logicalImm (C : Ctx ld ρ σ s p) (w : Width) (op : LogicalOp) (rd rn : Arm64.Reg)
    (mask : Word) :
    Cov ρ (exec (.logicalImm w op rd rn mask) s) (step1 ld p (.logicalImm w op rd rn mask) σ) := by
  rw [exec_logicalImm]
  exact rep_lgState C.rep C.pc w op rd (rd64_weq C.rep w rn) (WEq.of_eq rfl)

theorem cov_logicalShift (C : Ctx ld ρ σ s p) (w : Width) (op : LogicalOp) (rd rn rm : Arm64.Reg)
    (st : ShiftType) (amt : Nat) :
    Cov ρ (exec (.logicalShift w op rd rn rm st amt) s)
      (step1 ld p (.logicalShift w op rd rn rm st amt) σ) := by
  rw [exec_logicalShift]
  exact rep_lgState C.rep C.pc w op rd (rd64_weq C.rep w rn)
    (shiftT_weq ρ w _ st amt (rd64_weq C.rep w rm))

theorem cov_moveWide (C : Ctx ld ρ σ s p) (w : Width) (op : MoveWideOp) (rd : Arm64.Reg)
    (imm : BitVec 16) (hw : Nat) :
    Cov ρ (exec (.moveWide w op rd imm hw) s) (step1 ld p (.moveWide w op rd imm hw) σ) := by
  rw [exec_moveWide]
  exact rep_wr1 C.rep C.pc w rd (WEq.of_eq (moveT_W C.rep w op rd imm hw))

theorem cov_bitfield (C : Ctx ld ρ σ s p) (w : Width) (op : BitfieldOp) (rd rn : Arm64.Reg)
    (immr imms : Nat) :
    Cov ρ (exec (.bitfield w op rd rn immr imms) s) (step1 ld p (.bitfield w op rd rn immr imms) σ) := by
  rw [exec_bitfield]
  show Cov ρ _ (match bitfieldT σ w op rd rn immr imms with
    | some t => Res.next { wrW σ w rd t with pc := some (p + 4) }
    | none => .stuck)
  cases hb : bitfieldT σ w op rd rn immr imms with
  | none => trivial
  | some t => exact rep_wr1 C.rep C.pc w rd (bitfield_weq C.rep w op rd rn immr imms hb)

theorem cov_condSelect (C : Ctx ld ρ σ s p) (w : Width) (op : CondSelectOp) (rd rn rm : Arm64.Reg)
    (cond : CondCode) :
    Cov ρ (exec (.condSelect w op rd rn rm cond) s) (step1 ld p (.condSelect w op rd rn rm cond) σ) := by
  rw [exec_condSelect]
  show Cov ρ _ (match condT σ cond with
    | some c => Res.next { wrW σ w rd (condSelT op c (rdW σ w rn) (rdW σ w rm)) with pc := some (p + 4) }
    | none => .stuck)
  cases hc : condT σ cond with
  | none => trivial
  | some c =>
    apply rep_wr1 C.rep C.pc w rd (WEq.of_eq _)
    rw [condSelT_W, condT_sound C.rep hc, rdW_W C.rep, rdW_W C.rep]

theorem cov_dataProc3 (C : Ctx ld ρ σ s p) (w : Width) (op : DataProc3Op) (rd rn rm ra : Arm64.Reg) :
    Cov ρ (exec (.dataProc3 w op rd rn rm ra) s) (step1 ld p (.dataProc3 w op rd rn rm ra) σ) := by
  rw [exec_dataProc3]
  exact rep_wr1 C.rep C.pc w rd (dp3T_weq C.rep w op rn rm ra)

theorem cov_adr (C : Ctx ld ρ σ s p) (page : Bool) (rd : Arm64.Reg) (off : Word) :
    Cov ρ (exec (.adr page rd off) s) (step1 ld p (.adr page rd off) σ) := by
  rw [exec_adr, C.pc]
  exact rep_wr1 C.rep C.pc .W64 rd (WEq.of_eq rfl)

theorem cov_nop (C : Ctx ld ρ σ s p) : Cov ρ (exec .nop s) (step1 ld p .nop σ) :=
  rep_advance C.rep C.pc

/-! ## Branches -/

theorem cov_b (C : Ctx ld ρ σ s p) (off : Word) : Cov ρ (exec (.b off) s) (step1 ld p (.b off) σ) := by
  have hp := C.pc
  subst hp
  exact rep_setPC C.rep (s.pc + off)

theorem cov_jump (C : Ctx ld ρ σ s p) (rn : Arm64.Reg) :
    Cov ρ (s.setPC (s.readReg64 rn)) (jumpT σ (rd64 σ rn)) := by
  have e := rd64_W C.rep rn
  generalize rd64 σ rn = T at e
  unfold jumpT
  split
  · rw [← e]; exact rep_pc C.rep none _ rfl
  · rename_i q; rw [← e]; exact rep_pc C.rep (some q) _ rfl
  · trivial

theorem cov_ret (C : Ctx ld ρ σ s p) (rn : Arm64.Reg) :
    Cov ρ (exec (.ret rn) s) (step1 ld p (.ret rn) σ) := cov_jump C rn

theorem cov_br (C : Ctx ld ρ σ s p) (rn : Arm64.Reg) :
    Cov ρ (exec (.br rn) s) (step1 ld p (.br rn) σ) := cov_jump C rn

theorem cov_bl (C : Ctx ld ρ σ s p) (off : Word) :
    Cov ρ (exec (.bl off) s) (step1 ld p (.bl off) σ) := by
  have hp := C.pc
  subst hp
  show Rep ρ { wr64 σ Arm64.Reg.lr (.lit (s.pc + 4)) with pc := some (s.pc + off) }
    ((s.writeReg64 Arm64.Reg.lr (s.pc + 4#64)).setPC (s.pc + off))
  exact rep_pc (rep_wr64 C.rep _ (Tm.W_lit ρ _)) (some (s.pc + off)) _ rfl

end

end NoCompiler.A64.Rel
