import NoCompiler.ISA.AArch64.Rel.DagSound

/-!
# The AArch64 shared-graph step against the instruction formulas

`Agree V ρ σ σt`: the side here (linear forms over the table, values `V`) and the general
checker's side `σt` (tree terms, environment `ρ`) have the same register values, carry flag and
memory. `dStep_agree` preserves agreement between the graph step and the instruction formula.
DagRun.lean connects the formula to the machine step.
-/
namespace NoCompiler.A64.Rel.Dag
open NoCompiler NoCompiler.Rel Arm64
open NoCompiler.Rel.Dag (Lin insT sumT carryW wrOf memOf eval_const eval_atom eval_add eval_scale
  eval_sub eval_isConst carry_ult carryW_comm)

/-- The general checker's step with loads kept as they are. -/
abbrev tld : LdOp → Tm → Tm → Tm := fun op m a => Tm.ld op m a

def Agree (V : Nat → Word) (ρ : Env) (σ : ASide) (σt : Side) : Prop :=
  (∀ r < 32, (σ.regs r).eval V = (σt.regs r).W ρ) ∧
  (∀ c, σ.carry = some c → (σt.regs slotC).isB = true ∧ c.eval V = bool64 ((σt.regs slotC).B ρ)) ∧
  σt.mem.M ρ = memOf V σ.stores (ρ.m 0)

section
variable {V : Nat → Word} {ρ : Env} {σ : ASide} {σt : Side}

theorem Agree.get (h : Agree V ρ σ σt) (r : Arm64.Reg) : (σ.get r).eval V = (rd64 σt r).W ρ := by
  cases r with
  | gpr i =>
    simp only [ASide.get, rd64]
    split
    · exact h.1 _ (by omega)
    · simp
  | sp => exact h.1 31 (by omega)
  | xzr => simp [ASide.get, rd64]

theorem wr64_regs_lt (σt : Side) (r : Arm64.Reg) (t : Tm) (q : Nat) :
    (wr64 σt r t).regs q = match r with
      | .gpr i => if i.toNat < 31 ∧ q = i.toNat then t else σt.regs q
      | .sp => if q = 31 then t else σt.regs q
      | .xzr => σt.regs q := by
  cases r with
  | gpr i =>
    simp only [wr64]
    split
    · rename_i hi; simp only [Rel.Gen.set]; by_cases hq : q = i.toNat <;> simp [hq, hi]
    · rename_i hi; simp [hi]
  | sp => simp only [wr64, Rel.Gen.set]
  | xzr => rfl

theorem wr64_mem (σt : Side) (r : Arm64.Reg) (t : Tm) : (wr64 σt r t).mem = σt.mem := by
  cases r <;> simp only [wr64] <;> (try split) <;> rfl

theorem wr64_slotC (σt : Side) (r : Arm64.Reg) (t : Tm) : (wr64 σt r t).regs slotC = σt.regs slotC := by
  rw [wr64_regs_lt]; cases r <;> simp [slotC] <;> omega

theorem Agree.set (h : Agree V ρ σ σt) {x : Lin} {t : Tm} (hx : x.eval V = t.W ρ) (r : Arm64.Reg) :
    Agree V ρ (σ.set r x) (wr64 σt r t) := by
  obtain ⟨hr, hc, hm⟩ := h
  have hcar : (σ.set r x).carry = σ.carry := by cases r <;> simp only [ASide.set] <;> (try split) <;> rfl
  have hst : (σ.set r x).stores = σ.stores := by cases r <;> simp only [ASide.set] <;> (try split) <;> rfl
  refine ⟨fun q hq => ?_, fun c hcc => ?_, ?_⟩
  · rw [wr64_regs_lt]
    cases r with
    | gpr i =>
      simp only [ASide.set]
      split
      · rename_i hi
        by_cases e : q = i.toNat
        · simp [e, hi, hx]
        · simp only [e, if_false, and_false]; exact hr q hq
      · rename_i hi; simp only [hi, false_and, if_false]; exact hr q hq
    | sp =>
      simp only [ASide.set]
      by_cases e : q = 31
      · simp [e, hx]
      · simp only [e, if_false]; exact hr q hq
    | xzr => exact hr q hq
  · rw [hcar] at hcc; rw [wr64_slotC]; exact hc c hcc
  · rw [wr64_mem, hm, hst]

theorem Agree.pc (h : Agree V ρ σ σt) (p : Option Word) : Agree V ρ σ { σt with pc := p } := h

theorem Agree.setW64 (h : Agree V ρ σ σt) {x : Lin} {t : Tm} (hx : x.eval V = t.W ρ) (r : Arm64.Reg) :
    Agree V ρ (σ.set r x) (wrW σt .W64 r t) := h.set hx r

/-- Setting the flags: the registers and memory stay, the carry is the given condition's. -/
theorem Agree.setFl (h : Agree V ρ σ σt) {cd : Lin} {n z c v lt hi gt : Tm} (hc : c.isB = true)
    (hv : cd.eval V = bool64 (c.B ρ)) :
    Agree V ρ { σ with carry := some cd } (NoCompiler.A64.Rel.setFl σt n z c v lt hi gt) := by
  obtain ⟨hr, _, hm⟩ := h
  refine ⟨fun q hq => ?_, fun c' hc' => ?_, hm⟩
  · simp only [NoCompiler.A64.Rel.setFl, slotN, slotZ, slotC, slotV, slotLT, slotHI, slotGT]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hr q hq
  · simp only [Option.some.injEq] at hc'; subst hc'
    simp only [NoCompiler.A64.Rel.setFl, slotN, slotZ, slotC]
    simp only [show (34 : Nat) ≠ 32 by decide, show (34 : Nat) ≠ 33 by decide, if_false, if_true]
    exact ⟨hc, hv⟩

theorem Agree.noCarry (h : Agree V ρ σ σt) (σt' : Side) (hr : ∀ q < 32, σt'.regs q = σt.regs q)
    (hm : σt'.mem = σt.mem) : Agree V ρ { σ with carry := none } σt' := by
  obtain ⟨hr0, _, hm0⟩ := h
  unfold Agree
  refine ⟨fun q hq => ?_, fun c hc => ?_, ?_⟩
  · rw [hr q hq]; exact hr0 q hq
  · simp at hc
  · rw [hm]; exact hm0

end

/-! ## The operations against the general checker's terms -/

theorem carry_add (x y : Word) : bool64 ((x + y).ult x) = carryW x y := by
  rw [carry_ult]; congr 1; bv_omega

theorem bool64_not (b : Bool) : (1 : Word) - bool64 b = bool64 (!b) := by cases b <;> decide

theorem xor_m1_eq (y : Word) : y ^^^ (-1) = -1 - y := xor_m1'' y

theorem not_eq_m1 (y : Word) : 18446744073709551615#64 - y = ~~~y := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_not, BitVec.toNat_sub]; simp; omega

section
variable (e : Nat → Word) (m : Mem) {F : Array Atom} {B : Array Nat} (hw : wfTab F B = true)
  {ρ : Env}
include hw

theorem dShift_spec (ds : DS) (x : Lin) (st : ShiftType) (amt : Nat) :
    DSle ds (dShift ds x st amt).1 ∧ (Within (dShift ds x st amt).1 F B → ∀ t : Tm,
      x.eval (avals e m F) = t.W ρ →
      (dShift ds x st amt).2.eval (avals e m F) = (shiftT .W64 t st amt).W ρ) := by
  cases st <;> simp only [dShift, shiftT] <;>
  · obtain ⟨hp, he⟩ := dSh_spec e m hw ds _ x _
    exact ⟨hp, fun hF t hx => by rw [he hF, W_nfSh, hx]⟩

theorem dAddSub_agree {ds : DS} {σ : ASide} {σt : Side} (h : Agree (avals e m F) ρ σ σt)
    (op : AddSubOp) (rd : Arm64.Reg) {x y : Lin} {a b : Tm} (hx : x.eval (avals e m F) = a.W ρ)
    (hy : y.eval (avals e m F) = b.W ρ) :
    DSle ds (dAddSub ds σ op rd x y).1 ∧ (Within (dAddSub ds σ op rd x y).1 F B →
      Agree (avals e m F) ρ (dAddSub ds σ op rd x y).2 (addSubRes σt .W64 op rd a b)) := by
  cases op
  · refine ⟨DSle.refl _, fun _ => ?_⟩
    exact h.set (by simp [addSubT, nf_W, eval_add, hx, hy, evalR]) rd
  · obtain ⟨hp, he⟩ := dCarry_spec e m hw ds x y
    refine ⟨hp, fun hF => ?_⟩
    simp only [dAddSub, addSubRes, addFlags]
    have h1 := h.set (x := x.add y) (t := addSubT .ADDS a b)
      (by simp [addSubT, nf_W, eval_add, hx, hy, evalR]) rd
    have hc : (dCarry ds x y).2.eval (avals e m F) =
        bool64 ((nfBr .bltu (nf (.rop .add a b)) a).B ρ) := by
      rw [he hF, B_nfBr]; simp only [evalBr, nf_W, Tm.W_rop, evalR, hx, hy, carry_add]
    split <;> exact h1.setFl (nfBr_isB _ _ _) hc
  · refine ⟨DSle.refl _, fun _ => ?_⟩
    exact h.set (by simp [addSubT, nf_W, eval_sub, hx, hy, evalR]) rd
  · obtain ⟨hp, he⟩ := dRop_spec e m hw ds .sltu x y
    refine ⟨hp, fun hF => ?_⟩
    simp only [dAddSub, addSubRes, subFlags]
    have h1 := h.set (x := x.sub y) (t := addSubT .SUBS a b)
      (by simp [addSubT, nf_W, eval_sub, hx, hy, evalR]) rd
    apply h1.setFl (nfNot_isB _)
    rw [eval_sub, eval_const, he hF, B_nfNot, B_nfBr]
    simp only [evalR, evalBr, hx, hy, bool64_not]

theorem dAddSub_spec (ds : DS) (σ : ASide) (op : AddSubOp) (rd : Arm64.Reg) (x y : Lin) :
    DSle ds (dAddSub ds σ op rd x y).1 ∧ (Within (dAddSub ds σ op rd x y).1 F B →
      ∀ (σt : Side) (a b : Tm), Agree (avals e m F) ρ σ σt → x.eval (avals e m F) = a.W ρ →
        y.eval (avals e m F) = b.W ρ →
        Agree (avals e m F) ρ (dAddSub ds σ op rd x y).2 (addSubRes σt .W64 op rd a b)) := by
  have hle : DSle ds (dAddSub ds σ op rd x y).1 := by
    cases op
    · exact DSle.refl _
    · exact (dCarry_spec e m hw ds x y).1
    · exact DSle.refl _
    · exact (dRop_spec e m hw ds .sltu x y).1
  exact ⟨hle, fun hF σt a b ht hx hy => (dAddSub_agree e m hw (ρ := ρ) ht op rd hx hy).2 hF⟩

theorem dLogic_agree {ds : DS} {σ : ASide} {σt : Side} (h : Agree (avals e m F) ρ σ σt)
    (op : LogicalOp) (rd : Arm64.Reg) {x y : Lin} {a b : Tm} (hx : x.eval (avals e m F) = a.W ρ)
    (hy : y.eval (avals e m F) = b.W ρ) :
    DSle ds (dLogic ds σ op rd x y).1 ∧ (Within (dLogic ds σ op rd x y).1 F B →
      Agree (avals e m F) ρ (dLogic ds σ op rd x y).2 (logicRes σt .W64 op rd a b)) := by
  have hn : ((Lin.const (-1)).sub y).eval (avals e m F) = (nf (.rop .xor b (.lit (-1)))).W ρ := by
    rw [eval_sub, eval_const, nf_W]; simp only [Tm.W_rop, Tm.W_lit, evalR, hy, xor_m1_eq]
  have key : ∀ (o : ROp) (y' : Lin) (b' : Tm), y'.eval (avals e m F) = b'.W ρ →
      DSle ds (dRop ds o x y').1 ∧ (Within (dRop ds o x y').1 F B →
        (dRop ds o x y').2.eval (avals e m F) = (nf (.rop o a b')).W ρ) := by
    intro o y' b' hy'
    obtain ⟨hp, he⟩ := dRop_spec e m hw ds o x y'
    exact ⟨hp, fun hF => by rw [he hF, nf_W, Tm.W_rop, hx, hy']⟩
  cases op <;> simp only [dLogic, logicRes, logicT]
  all_goals first
    | (obtain ⟨hp, he⟩ := key .and y b hy
       exact ⟨hp, fun hF => h.set (he hF) rd⟩)
    | (obtain ⟨hp, he⟩ := key .and _ _ hn
       exact ⟨hp, fun hF => h.set (he hF) rd⟩)
    | (obtain ⟨hp, he⟩ := key .or y b hy
       exact ⟨hp, fun hF => h.set (he hF) rd⟩)
    | (obtain ⟨hp, he⟩ := key .or _ _ hn
       exact ⟨hp, fun hF => h.set (he hF) rd⟩)
    | (obtain ⟨hp, he⟩ := key .xor y b hy
       exact ⟨hp, fun hF => h.set (he hF) rd⟩)
    | (obtain ⟨hp, he⟩ := key .xor _ _ hn
       exact ⟨hp, fun hF => h.set (he hF) rd⟩)
    | (obtain ⟨hp, he⟩ := key .and y b hy
       refine ⟨hp, fun hF => ?_⟩
       simp only [logicFlags]
       exact (h.set (he hF) rd).setFl rfl (by simp [bool64]))
    | (obtain ⟨hp, he⟩ := key .and _ _ hn
       refine ⟨hp, fun hF => ?_⟩
       simp only [logicFlags]
       exact (h.set (he hF) rd).setFl rfl (by simp [bool64]))

theorem dLogic_spec (ds : DS) (σ : ASide) (op : LogicalOp) (rd : Arm64.Reg) (x y : Lin) :
    DSle ds (dLogic ds σ op rd x y).1 ∧ (Within (dLogic ds σ op rd x y).1 F B →
      ∀ (σt : Side) (a b : Tm), Agree (avals e m F) ρ σ σt → x.eval (avals e m F) = a.W ρ →
        y.eval (avals e m F) = b.W ρ →
        Agree (avals e m F) ρ (dLogic ds σ op rd x y).2 (logicRes σt .W64 op rd a b)) := by
  have hle : DSle ds (dLogic ds σ op rd x y).1 := by
    cases op <;> simp only [dLogic] <;> first
      | exact (dRop_spec e m hw ds .and _ _).1
      | exact (dRop_spec e m hw ds .or _ _).1
      | exact (dRop_spec e m hw ds .xor _ _).1
  exact ⟨hle, fun hF σt a b ht hx hy => (dLogic_agree e m hw (ρ := ρ) ht op rd hx hy).2 hF⟩

end

/-! ## Addresses and write-backs -/

def NbAgree (V : Nat → Word) (ρ : Env) : Option (Arm64.Reg × Lin) → Option (Arm64.Reg × Tm) → Prop
  | none, none => True
  | some (b, x), some (b', t) => b = b' ∧ x.eval V = t.W ρ
  | _, _ => False

theorem Agree.wb {V : Nat → Word} {ρ : Env} {σ : ASide} {σt : Side} (h : Agree V ρ σ σt)
    {nb : Option (Arm64.Reg × Lin)} {nbt : Option (Arm64.Reg × Tm)} (hn : NbAgree V ρ nb nbt) :
    Agree V ρ (dWb σ nb) (wb σt nbt) := by
  cases nb with
  | none => cases nbt with
    | none => exact h
    | some _ => cases hn
  | some p => cases nbt with
    | none => cases hn
    | some q =>
      obtain ⟨b, x⟩ := p; obtain ⟨b', t⟩ := q
      obtain ⟨rfl, hx⟩ := hn
      exact h.set hx b

section
variable (e : Nat → Word) (m : Mem) {F : Array Atom} {B : Array Nat} (hw : wfTab F B = true)
  {ρ : Env}
include hw

theorem dAddr_spec {ds ds' : DS} {σ : ASide}
    {addr : AddrMode} {ea : Lin} {nb : Option (Arm64.Reg × Lin)}
    (hd : dAddr ds σ addr = some (ds', ea, nb)) :
    DSle ds ds' ∧ (Within ds' F B → ∀ σt : Side, Agree (avals e m F) ρ σ σt →
      ea.eval (avals e m F) = (addrT σt addr).1.W ρ ∧ NbAgree (avals e m F) ρ nb (addrT σt addr).2) := by
  cases addr with
  | Offset b off =>
    simp only [dAddr, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl, rfl⟩ := hd
    exact ⟨DSle.refl _, fun _ σt h => ⟨by simp [addrT, nf_W, evalR, h.get b], trivial⟩⟩
  | UnscaledOffset b off =>
    simp only [dAddr, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl, rfl⟩ := hd
    exact ⟨DSle.refl _, fun _ σt h => ⟨by simp [addrT, nf_W, evalR, h.get b], trivial⟩⟩
  | PreIndex b off =>
    simp only [dAddr, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl, rfl⟩ := hd
    refine ⟨DSle.refl _, fun _ σt h => ?_⟩
    have e1 : ((σ.get b).add (.const off)).eval (avals e m F) =
        (nf (.rop .add (rd64 σt b) (.lit off))).W ρ := by simp [nf_W, evalR, h.get b]
    exact ⟨e1, ⟨rfl, e1⟩⟩
  | PostIndex b off =>
    simp only [dAddr, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl, rfl⟩ := hd
    exact ⟨DSle.refl _, fun _ σt h => ⟨h.get b, ⟨rfl, by simp [nf_W, evalR, h.get b]⟩⟩⟩
  | RegOffset b ix ext amt =>
    simp only [dAddr] at hd
    split at hd
    all_goals first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at hd
         obtain ⟨rfl, rfl, rfl⟩ := hd
         obtain ⟨hp, he⟩ := dSh_spec e m hw ds .slli (σ.get ix) amt
         refine ⟨hp, fun hF σt h => ⟨?_, trivial⟩⟩
         simp only [addrT, extendT, extT, nf_W, Tm.W_rop, evalR, eval_add, he hF, Tm.W_sh,
           h.get b, h.get ix])
      | cases hd
end

/-! ## One instruction -/

theorem bop_eq {op o : BitfieldOp} (h : (op == o) = true) : op = o := by
  revert h; cases op <;> cases o <;> decide

theorem flagT_agree {V : Nat → Word} {ρ : Env} {σ : ASide} {σt : Side} (h : Agree V ρ σ σt)
    {c : Lin} (hc : σ.carry = some c) :
    flagT σt slotC = some (σt.regs slotC) ∧ c.eval V = bool64 ((σt.regs slotC).B ρ) := by
  obtain ⟨hb, hv⟩ := h.2.1 c hc
  exact ⟨by simp [flagT, hb], hv⟩

theorem mulhu_order (ρ : Env) (n m : Tm) :
    (nf (.rop .mulhu (order n m).1 (order n m).2)).W ρ = mulhUU (n.W ρ) (m.W ρ) := by
  rw [nf_W]
  exact order_cases (P := fun x y => (Tm.rop .mulhu x y).W ρ = mulhUU (n.W ρ) (m.W ρ)) rfl
    (by simp only [Tm.W_rop, evalR]; exact evalR_comm' .mulhu rfl _ _)

theorem mulh_order (ρ : Env) (n m : Tm) :
    (nf (.rop .mulh (order n m).1 (order n m).2)).W ρ = mulhSS (n.W ρ) (m.W ρ) := by
  rw [nf_W]
  exact order_cases (P := fun x y => (Tm.rop .mulh x y).W ρ = mulhSS (n.W ρ) (m.W ρ)) rfl
    (by simp only [Tm.W_rop, evalR]; exact evalR_comm' .mulh rfl _ _)

/-- The step of an instruction that writes one register `rd` with `t` and goes on. -/
theorem go_set {V : Nat → Word} {ρ : Env} {σ : ASide} {σt : Side} {pc : Word}
    (h : Agree V ρ σ σt) {x : Lin} {t : Tm} (hx : x.eval V = t.W ρ) (rd : Arm64.Reg) :
    ∃ σt', Res.next { wr64 σt rd t with pc := some (pc + 4) } = .next σt' ∧ σt'.pc = some (pc + 4) ∧
      Agree V ρ (σ.set rd x) σt' :=
  ⟨_, rfl, rfl, (h.set hx rd).pc _⟩

section
variable (s0 : Arm64.State) {F : Array Atom} {B : Array Nat} (hw : wfTab F B = true)
  {R : List DRegion} (hR : RegionsOk R s0)
include hw hR

local notation "VV" => avals (eOf s0) (mOf s0) F
local notation "ρ0" => Rel.Gen.entryEnv (M := mach) s0

/-- The conclusion of `dStep_agree` for one instruction. -/
def StepOk (F : Array Atom) (pc : Word) (i : Arm64.Instr) (σ σ' : ASide) : Prop :=
  ∀ σt, Agree (avals (eOf s0) (mOf s0) F) (Rel.Gen.entryEnv (M := mach) s0) σ σt →
    ∃ σt', step1 tld pc i σt = .next σt' ∧ σt'.pc = some (pc + 4) ∧
      Agree (avals (eOf s0) (mOf s0) F) (Rel.Gen.entryEnv (M := mach) s0) σ' σt'

theorem dStep_addSubImm {ds ds' : DS} {pc : Word} {σ σ' : ASide} {op rd rn imm sh}
    (h : dStep ds R pc σ (.addSubImm .W64 op rd rn imm sh) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.addSubImm .W64 op rd rn imm sh) σ σ') := by
  simp only [dStep, Option.some.injEq] at h
  obtain ⟨hle, hag⟩ := dAddSub_spec (eOf s0) (mOf s0) hw (ρ := ρ0) ds σ op rd (σ.get rn)
    (.const (if sh then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64))
  rw [h] at hle hag
  exact ⟨hle, fun hF σt ht => ⟨_, rfl, rfl, (hag hF σt _ _ ht (ht.get rn) (by simp)).pc _⟩⟩

theorem dStep_addSubShift {ds ds' : DS} {pc : Word} {σ σ' : ASide} {op rd rn rm st amt}
    (h : dStep ds R pc σ (.addSubShift .W64 op rd rn rm st amt) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.addSubShift .W64 op rd rn rm st amt) σ σ') := by
  simp only [dStep, Option.some.injEq] at h
  obtain ⟨hl1, hs1⟩ := dShift_spec (eOf s0) (mOf s0) hw (ρ := ρ0) ds (σ.get rm) st amt
  generalize hs : dShift ds (σ.get rm) st amt = p at h hl1 hs1
  obtain ⟨ds1, y⟩ := p
  simp only at h
  obtain ⟨hle, hag⟩ := dAddSub_spec (eOf s0) (mOf s0) hw (ρ := ρ0) ds1 σ op rd (σ.get rn) y
  rw [h] at hle hag
  refine ⟨hl1.trans hle, fun hF σt ht => ⟨_, rfl, rfl, ?_⟩⟩
  have hy := hs1 (Within.of_le hle hF) (rd64 σt rm) (ht.get rm)
  exact (hag hF σt _ _ ht (ht.get rn) hy).pc _

theorem dStep_addSubCarry {ds ds' : DS} {pc : Word} {σ σ' : ASide} {op rd rn rm}
    (h : dStep ds R pc σ (.addSubCarry .W64 op rd rn rm) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.addSubCarry .W64 op rd rn rm) σ σ') := by
  simp only [dStep] at h
  split at h
  all_goals try (simp at h; done)
  all_goals (rename_i c hcop; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h)
  all_goals
    refine ⟨DSle.refl _, fun _ σt ht => ?_⟩
    obtain ⟨hf, hcv⟩ := flagT_agree ht (c := c) (by simp_all)
    refine ⟨_, by simp only [step1, hf]; rfl, rfl, ?_⟩
    apply Agree.pc
    simp only [carryRes]
    apply ht.set _ rd
    rw [carryT_W, ← ht.get rn, ← ht.get rm, eval_add, eval_add, hcv]
    simp [carryY, cinW, bool64, eval_sub, not_eq_m1]

theorem dStep_logicalImm {ds ds' : DS} {pc : Word} {σ σ' : ASide} {op rd rn mask}
    (h : dStep ds R pc σ (.logicalImm .W64 op rd rn mask) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.logicalImm .W64 op rd rn mask) σ σ') := by
  simp only [dStep, Option.some.injEq] at h
  obtain ⟨hle, hag⟩ := dLogic_spec (eOf s0) (mOf s0) hw (ρ := ρ0) ds σ op rd (σ.get rn) (.const mask)
  rw [h] at hle hag
  exact ⟨hle, fun hF σt ht => ⟨_, rfl, rfl, (hag hF σt _ _ ht (ht.get rn) (by simp)).pc _⟩⟩

theorem dStep_logicalShift {ds ds' : DS} {pc : Word} {σ σ' : ASide} {op rd rn rm st amt}
    (h : dStep ds R pc σ (.logicalShift .W64 op rd rn rm st amt) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.logicalShift .W64 op rd rn rm st amt) σ σ') := by
  simp only [dStep, Option.some.injEq] at h
  obtain ⟨hl1, hs1⟩ := dShift_spec (eOf s0) (mOf s0) hw (ρ := ρ0) ds (σ.get rm) st amt
  generalize hs : dShift ds (σ.get rm) st amt = p at h hl1 hs1
  obtain ⟨ds1, y⟩ := p
  simp only at h
  obtain ⟨hle, hag⟩ := dLogic_spec (eOf s0) (mOf s0) hw (ρ := ρ0) ds1 σ op rd (σ.get rn) y
  rw [h] at hle hag
  refine ⟨hl1.trans hle, fun hF σt ht => ⟨_, rfl, rfl, ?_⟩⟩
  have hy := hs1 (Within.of_le hle hF) (rd64 σt rm) (ht.get rm)
  exact (hag hF σt _ _ ht (ht.get rn) hy).pc _

theorem dStep_moveWide {ds ds' : DS} {pc : Word} {σ σ' : ASide} {w op rd imm hw'}
    (h : dStep ds R pc σ (.moveWide w op rd imm hw') = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.moveWide w op rd imm hw') σ σ') := by
  cases w <;> cases op <;> simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
  all_goals try (cases h; done)
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨DSle.refl _, fun _ σt ht => ⟨_, rfl, rfl, (ht.set (by simp [moveT, zx32T_W]) rd).pc _⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨DSle.refl _, fun _ σt ht => ⟨_, rfl, rfl, (ht.set (by simp [moveT, zx32T_W]) rd).pc _⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨DSle.refl _, fun _ σt ht => ⟨_, rfl, rfl, (ht.set (by simp [moveT]) rd).pc _⟩⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨DSle.refl _, fun _ σt ht => ⟨_, rfl, rfl, (ht.set (by simp [moveT]) rd).pc _⟩⟩
  · split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨DSle.refl _, fun _ σt ht => ⟨_, rfl, rfl, (ht.set ?_ rd).pc _⟩⟩
      have := ht.get rd
      rw [eval_isConst hc] at this
      simp only [moveT, nf_W, Tm.W_rop, evalR, Tm.W_lit, rdW, eval_const, ← this]
    · cases h

theorem dStep_extr {ds ds' : DS} {pc : Word} {σ σ' : ASide} {w rd rn rm lsb}
    (h : dStep ds R pc σ (.extr w rd rn rm lsb) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.extr w rd rn rm lsb) σ σ') := by
  cases w <;> simp only [dStep] at h
  · cases h
  split at h
  · rename_i h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨DSle.refl _, fun _ σt ht => ⟨_, by simp only [step1, extrT, h0, if_true]; rfl, rfl, ?_⟩⟩
    exact (ht.set (ht.get rm) rd).pc _
  · rename_i h0
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      obtain ⟨hp, hv⟩ := dSh_spec (eOf s0) (mOf s0) hw ds .rori (σ.get rn) (lsb % 64)
      generalize hs : dSh ds .rori (σ.get rn) (lsb % 64) = p at h hp hv
      obtain ⟨d, x⟩ := p
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst he
      refine ⟨hp, fun hF σt ht => ⟨_, by simp only [step1, extrT, h0, if_false, if_true]; rfl, rfl, ?_⟩⟩
      exact (ht.set (by rw [hv hF, W_nfSh, ht.get rn]) rd).pc _
    · rename_i he
      simp only [Option.some.injEq] at h
      obtain ⟨hp1, hv1⟩ := dSh_spec (eOf s0) (mOf s0) hw ds .srli (σ.get rm) (lsb % 64)
      generalize hs1 : dSh ds .srli (σ.get rm) (lsb % 64) = p1 at h hp1 hv1
      obtain ⟨d1, a⟩ := p1
      obtain ⟨hp2, hv2⟩ := dSh_spec (eOf s0) (mOf s0) hw d1 .slli (σ.get rn) (64 - lsb % 64)
      generalize hs2 : dSh d1 .slli (σ.get rn) (64 - lsb % 64) = p2 at h hp2 hv2
      obtain ⟨d2, b⟩ := p2
      obtain ⟨hp3, hv3⟩ := dRop_spec (eOf s0) (mOf s0) hw d2 .or a b
      generalize hs3 : dRop d2 .or a b = p3 at h hp3 hv3
      obtain ⟨d3, x⟩ := p3
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hp1.trans (hp2.trans hp3), fun hF σt ht => ⟨_, by simp only [step1, extrT, h0, he, if_false]; rfl, rfl, ?_⟩⟩
      have hF2 := Within.of_le hp3 hF
      have hF1 := Within.of_le hp2 hF2
      refine (ht.set ?_ rd).pc _
      simp only at hv3 ⊢
      rw [hv3 hF, hv1 hF1, hv2 hF2, nf_W, Tm.W_rop, W_nfSh, W_nfSh, ht.get rn, ht.get rm]

theorem dStep_dataProc3 {ds ds' : DS} {pc : Word} {σ σ' : ASide} {w op rd rn rm ra}
    (h : dStep ds R pc σ (.dataProc3 w op rd rn rm ra) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.dataProc3 w op rd rn rm ra) σ σ') := by
  cases w <;> simp only [dStep] at h
  · cases h
  have key : ∀ (o : ROp) (f : Lin → Lin) (t : Side → Tm),
      (∀ σt, Agree VV ρ0 σ σt → ∀ p : Lin, p.eval VV = evalR o ((σ.get rn).eval VV) ((σ.get rm).eval VV) →
        (f p).eval VV = (t σt).W ρ0) →
      (let (d, p) := dRop ds o (σ.get rn) (σ.get rm); (d, σ.set rd (f p))) = (ds', σ') →
      DSle ds ds' ∧ (Within ds' F B → ∀ σt, Agree VV ρ0 σ σt →
        Agree VV ρ0 σ' (wr64 σt rd (t σt))) := by
    intro o f t hft hh
    obtain ⟨hp, hv⟩ := dRop_spec (eOf s0) (mOf s0) hw ds o (σ.get rn) (σ.get rm)
    generalize hs : dRop ds o (σ.get rn) (σ.get rm) = q at hh hp hv
    obtain ⟨d, p⟩ := q
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact ⟨hp, fun hF σt ht => ht.set (hft σt ht p (hv hF)) rd⟩
  cases op
  all_goals try (simp at h; done)
  all_goals simp only [Option.some.injEq] at h
  · obtain ⟨hp, ha⟩ := key .mul (fun p => (σ.get ra).add p) (fun σt => dp3T σt .MADD rn rm ra)
      (fun σt ht p hp => by
        simp only [eval_add, hp, dp3T, nf_W, Tm.W_rop, evalR, ht.get rn, ht.get rm, ht.get ra]) h
    exact ⟨hp, fun hF σt ht => ⟨_, rfl, rfl, (ha hF σt ht).pc _⟩⟩
  · obtain ⟨hp, ha⟩ := key .mul (fun p => (σ.get ra).sub p) (fun σt => dp3T σt .MSUB rn rm ra)
      (fun σt ht p hp => by
        simp only [eval_sub, hp, dp3T, nf_W, Tm.W_rop, evalR, ht.get rn, ht.get rm, ht.get ra]) h
    exact ⟨hp, fun hF σt ht => ⟨_, rfl, rfl, (ha hF σt ht).pc _⟩⟩
  · obtain ⟨hp, ha⟩ := key .mulh (fun p => p) (fun σt => dp3T σt .SMULH rn rm ra)
      (fun σt ht p hp => by
        simp only [hp, dp3T, mulh_order, evalR, ht.get rn, ht.get rm]) h
    exact ⟨hp, fun hF σt ht => ⟨_, rfl, rfl, (ha hF σt ht).pc _⟩⟩
  · obtain ⟨hp, ha⟩ := key .mulhu (fun p => p) (fun σt => dp3T σt .UMULH rn rm ra)
      (fun σt ht p hp => by
        simp only [hp, dp3T, mulhu_order, evalR, ht.get rn, ht.get rm]) h
    exact ⟨hp, fun hF σt ht => ⟨_, rfl, rfl, (ha hF σt ht).pc _⟩⟩

theorem dStep_bitfield {ds ds' : DS} {pc : Word} {σ σ' : ASide} {w op rd rn immr imms}
    (h : dStep ds R pc σ (.bitfield w op rd rn immr imms) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.bitfield w op rd rn immr imms) σ σ') := by
  cases w <;> simp only [dStep] at h
  · cases h
  -- the general checker's term, when it has one, is the value the side here computes
  have fin : ∀ (t : Side → Tm) (x : Lin),
      (∀ σt, bitfieldT σt .W64 op rd rn immr imms = some (t σt)) →
      (∀ σt, Agree VV ρ0 σ σt → x.eval VV = (t σt).W ρ0) →
      ∀ σt, Agree VV ρ0 σ σt → ∃ σt', step1 tld pc (.bitfield .W64 op rd rn immr imms) σt = .next σt' ∧
        σt'.pc = some (pc + 4) ∧ Agree VV ρ0 (σ.set rd x) σt' := by
    intro t x ht hx σt ha
    refine ⟨_, by simp only [step1, ht σt]; rfl, rfl, ?_⟩
    exact (ha.set (hx σt ha) rd).pc _
  split at h
  · rename_i c1
    simp only [Option.some.injEq] at h
    obtain ⟨hp, hv⟩ := dSh_spec (eOf s0) (mOf s0) hw ds .srli (σ.get rn) (immr % 64)
    generalize hs : dSh ds .srli (σ.get rn) (immr % 64) = q at h hp hv
    obtain ⟨d, x⟩ := q; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hp, fun hF => fin (fun σt => nfSh .srli (rd64 σt rn) (immr % 64)) x
      (fun σt => by simp only [bitfieldT, bitfieldTerm, rdW, c1, if_true]) (fun σt ha => by
        rw [hv hF, W_nfSh, ha.get rn])⟩
  rename_i c1
  split at h
  · rename_i c2
    simp only [Option.some.injEq] at h
    obtain ⟨hp, hv⟩ := dSh_spec (eOf s0) (mOf s0) hw ds .srai (σ.get rn) (immr % 64)
    generalize hs : dSh ds .srai (σ.get rn) (immr % 64) = q at h hp hv
    obtain ⟨d, x⟩ := q; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hp, fun hF => fin (fun σt => nfSh .srai (rd64 σt rn) (immr % 64)) x
      (fun σt => by simp only [bitfieldT, bitfieldTerm, rdW, c1, c2, if_true, if_false, Bool.false_eq_true])
      (fun σt ha => by rw [hv hF, W_nfSh, ha.get rn])⟩
  rename_i c2
  split at h
  · rename_i c3
    simp only [Option.some.injEq] at h
    obtain ⟨hp, hv⟩ := dSh_spec (eOf s0) (mOf s0) hw ds .slli (σ.get rn) (64 - immr % 64)
    generalize hs : dSh ds .slli (σ.get rn) (64 - immr % 64) = q at h hp hv
    obtain ⟨d, x⟩ := q; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hp, fun hF => fin (fun σt => nfSh .slli (rd64 σt rn) (64 - immr % 64)) x
      (fun σt => by simp only [bitfieldT, bitfieldTerm, rdW, c1, c2, c3, if_true, if_false, Bool.false_eq_true])
      (fun σt ha => by rw [hv hF, W_nfSh, ha.get rn])⟩
  rename_i c3
  split at h
  · rename_i c4
    simp only [Option.some.injEq] at h
    obtain ⟨hp1, hv1⟩ := dSh_spec (eOf s0) (mOf s0) hw ds .srli (σ.get rn) (immr % 64)
    generalize hs1 : dSh ds .srli (σ.get rn) (immr % 64) = q1 at h hp1 hv1
    obtain ⟨d1, x1⟩ := q1
    obtain ⟨hp2, hv2⟩ := dRop_spec (eOf s0) (mOf s0) hw d1 .and x1
      (.const (BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1)))
    generalize hs2 : dRop d1 .and x1 (.const (BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1))) = q2 at h hp2 hv2
    obtain ⟨d2, x2⟩ := q2
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c4
    obtain ⟨c4a, c4b⟩ := c4
    have hop := bop_eq c4a
    subst hop
    refine ⟨hp1.trans hp2, fun hF => fin (fun σt => nf (.rop .and (nfSh .srli (rd64 σt rn) (immr % 64))
      (.lit (BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 64 - immr % 64 + 1) - 1))))) x2
      (fun σt => by
        simp only [bitfieldT, bitfieldTerm, rdW, c1, c2, c3, if_false, Bool.false_eq_true]
        rw [if_pos c4b])
      (fun σt ha => by
        rw [hv2 hF, hv1 (Within.of_le hp2 hF), eval_const, nf_W, Tm.W_rop, W_nfSh, Tm.W_lit, ha.get rn])⟩
  rename_i c4
  split at h
  · rename_i c5
    simp only [Option.some.injEq] at h
    obtain ⟨hp1, hv1⟩ := dRop_spec (eOf s0) (mOf s0) hw ds .and (σ.get rn)
      (.const (BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 64 + 1) - 1)))
    generalize hs1 : dRop ds .and (σ.get rn) (.const (BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 64 + 1) - 1))) = q1 at h hp1 hv1
    obtain ⟨d1, x1⟩ := q1
    obtain ⟨hp2, hv2⟩ := dSh_spec (eOf s0) (mOf s0) hw d1 .slli x1 (64 - immr % 64)
    generalize hs2 : dSh d1 .slli x1 (64 - immr % 64) = q2 at h hp2 hv2
    obtain ⟨d2, x2⟩ := q2
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have c5' : op = .UBFM := bop_eq c5
    subst c5'
    have c4' : ¬ (imms % 64 ≥ immr % 64) := fun hh => c4 (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨c5, hh⟩)
    refine ⟨hp1.trans hp2, fun hF => fin (fun σt => nfSh .slli (nf (.rop .and (rd64 σt rn)
      (.lit (BitVec.ofNat 64 (Nat.shiftLeft 1 (imms % 64 + 1) - 1))))) (64 - immr % 64)) x2
      (fun σt => by
        simp only [bitfieldT, bitfieldTerm, rdW, c1, c2, c3, if_false, Bool.false_eq_true]
        rw [if_neg c4'])
      (fun σt ha => by
        rw [hv2 hF, hv1 (Within.of_le hp2 hF), eval_const, W_nfSh, nf_W, Tm.W_rop, Tm.W_lit, ha.get rn])⟩
  · cases h

theorem dStep_condSelect {ds ds' : DS} {pc : Word} {σ σ' : ASide} {w op rd rn rm cond}
    (h : dStep ds R pc σ (.condSelect w op rd rn rm cond) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.condSelect w op rd rn rm cond) σ σ') := by
  cases w <;> cases op <;> simp only [dStep] at h
  all_goals try (cases h; done)
  cases hc : σ.carry with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    by_cases hnm : rn = rm
    · subst hnm
      simp only [if_true] at h
      cases cond
      all_goals try (simp at h; done)
      all_goals simp only [Option.some.injEq, Prod.mk.injEq] at h
      all_goals obtain ⟨rfl, rfl⟩ := h
      all_goals refine ⟨DSle.refl _, fun _ σt ht => ?_⟩
      all_goals obtain ⟨hf, hcv⟩ := flagT_agree ht hc
      · refine ⟨_, by simp only [step1, condT, hf]; rfl, rfl, (ht.set ?_ rd).pc _⟩
        rw [condSelT_W]; simp only [rdW]
        rw [← ht.get rn, eval_sub, eval_add, eval_const, hcv]
        cases (σt.regs slotC).B ρ0 <;> simp [bool64] <;> bv_omega
      · refine ⟨_, by simp only [step1, condT, hf, Option.map_some]; rfl, rfl, (ht.set ?_ rd).pc _⟩
        rw [condSelT_W]; simp only [rdW]
        rw [← ht.get rn, eval_add, hcv, B_nfNot]
        cases (σt.regs slotC).B ρ0 <;> simp [bool64]
    · simp [hnm] at h

theorem dStep_ldr {ds ds' : DS} {pc : Word} {σ σ' : ASide} {w sz signed rt addr}
    (h : dStep ds R pc σ (.ldr w sz signed rt addr) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.ldr w sz signed rt addr) σ σ') := by
  simp only [dStep] at h
  split at h
  · rename_i op ds1 ea nb hop had
    split at h
    · rename_i ds2 x hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hp1, ha1⟩ := dAddr_spec (eOf s0) (mOf s0) hw (ρ := ρ0) had
      obtain ⟨hp2, hv2⟩ := dLoad_spec s0 hw hR op ea σ.stores ds1 ds2 x hl
      refine ⟨hp1.trans hp2, fun hF σt ht => ?_⟩
      obtain ⟨hea, hnb⟩ := ha1 (Within.of_le hp2 hF) σt ht
      have hx : x.eval VV = (tld (ldOp sz signed) σt.mem (addrT σt addr).1).W ρ0 := by
        have e1 : ldOp sz signed = op := by
          revert hop
          cases w <;> cases sz <;> cases signed <;> simp only [ldOpOf] <;> intro h <;>
            first | (cases h; rfl) | cases h
        rw [hv2 hF, Tm.W_ld, e1, ← hea, ht.2.2]
      refine ⟨_, rfl, rfl, Agree.pc ?_ _⟩
      have hw' := ht.wb hnb
      revert hop
      cases w <;> cases sz <;> cases signed <;> simp only [ldOpOf] <;> intro h <;>
        first | (cases h; exact hw'.set hx rt) | cases h
    · cases h
  · cases h

theorem dStep_str {ds ds' : DS} {pc : Word} {σ σ' : ASide} {sz rt addr}
    (h : dStep ds R pc σ (.str sz rt addr) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.str sz rt addr) σ σ') := by
  have key : ∀ (ds1 : DS) (ea : Lin) (nb : Option (Arm64.Reg × Lin)),
      dAddr ds σ addr = some (ds1, ea, nb) →
      some (ds1, dWb { σ with stores := (ea, sz.bytes, σ.get rt) :: σ.stores } nb) = some (ds', σ') →
      DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.str sz rt addr) σ σ') := by
    intro ds1 ea nb had hh
    simp only [Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    obtain ⟨hp1, ha1⟩ := dAddr_spec (eOf s0) (mOf s0) hw (ρ := ρ0) had
    refine ⟨hp1, fun hF σt ht => ?_⟩
    obtain ⟨hea, hnb⟩ := ha1 hF σt ht
    refine ⟨_, rfl, rfl, Agree.pc ?_ _⟩
    apply Agree.wb _ hnb
    refine ⟨ht.1, ht.2.1, ?_⟩
    show Tm.M ρ0 (.st sz.bytes σt.mem (addrT σt addr).1 (rd64 σt rt)) = _
    rw [Tm.M_st, ht.2.2, ← hea, ← ht.get rt]; rfl
  simp only [dStep] at h
  split at h
  all_goals first
    | (split at h
       · rename_i ds1 ea nb had; exact key ds1 ea nb had h
       · cases h)
    | cases h

theorem dStep_ldp {ds ds' : DS} {pc : Word} {σ σ' : ASide} {w signed rt1 rt2 addr}
    (h : dStep ds R pc σ (.ldp w signed rt1 rt2 addr) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.ldp w signed rt1 rt2 addr) σ σ') := by
  cases w <;> cases signed <;> simp only [dStep] at h
  all_goals try (cases h; done)
  split at h
  · rename_i ds1 ea nb had
    split at h
    · rename_i ds2 x1 hl1
      split at h
      · rename_i ds3 x2 hl2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hp1, ha1⟩ := dAddr_spec (eOf s0) (mOf s0) hw (ρ := ρ0) had
        obtain ⟨hp2, hv2⟩ := dLoad_spec s0 hw hR .ld ea σ.stores ds1 ds2 x1 hl1
        obtain ⟨hp3, hv3⟩ := dLoad_spec s0 hw hR .ld (ea.add (.const 8)) σ.stores ds2 ds3 x2 hl2
        refine ⟨hp1.trans (hp2.trans hp3), fun hF σt ht => ?_⟩
        have hF2 := Within.of_le hp3 hF
        obtain ⟨hea, hnb⟩ := ha1 (Within.of_le hp2 hF2) σt ht
        refine ⟨_, rfl, rfl, Agree.pc ?_ _⟩
        have e1 : x1.eval VV = (tld .ld σt.mem (addrT σt addr).1).W ρ0 := by
          rw [hv2 hF2, Tm.W_ld, ← hea, ht.2.2]
        have e2 : x2.eval VV = (tld .ld σt.mem (nf (.rop .add (addrT σt addr).1 (.lit 8)))).W ρ0 := by
          rw [hv3 hF, Tm.W_ld, eval_add, eval_const, nf_W, Tm.W_rop, evalR, Tm.W_lit, ← hea, ht.2.2]
        exact ((ht.wb hnb).set e1 rt1).set e2 rt2
      · cases h
    · cases h
  · cases h

theorem dStep_stp {ds ds' : DS} {pc : Word} {σ σ' : ASide} {w rt1 rt2 addr}
    (h : dStep ds R pc σ (.stp w rt1 rt2 addr) = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc (.stp w rt1 rt2 addr) σ σ') := by
  cases w <;> simp only [dStep] at h
  · cases h
  split at h
  · rename_i ds1 ea nb had
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hp1, ha1⟩ := dAddr_spec (eOf s0) (mOf s0) hw (ρ := ρ0) had
    refine ⟨hp1, fun hF σt ht => ?_⟩
    obtain ⟨hea, hnb⟩ := ha1 hF σt ht
    refine ⟨_, rfl, rfl, Agree.pc ?_ _⟩
    show Agree _ _ _ (wb { σt with mem := (Tm.st (pairSz .W64 false).bytes
      (.st (pairSz .W64 false).bytes σt.mem (addrT σt addr).1 (rd64 σt rt1))
      (nf (.rop .add (addrT σt addr).1 (.lit (pairStep .W64 false)))) (rd64 σt rt2)) } (addrT σt addr).2)
    apply Agree.wb _ hnb
    refine ⟨ht.1, ht.2.1, ?_⟩
    show Tm.M ρ0 (.st (pairSz .W64 false).bytes
      (.st (pairSz .W64 false).bytes σt.mem (addrT σt addr).1 (rd64 σt rt1))
      (nf (.rop .add (addrT σt addr).1 (.lit (pairStep .W64 false)))) (rd64 σt rt2)) = _
    simp only [Tm.M_st]
    rw [ht.2.2, nf_W, Tm.W_rop, evalR, Tm.W_lit, ← hea, ← ht.get rt1, ← ht.get rt2]
    simp [memOf, eval_add, eval_const, pairSz, pairStep, MemWidth.bytes]
  · cases h

/-- An instruction other than a jump: the general checker's step gives a side that agrees with
    this one's. -/
theorem dStep_agree {ds ds' : DS} {pc : Word} {σ σ' : ASide} {i : Arm64.Instr}
    (h : dStep ds R pc σ i = some (ds', σ')) :
    DSle ds ds' ∧ (Within ds' F B → StepOk s0 F pc i σ σ') := by
  cases i with
  | nop =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨DSle.refl _, fun _ σt ht => ⟨_, rfl, rfl, ht.pc _⟩⟩
  | adr page rd off =>
    simp only [dStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨DSle.refl _, fun _ σt ht => go_set ht (by simp) rd⟩
  | addSubImm w op rd rn imm sh =>
    cases w
    · simp [dStep] at h
    · exact dStep_addSubImm s0 hw hR h
  | addSubShift w op rd rn rm st amt =>
    cases w
    · simp [dStep] at h
    · exact dStep_addSubShift s0 hw hR h
  | addSubCarry w op rd rn rm =>
    cases w
    · simp [dStep] at h
    · exact dStep_addSubCarry s0 hw hR h
  | logicalImm w op rd rn mask =>
    cases w
    · simp [dStep] at h
    · exact dStep_logicalImm s0 hw hR h
  | logicalShift w op rd rn rm st amt =>
    cases w
    · simp [dStep] at h
    · exact dStep_logicalShift s0 hw hR h
  | moveWide => exact dStep_moveWide s0 hw hR h
  | bitfield => exact dStep_bitfield s0 hw hR h
  | extr => exact dStep_extr s0 hw hR h
  | condSelect => exact dStep_condSelect s0 hw hR h
  | dataProc3 => exact dStep_dataProc3 s0 hw hR h
  | ldr => exact dStep_ldr s0 hw hR h
  | str => exact dStep_str s0 hw hR h
  | ldp => exact dStep_ldp s0 hw hR h
  | stp => exact dStep_stp s0 hw hR h
  | _ => simp [dStep] at h

end

end NoCompiler.A64.Rel.Dag
