import NoCompiler.A64.Sound.Values

/-
Lemma 2 for AArch64: each rule of the profile describes what its instruction does. From a state
the point's type describes, the instruction is allowed by the permission, does not fault, and
lands at one of the rule's successors with the successor's type describing the new state
(under a valuation that differs only at the rule's fresh variable).
-/
namespace NoCompiler.A64
open NoCompiler.Typed Arm64

/-! ### The evaluator on the profile's instructions -/

theorem exec_movz (rd : Arm64.Reg) (imm : BitVec 16) (hw : Nat) (s : Arm64.State) :
    exec (.moveWide .W64 .MOVZ rd imm hw) s = (s.writeReg64 rd ((imm.zeroExtend 64) <<< hw)).advancePC := by
  simp [A64.exec, execInstWithSvc, State.writeReg]

theorem exec_mov (rd rm : Arm64.Reg) (amt : Nat) (s : Arm64.State) :
    exec (.logicalShift .W64 .ORR rd .xzr rm .LSL amt) s =
      (s.writeReg64 rd (s.readReg64 rm <<< (amt % 64))).advancePC := by
  simp [A64.exec, execInstWithSvc, State.writeReg, State.readReg, evalLogical, shiftVal, shift64,
    readReg64_xzr]

/-- A data-processing instruction writes its register, sets the flags if it says so, and goes
    on (the shape `dpDest` promises). -/
theorem dp_exec {i : Arm64.Instr} {rd : Arm64.Reg} {fl : Bool} (h : dpDest i = some (rd, fl))
    (s : Arm64.State) : ∃ v ps, exec i s =
      (if fl then (s.writeReg64 rd v).setPState ps else s.writeReg64 rd v).advancePC := by
  cases i <;> simp only [dpDest, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp only [A64.exec, execInstWithSvc]
  all_goals try exact ⟨_, default, rfl⟩
  case addSubImm w op _ _ _ _ =>
    cases op <;> cases w <;> first | exact ⟨_, default, rfl⟩ | exact ⟨_, _, rfl⟩
  case logicalImm w op _ _ _ =>
    cases op <;> cases w <;> first | exact ⟨_, default, rfl⟩ | exact ⟨_, _, rfl⟩
  case logicalShift w op _ _ _ _ _ =>
    cases op <;> cases w <;> first | exact ⟨_, default, rfl⟩ | exact ⟨_, _, rfl⟩
  case addSubShift w op _ _ _ _ _ =>
    cases op <;> cases w <;> first | exact ⟨_, default, rfl⟩ | exact ⟨_, _, rfl⟩
  case addSubExt w op _ _ _ _ _ =>
    cases op <;> cases w <;> first | exact ⟨_, default, rfl⟩ | exact ⟨_, _, rfl⟩
  case addSubCarry w op _ _ _ =>
    cases op <;> cases w <;> first | exact ⟨_, default, rfl⟩ | exact ⟨_, _, rfl⟩

/-- A conditional compare sets the flags (or not) and goes on. -/
theorem condCompare_exec {i : Arm64.Instr}
    (h : (∃ w sub rn rm nzcv c, i = .condCompareReg w sub rn rm nzcv c) ∨
      (∃ w sub rn imm nzcv c, i = .condCompareImm w sub rn imm nzcv c)) (s : Arm64.State) :
    ∃ ps : Option PState, exec i s =
      (match ps with | some p => s.setPState p | none => s).advancePC := by
  rcases h with ⟨w, sub, rn, rm, nzcv, c, rfl⟩ | ⟨w, sub, rn, imm, nzcv, c, rfl⟩ <;>
    simp only [A64.exec, execInstWithSvc, execCondCompare] <;> split <;>
    first | exact ⟨none, rfl⟩ | exact ⟨some _, rfl⟩ |
      (cases w <;> cases sub <;> exact ⟨some _, rfl⟩)

/-- An add or subtract of `x` and `y`: the result, the flags if it sets them, the next pc. -/
def addSubState (op : AddSubOp) (rd : Arm64.Reg) (x y : Word) (s : Arm64.State) : Arm64.State :=
  let r := evalAddSub .W64 op x y
  (match r.2 with
   | some ps => (s.writeReg64 rd r.1).setPState ps
   | none => s.writeReg64 rd r.1).advancePC

theorem exec_addSubShift (op : AddSubOp) (rd rn rm : Arm64.Reg) (amt : Nat) (s : Arm64.State) :
    exec (.addSubShift .W64 op rd rn rm .LSL amt) s =
      addSubState op rd (s.readReg64 rn) (s.readReg64 rm <<< (amt % 64)) s := by
  simp only [A64.exec, execInstWithSvc, execAddSubShift, State.writeReg, State.readReg, shiftVal,
    shift64, addSubState]
  rfl

theorem exec_addSubImm (op : AddSubOp) (rd rn : Arm64.Reg) (imm : BitVec 12) (sh : Bool)
    (s : Arm64.State) :
    exec (.addSubImm .W64 op rd rn imm sh) s =
      addSubState op rd (s.readReg64 rn)
        (if sh then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64) s := by
  simp only [A64.exec, execInstWithSvc, execAddSubImm, State.writeReg, State.readReg, addSubState]
  rfl

theorem exec_cbz (w : RegWidth) (nz : Bool) (rt : Arm64.Reg) (off : BitVec 64) (s : Arm64.State) :
    exec (.cbz w nz rt off) s =
      if (if nz then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) then
        s.setPC (s.pc + off) else s.advancePC := by
  simp [A64.exec, execInstWithSvc]

theorem exec_bCond (c : CondCode) (off : BitVec 64) (s : Arm64.State) :
    exec (.bCond c off) s = if ConditionHolds c s.pstate then s.setPC (s.pc + off) else s.advancePC := by
  simp [A64.exec, execInstWithSvc]

theorem exec_b (off : BitVec 64) (s : Arm64.State) : exec (.b off) s = s.setPC (s.pc + off) := by
  simp [A64.exec, execInstWithSvc]

theorem exec_ret (rn : Arm64.Reg) (s : Arm64.State) : exec (.ret rn) s = s.setPC (s.readReg64 rn) := by
  simp [A64.exec, execInstWithSvc]

theorem exec_ldr (rt : Arm64.Reg) (addr : AddrMode) (s : Arm64.State) :
    exec (.ldr .W64 .X64 false rt addr) s = execLdr .W64 .X64 false rt addr s := by
  simp [A64.exec, execInstWithSvc]

/-! ### Landing at a successor -/

/-- The state after the instruction is at one of the successors, described by its type. -/
def Lands (f : Fn) (E : Env) (s' : Arm64.State) (ι : Val) (outs : List (Nat × Ty)) : Prop :=
  ∃ p ∈ outs, s'.pc = f.pcOf p.1 ∧ ∃ ι', Holds f E p.2 s' ι' ∧ ∀ x < f.fresh, ι' x = ι x

theorem lands_next {f : Fn} {E : Env} {k : Nat} {S' : Ty} {s s' : Arm64.State} {ι ι' : Val}
    (hpc : s.pc = f.pcOf k) (hpc' : s'.pc = s.pc + 4#64) (h : Holds f E S' s' ι')
    (hι : ∀ x < f.fresh, ι' x = ι x) : Lands f E s' ι [(k + 1, S')] :=
  ⟨_, List.mem_singleton_self _, by rw [hpc', hpc, pcOf_succ], ι', h, hι⟩

/-! ### The context a rule is used in -/

/-- What every rule may assume besides the point's invariant: the capabilities are valid and
    their bytes allowed by the permission and mapped readable. -/
structure RuleCtx (f : Fn) (E : Env) (P : Perm) (s : Arm64.State) (ι : Val) : Prop where
  struct : f.structOk = true
  caps : E.CapsOk f
  perm : ∀ c ∈ f.caps, ∀ x, c.cap.fp ι E.F x → P.readable x
  mapped : ∀ x, P.readable x → s.mem.canRead x 1 = true
  permW : ∀ c ∈ f.caps, c.cap.exclusive = true → ∀ x, c.cap.fp ι E.F x → P.writable x
  mappedW : ∀ x, P.writable x → s.mem.canWrite x 1 = true
  /-- The entry sp's variable is the entry sp. -/
  spv : ∀ x, f.spVar = some x → ι x = ((reg E.s0 Reg.sp).toNat : Int)
  /-- The variable of each saved vector register is its entry low half. -/
  vv : ∀ p ∈ f.vVar, ι p.2 = (((E.s0.vregs.read (BitVec.ofNat 5 p.1)).truncate 64).toNat : Int)
  spBound : f.sig.stack ≤ (reg E.s0 Reg.sp).toNat
  /-- The stack below the entry sp may be written (`Spec.perm`). -/
  stackW : ∀ x, (Spec.stackRegion E.s0 f.sig.stack).mem x → P.writable x
  /-- No capability reaches into the stack (`Sig.Pre`). -/
  capsStack : ∀ c ∈ f.caps, ∀ x, c.cap.fp ι E.F x → ¬ (Spec.stackRegion E.s0 f.sig.stack).mem x
  /-- The rule's permission is the run's. -/
  hP0 : ∀ x, P.writable x → E.P0.writable x
  /-- The run's permission is inside the rule's (the own capabilities are stated in it). -/
  hP : ∀ x, (E.P0.readable x → P.readable x) ∧ (E.P0.writable x → P.writable x)

theorem RuleCtx.sigOk {f : Fn} {E : Env} {P : Perm} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) : f.sigOk = true := (structOk_spec C.struct).1

theorem RuleCtx.protLt {f : Fn} {E : Env} {P : Perm} {s : Arm64.State} {ι : Val}
    (C : RuleCtx f E P s ι) : ∀ y ∈ f.protectedVars, y < f.fresh := (structOk_spec C.struct).2.2.2.1

theorem RuleCtx.fresh {f : Fn} {E : Env} {P : Perm} {s : Arm64.State} {ι : Val} {S : Ty}
    (C : RuleCtx f E P s ι) (h : Holds f E S s ι) (v : Int) :
    Holds f E S s (setVal ι (f.freshAt S) v) :=
  h.fresh (by unfold Fn.freshAt; omega) (by unfold Fn.freshAt; omega) C.protLt v

theorem setVal_low {f : Fn} {S : Ty} (ι : Val) (v : Int) :
    ∀ x < f.fresh, setVal ι (f.freshAt S) v x = ι x := by
  intro x hx
  have : x ≠ f.freshAt S := by unfold Fn.freshAt; omega
  simp [setVal, this]

/-! ### Add and subtract -/

theorem addSubState_eq (op : AddSubOp) (rd : Arm64.Reg) (x y : Word) (s : Arm64.State) :
    addSubState op rd x y s =
      let r := AddWithCarry64 x (if subOp op then ~~~y else y) (subOp op)
      (if flagOp op then (s.writeReg64 rd r.1).setPState r.2 else s.writeReg64 rd r.1).advancePC := by
  cases op <;> rfl

theorem addSubState_sound {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {op : AddSubOp} {rd : Arm64.Reg} {x y : Word} {a b : IExpr}
    (ha : HasInt ι x a) (hb : HasInt ι y b) (hw : addSubTy S op rd a b = some S') :
    Holds f E S' (addSubState op rd x y s) ι ∧ (addSubState op rd x y s).pc = s.pc + 4#64 := by
  unfold addSubTy at hw
  cases hw' : A64.write S rd (if subOp op then a.sub b else a.add b) with
  | none => rw [hw'] at hw; cases hw
  | some S1 =>
    rw [hw', Option.map_some] at hw; cases hw
    have h1 := h.write hw' (hasInt_awc (sub := subOp op) ha hb)
    rw [addSubState_eq]
    cases hf : flagOp op
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h1.advancePC, rfl⟩
    · simp only [hf, ↓reduceIte]
      exact ⟨(h1.setPState _ (fl := some { sub := subOp op, a := a, b := b }) ⟨x, y, ha, hb, by simp [flagsOf, State.setPState]⟩).advancePC, rfl⟩

theorem addSubAny_sound {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {op : AddSubOp} {rd : Arm64.Reg} {x y : Word} {z : Var}
    (hz : ι z = (AddWithCarry64 x (if subOp op then ~~~y else y) (subOp op)).1.toNat)
    (hw : addSubAny S op rd z = some S') :
    Holds f E S' (addSubState op rd x y s) ι ∧ (addSubState op rd x y s).pc = s.pc + 4#64 := by
  unfold addSubAny at hw
  cases hw' : A64.writeAny S rd z with
  | none => rw [hw'] at hw; cases hw
  | some S1 =>
    rw [hw', Option.map_some] at hw; cases hw
    have h1 := h.writeAny hw' hz
    rw [addSubState_eq]
    cases hf : flagOp op
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h1.advancePC, rfl⟩
    · simp only [hf, ↓reduceIte]
      exact ⟨(h1.setPState _ (fl := none) trivial).advancePC, rfl⟩

theorem addSubState_status (op : AddSubOp) (rd : Arm64.Reg) (x y : Word) (s : Arm64.State) :
    (addSubState op rd x y s).status = s.status := by
  rw [addSubState_eq]
  cases flagOp op <;> cases rd <;> simp [State.advancePC, State.setPState, State.writeReg64]

/-! ### 32-bit forms -/

/-- A 32-bit add or subtract of the low words of `x` and `y`: the zero-extended result, the
    flags at 32 bits if it sets them, the next pc. -/
def addSubState32 (op : AddSubOp) (rd : Arm64.Reg) (x y : Word) (s : Arm64.State) : Arm64.State :=
  let r := AddWithCarry32 (x.setWidth 32) (if subOp op then ~~~(y.setWidth 32) else y.setWidth 32)
    (subOp op)
  (if flagOp op then (s.writeReg64 rd (r.1.setWidth 64)).setPState r.2
   else s.writeReg64 rd (r.1.setWidth 64)).advancePC

theorem exec_addSubShift32 (op : AddSubOp) (rd rn rm : Arm64.Reg) (amt : Nat) (hamt : amt < 32)
    (s : Arm64.State) :
    exec (.addSubShift .W32 op rd rn rm .LSL amt) s =
      addSubState32 op rd (s.readReg64 rn) (s.readReg64 rm <<< amt) s := by
  have hs : ∀ v : Word, (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 v <<< (amt % 32)))) =
      (v <<< amt).setWidth 32 := by
    intro v; rw [Nat.mod_eq_of_lt hamt]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  cases op <;> simp [A64.exec, execInstWithSvc, execAddSubShift, addSubState32, subOp, flagOp,
    State.readReg, State.readReg32, State.writeReg, evalAddSub, shiftVal, shift32, hs]

theorem exec_addSubImm32 (op : AddSubOp) (rd rn : Arm64.Reg) (imm : BitVec 12) (sh : Bool)
    (s : Arm64.State) :
    exec (.addSubImm .W32 op rd rn imm sh) s =
      addSubState32 op rd (s.readReg64 rn)
        (if sh then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64) s := by
  cases op <;> cases sh <;> simp [A64.exec, execInstWithSvc, execAddSubImm, addSubState32, subOp,
    flagOp, State.readReg, State.readReg32, State.writeReg, evalAddSub]

theorem exec_mov32 (rd rm : Arm64.Reg) (amt : Nat) (hamt : amt < 32) (s : Arm64.State) :
    exec (.logicalShift .W32 .ORR rd .xzr rm .LSL amt) s =
      (s.writeReg64 rd (((s.readReg64 rm).setWidth 32 <<< amt).setWidth 64)).advancePC := by
  simp [A64.exec, execInstWithSvc, execLogicalShift, State.writeReg, State.readReg, State.readReg32,
    evalLogical, shiftVal, shift32, readReg64_xzr, Nat.mod_eq_of_lt hamt]

theorem addSubState32_status (op : AddSubOp) (rd : Arm64.Reg) (x y : Word) (s : Arm64.State) :
    (addSubState32 op rd x y s).status = s.status := by
  unfold addSubState32
  cases flagOp op <;> cases rd <;> simp [State.advancePC, State.setPState, State.writeReg64]

theorem addSubState32_pc (op : AddSubOp) (rd : Arm64.Reg) (x y : Word) (s : Arm64.State) :
    (addSubState32 op rd x y s).pc = s.pc + 4#64 := by
  unfold addSubState32
  cases flagOp op <;> cases rd <;> simp [State.advancePC, State.setPState, State.writeReg64]

/-- Writing a 32-bit result as `write32` says. -/
theorem Holds.write32 {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {rd : Arm64.Reg} {x : Var} {e : IExpr} (hw : write32 S rd x e = some S')
    {v : Word} (hv : ι x = v.toNat) (hlt : (v.toNat : Int) < 2 ^ 32)
    (hc : (e.eval ι - v.toNat) % 2 ^ 32 = 0) : Holds f E S' (s.writeReg64 rd v) ι := by
  unfold A64.write32 at hw
  cases hw' : A64.write S rd (.var x) with
  | none => rw [hw'] at hw; cases hw
  | some S1 =>
    rw [hw', Option.map_some] at hw; cases hw
    refine (h.write hw' (by simp [HasInt, hv])).addFacts ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp [Constr.holds, Constr.eval, Constr.lt, hv, IExpr.eval, IExpr.var, IExpr.lit, IExpr.add,
        IExpr.sub, IExpr.smul] at hc ⊢ <;> omega

theorem addSubState32_sound {f : Fn} {E : Env} {S S' : Ty} {s : Arm64.State} {ι : Val}
    (h : Holds f E S s ι) {op : AddSubOp} {rd : Arm64.Reg} {x y : Word} {a b : IExpr} {z : Var}
    (ha : HasInt ι x a) (hb : HasInt ι y b)
    (hz : ι z = ((AddWithCarry32 (x.setWidth 32) (if subOp op then ~~~(y.setWidth 32) else y.setWidth 32)
      (subOp op)).1.setWidth 64).toNat)
    (hw : addSubTy32 S op rd z a b = some S') :
    Holds f E S' (addSubState32 op rd x y s) ι := by
  unfold addSubTy32 at hw
  cases hw' : write32 S rd z (if subOp op then a.sub b else a.add b) with
  | none => rw [hw'] at hw; cases hw
  | some S1 =>
    rw [hw', Option.map_some] at hw; cases hw
    obtain ⟨hlt, hc⟩ := awc32_toNat (sub := subOp op) ha hb
    have hn : ((AddWithCarry32 (x.setWidth 32) (if subOp op then ~~~(y.setWidth 32) else y.setWidth 32)
        (subOp op)).1.setWidth 64).toNat =
        (AddWithCarry32 (x.setWidth 32) (if subOp op then ~~~(y.setWidth 32) else y.setWidth 32)
        (subOp op)).1.toNat := by
      rw [BitVec.toNat_setWidth]; apply Nat.mod_eq_of_lt
      exact Nat.lt_trans (BitVec.isLt _) (by decide)
    have h1 := h.write32 hw' hz (by rw [hn]; exact hlt) (by rw [hn]; exact hc)
    unfold addSubState32
    cases hf : flagOp op
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact h1.advancePC
    · simp only [↓reduceIte]
      exact (h1.setPState _ (fl := some { sub := subOp op, a := a, b := b, w32 := true })
        ⟨x, y, ha, hb, by simp [flagsOf, State.setPState]⟩).advancePC

end NoCompiler.A64
