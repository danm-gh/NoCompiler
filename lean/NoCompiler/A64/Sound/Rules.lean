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

theorem exec_cbz (nz : Bool) (rt : Arm64.Reg) (off : BitVec 64) (s : Arm64.State) :
    exec (.cbz .W64 nz rt off) s =
      if (if nz then (s.readReg64 rt == 0#64) != true else s.readReg64 rt == 0#64) then
        s.setPC (s.pc + off) else s.advancePC := by
  simp [A64.exec, execInstWithSvc, State.readReg]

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
      exact ⟨(h1.setPState _ (fl := some ⟨subOp op, a, b⟩) ⟨x, y, ha, hb, rfl⟩).advancePC, rfl⟩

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

end NoCompiler.A64
