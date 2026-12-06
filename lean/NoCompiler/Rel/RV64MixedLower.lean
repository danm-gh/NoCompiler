import NoCompiler.Rel.RV64Mixed
import NoCompiler.RV64.Lower

/-!
The mixed-width RV64 lowering (`RV64MixedLower.isa : Shared.IsaLowering 64`) for
`Rel/RV64Mixed`: compressed and ordinary integer instructions, and the floating-point loads,
stores and register moves.

* State: `RV64Mixed.State`. The micro-operation view is the fixed-width view
  (`RV64.Lower.view`) of the integer state, with the floating-point registers in `aux`.
* Integer instructions other than `jal`/`jalr`/branches: the fixed-width lowering
  (`RV64.Lower.lower`), then one `setPc` that moves the fall-through from `pc + 4` to
  `pc + len`.
* `jal`/`jalr`/branches: lowered here, with the link `pc + len` and IALIGN 16
  (`RV64Mixed.execInteger`).
* Floating-point loads and stores go through the lowering's temporary (`none`); the register
  transfers are opaque operations on `aux`.
-/
/-! ### Integer instructions, at the fixed-width state -/

namespace NoCompiler.RV64.Lower.Mixed

open NoCompiler.Shared

/-- `t` is a multiple of 2. -/
def aligned2 (t : VExp 64 Reg) : CExp 64 Reg := .eq (.bin .and t (.lit 1)) (.lit 0)

/-- The fall-through `pc + len`. -/
def nextW (w : Rel.RV64Mixed.Width) : Op := .setPc (.bin .add .pc (.lit w.bytes))

/-- Move the fixed-width fall-through `pc + 4` to `pc + len`. -/
def fixPc (w : Rel.RV64Mixed.Width) : Op := .setPc (.bin .add .pc (.lit (w.bytes - 4)))

def lowerInt (w : Rel.RV64Mixed.Width) : Instr → List Op
  | .jal rd off =>
    let t : VExp 64 Reg := .bin .add .pc (.lit (off.signExtend 64))
    [.guard (aligned2 t)] ++ write rd (.bin .add .pc (.lit w.bytes)) ++ [.setPc t]
  | .jalr rd rs1 off =>
    -- the target `(rs1 + off) & ~1` is always 2-byte aligned, so there is no guard
    [.setReg none (.bin .and (eaExp rs1 off) (.lit (~~~1)))] ++
      write rd (.bin .add .pc (.lit w.bytes)) ++ [.setPc (.reg none), .setReg none (.lit 0)]
  | .branch op rs1 rs2 off =>
    let t : VExp 64 Reg := .bin .add .pc (.lit (off.signExtend 64))
    [.ite (brCond op (readReg rs1) (readReg rs2)) [.guard (aligned2 t), .setPc t] [nextW w]]
  | i => (lower i).getD [] ++ [fixPc w]

/-- The outcome the integer lowering must have: the mixed integer step, viewed. -/
def outM (w : Rel.RV64Mixed.Width) (i : Instr) (s : State) : Out 64 Reg Aux :=
  match i with
  | .ecall => .trap (view s)
  | i => (Rel.RV64Mixed.execInteger w i s).elim .fault (fun s' => .ok (view s'))

theorem and1_eq_zero (t : Word) : (t &&& 1#64 = 0#64) ↔ aligned t 2 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at this
    rw [show (1 % 2 ^ 64 : Nat) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (1 % 2 ^ 64 : Nat) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact h

theorem aligned_and_not1 (x : Word) : aligned (x &&& ~~~1#64) 2 := by
  rw [← and1_eq_zero, BitVec.and_assoc, show (~~~1#64 &&& 1#64) = 0#64 by decide, BitVec.and_zero]

theorem aligned2_eval (e : VExp 64 Reg) (m : MState 64 Reg Aux) :
    (aligned2 e).eval m = decide (aligned (e.eval m) 2) := by
  simp only [aligned2, CExp.eval, VExp.eval, BinOp.eval]
  by_cases h : aligned (e.eval m) 2
  · rw [decide_eq_true h]; exact beq_iff_eq.mpr ((and1_eq_zero _).mpr h)
  · rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr fun h' => h ((and1_eq_zero _).mp h')

theorem run_guard2_ok (e : VExp 64 Reg) (m : MState 64 Reg Aux) (ops : List Op)
    (h : aligned (e.eval m) 2) : MOp.run sem (.guard (aligned2 e) :: ops) m = MOp.run sem ops m := by
  apply run_ok_nil
  rw [step_guard, aligned2_eval, decide_eq_true h]; rfl

theorem run_guard2_fault (e : VExp 64 Reg) (m : MState 64 Reg Aux) (ops : List Op)
    (h : ¬ aligned (e.eval m) 2) : MOp.run sem (.guard (aligned2 e) :: ops) m = (.fault, []) := by
  apply run_fault
  rw [step_guard, aligned2_eval, decide_eq_false h]; rfl

/-- A fixed-width instruction other than a jump or branch falls through to `pc + 4`. -/
theorem exec_pc {i : Instr} {s t : State} (h : exec i s = some t)
    (hj : ∀ rd off, i ≠ .jal rd off) (hr : ∀ rd rs1 off, i ≠ .jalr rd rs1 off)
    (hb : ∀ op rs1 rs2 off, i ≠ .branch op rs1 rs2 off) : t.pc = s.pc + 4 := by
  cases i <;> simp only [exec, Option.some.injEq, reduceCtorEq] at h
  case jal => exact absurd rfl (hj _ _)
  case jalr => exact absurd rfl (hr _ _ _)
  case branch => exact absurd rfl (hb _ _ _ _)
  all_goals first
    | (subst h; rfl)
    | (split at h <;> first | (cases h; rfl) | cases h)

theorem fall_through (w : Rel.RV64Mixed.Width) (t : State) (p : Word) (h : t.pc = p + 4) :
    MOp.run sem [fixPc w] (view t) = (.ok (view (t.setPc (p + w.bytes))), []) := by
  have e : t.pc + (w.bytes - 4) = p + w.bytes := by rw [h]; bv_omega
  simp only [fixPc, MOp.run_cons, MOp.exec1, MOp.step, VExp.eval, BinOp.eval, view_pc, e, seqR,
    MOp.run_nil, List.append_nil]
  rfl

/-- A fixed-width lowering followed by the fall-through fix. -/
theorem run_fixed (w : Rel.RV64Mixed.Width) (i : Instr) (s : State)
    (hj : ∀ rd off, i ≠ .jal rd off) (hr : ∀ rd rs1 off, i ≠ .jalr rd rs1 off)
    (hb : ∀ op rs1 rs2 off, i ≠ .branch op rs1 rs2 off)
    (hx : Rel.RV64Mixed.execInteger w i s = (exec i s).map (·.setPc (s.pc + w.bytes))) :
    MOp.run sem ((lower i).getD [] ++ [fixPc w]) (view s) = (outM w i s, evs i s) := by
  obtain ⟨ops, hl⟩ : ∃ ops, lower i = some ops := by cases i <;> simp [lower]
  rw [hl, Option.getD_some, MOp.run_append, lower_run i ops s hl]
  by_cases he : i = .ecall
  · subst he; simp [outcome, outM, seqR]
  · cases hs : exec i s with
    | none =>
      have ho : outcome i s = .fault := outcome_none hs he
      have hm : outM w i s = .fault := by
        cases i <;> simp_all [outM]
      rw [ho, hm]; rfl
    | some t =>
      rw [outcome_some hs]
      have hm : outM w i s = .ok (view (t.setPc (s.pc + w.bytes))) := by
        cases i <;> simp_all [outM]
      simp only [seqR, fall_through w t s.pc (exec_pc hs hj hr hb), hm, List.append_nil]

set_option maxHeartbeats 1000000 in
theorem lowerInt_run (w : Rel.RV64Mixed.Width) (i : Instr) (s : State) :
    MOp.run sem (lowerInt w i) (view s) = (outM w i s, evs i s) := by
  cases i
  case jal rd off =>
    have hx : Rel.RV64Mixed.execInteger w (.jal rd off) s =
        if aligned (s.pc + off.signExtend 64) 2 then
          some ((s.setReg rd (s.pc + w.bytes)).setPc (s.pc + off.signExtend 64)) else none := rfl
    simp only [lowerInt, List.cons_append, List.nil_append, evs]
    by_cases ha : aligned (s.pc + off.signExtend 64) 2
    · rw [run_guard2_ok (.bin .add .pc (.lit (off.signExtend 64))) (view s) _ ha]
      have hm : outM w (.jal rd off) s =
          .ok (view ((s.setReg rd (s.pc + w.bytes)).setPc (s.pc + off.signExtend 64))) := by
        simp only [outM, hx, ite_pos ha]; rfl
      rw [hm]
      by_cases h0 : rd = 0
      · subst h0
        simp only [write, ite_true, List.nil_append]
        rw [run_ok_nil (step_setPc _ _), MOp.run_nil, setReg_zero]
        rfl
      · simp only [write, h0, ite_false, List.singleton_append]
        rw [run_ok_nil (step_setReg _ _ _), view_setReg s rd _ h0, run_ok_nil (step_setPc _ _),
          MOp.run_nil]
        simp only [VExp.eval, BinOp.eval, view_pc, State.setReg_pc]
        rfl
    · rw [run_guard2_fault (.bin .add .pc (.lit (off.signExtend 64))) (view s) _ ha]
      simp only [outM, hx, ite_neg ha]; rfl
  case jalr rd rs1 off =>
    let t := (s.reg rs1 + off.signExtend 64) &&& ~~~1#64
    have hm : outM w (.jalr rd rs1 off) s = .ok (view ((s.setReg rd (s.pc + w.bytes)).setPc t)) := by
      have hx : Rel.RV64Mixed.execInteger w (.jalr rd rs1 off) s =
          if aligned t 2 then some ((s.setReg rd (s.pc + w.bytes)).setPc t) else none := rfl
      simp only [outM]; rw [hx, ite_pos (aligned_and_not1 _)]; rfl
    rw [hm]
    simp only [lowerInt, List.cons_append, List.nil_append, evs]
    rw [run_ok_nil (step_setReg _ _ _)]
    have ht : (VExp.bin .and (eaExp rs1 off) (.lit (~~~1)) : VExp 64 Reg).eval (view s) = t := rfl
    rw [ht]
    by_cases h0 : rd = 0
    · subst h0
      simp only [write, ite_true, List.nil_append]
      rw [run_ok_nil (step_setPc _ _), run_ok_nil (step_setReg _ _ _), MOp.run_nil, setReg_zero]
      have hreg : ((view s).setReg none t).reg none = t := by simp [MState.setReg]
      simp only [VExp.eval, hreg]
      rw [← view_jump]
    · simp only [write, h0, ite_false, List.singleton_append]
      rw [run_ok_nil (step_setReg _ _ _)]
      have hpc : ((view s).setReg none t).pc = s.pc := rfl
      simp only [VExp.eval, BinOp.eval, hpc]
      rw [MState_setReg_comm _ _ _ _ _ (by simp), view_setReg s rd _ h0, run_ok_nil (step_setPc _ _),
        run_ok_nil (step_setReg _ _ _), MOp.run_nil]
      have hreg2 : ((view (s.setReg rd (s.pc + w.bytes))).setReg none t).reg none = t := by
        simp [MState.setReg]
      simp only [VExp.eval, hreg2]
      rw [view_jump]
  case branch op rs1 rs2 off =>
    have hc := brCond_eval op s rs1 rs2
    have hx : Rel.RV64Mixed.execInteger w (.branch op rs1 rs2 off) s =
        if evalBr op (s.reg rs1) (s.reg rs2) then
          (if aligned (s.pc + off.signExtend 64) 2 then some (s.setPc (s.pc + off.signExtend 64))
           else none)
        else some (s.setPc (s.pc + w.bytes)) := rfl
    simp only [lowerInt, evs]
    by_cases hb : evalBr op (s.reg rs1) (s.reg rs2) = true
    · by_cases ha : aligned (s.pc + off.signExtend 64) 2
      · have ha' := (and1_eq_zero _).mpr ha
        simp [MOp.run_cons, MOp.exec1, hc, hb, MOp.step, seqR, aligned2, CExp.eval, VExp.eval,
          BinOp.eval, ha', outM, hx, ha]
        rfl
      · have ha' : ¬ (s.pc + off.signExtend 64 &&& 1#64 = 0#64) := fun h => ha ((and1_eq_zero _).mp h)
        simp [MOp.run_cons, MOp.exec1, hc, hb, MOp.step, seqR, aligned2, CExp.eval, VExp.eval,
          BinOp.eval, ha', outM, hx, ha]
    · simp [MOp.run_cons, MOp.exec1, hc, hb, MOp.step, seqR, nextW, VExp.eval, BinOp.eval, outM, hx]
      rfl
  all_goals exact run_fixed w _ s (by simp) (by simp) (by simp) rfl

end NoCompiler.RV64.Lower.Mixed

namespace NoCompiler.Rel.RV64MixedLower

open NoCompiler.Shared
open NoCompiler.RV64.Lower (eaExp acc)
open NoCompiler.RV64.Lower.Mixed (lowerInt outM)

abbrev Reg := RV64.Lower.Reg
/-- The fixed-width `aux` and the floating-point registers. -/
abbrev Aux := RV64.Lower.Aux × (NoCompiler.Reg → Word)

/-- Operations run by this file's own functions: the fixed-width RV64 opaque operations, and
    the transfers between a value and a floating-point register. -/
inductive Opaque where
  | int (x : RV64.Lower.Opaque)
  /-- Write the source value to `fd`, NaN-boxed from its low word if `boxed`. -/
  | toFp (fd : NoCompiler.Reg) (boxed : Bool)
  /-- The value of `fs`, or the sign extension of its low word unless `double`. -/
  | fromFp (fs : NoCompiler.Reg) (double : Bool)

def boxIf (boxed : Bool) (v : Word) : Word :=
  if boxed then RV64Mixed.nanBox32 (v.setWidth 32) else v

def unboxIf (double : Bool) (v : Word) : Word := if double then v else sext32 v

def sem : OpSem 64 Reg Opaque Aux where
  opSem x vs flags aux :=
    match x with
    | .int x => ([x.eval vs], flags, aux)
    | .toFp fd boxed => ([], flags, (aux.1, NoCompiler.State.upd aux.2 fd (boxIf boxed (vs.headD 0))))
    | .fromFp fs double => ([unboxIf double (aux.2 fs)], flags, aux)

abbrev Op := MOp 64 Reg Opaque
abbrev MS := MState 64 Reg Aux
abbrev FS := MState 64 Reg RV64.Lower.Aux

/-! ### The view -/

def liftM (m : FS) (fp : NoCompiler.Reg → Word) : MS :=
  { reg := m.reg, mem := m.mem, flags := m.flags, pc := m.pc, aux := (m.aux, fp) }

def unliftM (m : MS) : FS :=
  { reg := m.reg, mem := m.mem, flags := m.flags, pc := m.pc, aux := m.aux.1 }

def view (s : RV64Mixed.State) : MS := liftM (RV64.Lower.view s.integer) s.fp

def unview (m : MS) : RV64Mixed.State := ⟨RV64.Lower.unview (unliftM m), m.aux.2⟩

theorem unview_view (s : RV64Mixed.State) : unview (view s) = s := by
  cases s with
  | mk integer fp =>
    show (⟨RV64.Lower.unview (RV64.Lower.view integer), fp⟩ : RV64Mixed.State) = ⟨integer, fp⟩
    rw [RV64.Lower.unview_view]

/-! ### Lifting fixed-width micro-operations -/

mutual
def liftOp : RV64.Lower.Op → Op
  | .setReg d e => .setReg d e
  | .load d a e => .load d a e
  | .store a e v => .store a e v
  | .setFlags f => .setFlags f
  | .setPc t => .setPc t
  | .branch c t => .branch c t
  | .guard c => .guard c
  | .opaque x ds srcs => .opaque (.int x) ds srcs
  | .sys => .sys
  | .ite c t e => .ite c (liftOps t) (liftOps e)

def liftOps : List RV64.Lower.Op → List Op
  | [] => []
  | o :: os => liftOp o :: liftOps os
end

def liftOut (fp : NoCompiler.Reg → Word) : Out 64 Reg RV64.Lower.Aux → Out 64 Reg Aux
  | .ok m => .ok (liftM m fp)
  | .fault => .fault
  | .trap m => .trap (liftM m fp)

def liftR (fp : NoCompiler.Reg → Word) (r : Out 64 Reg RV64.Lower.Aux × List (Ev 64)) :
    Out 64 Reg Aux × List (Ev 64) :=
  (liftOut fp r.1, r.2)

section lift
variable (m : FS) (fp : NoCompiler.Reg → Word)

@[simp] theorem liftM_reg : (liftM m fp).reg = m.reg := rfl
@[simp] theorem liftM_pc : (liftM m fp).pc = m.pc := rfl
@[simp] theorem liftM_mem : (liftM m fp).mem = m.mem := rfl
@[simp] theorem liftM_flags : (liftM m fp).flags = m.flags := rfl
@[simp] theorem liftM_aux : (liftM m fp).aux = (m.aux, fp) := rfl

theorem vexp_lift (e : VExp 64 Reg) : e.eval (liftM m fp) = e.eval m := by
  induction e <;> simp only [VExp.eval, liftM_reg, liftM_pc, liftM_flags, *] <;> rfl

theorem cexp_lift (c : CExp 64 Reg) : c.eval (liftM m fp) = c.eval m := by
  induction c <;> simp [CExp.eval, vexp_lift, *]

theorem fexp_lift (f : FlagExp 64 Reg) : f.eval (liftM m fp) = f.eval m := by
  cases f <;> simp [FlagExp.eval, vexp_lift, cexp_lift]

theorem setReg_lift (d : Reg) (v : Word) : (liftM m fp).setReg d v = liftM (m.setReg d v) fp := rfl

theorem setRegs_lift (ds : List Reg) (vs : List Word) :
    (liftM m fp).setRegs ds vs = liftM (m.setRegs ds vs) fp := by
  induction ds generalizing m vs with
  | nil => cases vs <;> rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs => simp only [MState.setRegs, setReg_lift, ih]

end lift

mutual
theorem exec1_lift (fp : NoCompiler.Reg → Word) (op : RV64.Lower.Op) (m : FS) :
    MOp.exec1 sem (liftM m fp) (liftOp op) = liftR fp (MOp.exec1 RV64.Lower.sem m op) := by
  cases op with
  | ite c t e =>
    simp only [liftOp, MOp.exec1, cexp_lift]
    split
    · exact run_lift fp t m
    · exact run_lift fp e m
  | setReg d e => simp [liftOp, MOp.exec1, MOp.step, liftR, liftOut, vexp_lift, setReg_lift]
  | load d a e =>
    simp only [liftOp, MOp.exec1, MOp.step, vexp_lift]
    split <;> split <;> simp_all [liftR, liftOut, setReg_lift, sem, RV64.Lower.sem]
  | store a e v =>
    simp only [liftOp, MOp.exec1, MOp.step, vexp_lift]
    split <;> split <;> simp_all [liftR, liftOut, liftM, sem, RV64.Lower.sem]
  | setFlags f => simp only [liftOp, MOp.exec1, MOp.step, fexp_lift]; rfl
  | setPc t => simp only [liftOp, MOp.exec1, MOp.step, vexp_lift]; rfl
  | branch c t =>
    simp only [liftOp, MOp.exec1, MOp.step, cexp_lift, vexp_lift]
    split <;> rfl
  | guard c =>
    simp only [liftOp, MOp.exec1, MOp.step, cexp_lift]
    split <;> simp [liftR, liftOut]
  | «opaque» x ds srcs =>
    simp only [liftOp, MOp.exec1, MOp.step, liftM_reg]
    simp only [sem, RV64.Lower.sem, liftM_flags, liftM_aux, setRegs_lift, liftR, liftOut]
    rfl
  | sys => simp [liftOp, MOp.exec1, MOp.step, liftR, liftOut]

theorem run_lift (fp : NoCompiler.Reg → Word) (ops : List RV64.Lower.Op) (m : FS) :
    MOp.run sem (liftOps ops) (liftM m fp) = liftR fp (MOp.run RV64.Lower.sem ops m) := by
  cases ops with
  | nil => simp [liftOps, liftR, liftOut]
  | cons op ops =>
    simp only [liftOps, MOp.run_cons, exec1_lift]
    rcases h : MOp.exec1 RV64.Lower.sem m op with ⟨o, es⟩
    cases o with
    | ok m' => simp only [liftR, liftOut, seqR, run_lift fp ops m']
    | fault => rfl
    | trap m' => rfl
end


/-! ### The lowering -/

/-- The fall-through `pc + len`. -/
def nextL (w : RV64Mixed.Width) : Op := .setPc (.bin .add .pc (.lit w.bytes))

/-- A floating-point load of `n` bytes into `fd`, NaN-boxed if `boxed`. -/
def fpLoad (w : RV64Mixed.Width) (n : Nat) (boxed : Bool) (fd rs1 : NoCompiler.Reg)
    (off : BitVec 12) : List Op :=
  [.load none (acc n false) (eaExp rs1 off), .opaque (.toFp fd boxed) [] [none],
    .setReg none (.lit 0), nextL w]

/-- A floating-point store of the low `n` bytes of `fs`. -/
def fpStore (w : RV64Mixed.Width) (n : Nat) (rs1 fs : NoCompiler.Reg) (off : BitVec 12) : List Op :=
  [.opaque (.fromFp fs true) [none] [], .store (acc n false) (eaExp rs1 off) (.reg none),
    .setReg none (.lit 0), nextL w]

def lower : RV64Mixed.Width × RV64Mixed.Operation → Option (List Op)
  | (w, .integer i) => some (liftOps (lowerInt w i))
  | (w, .flw fd rs1 off) => some (fpLoad w 4 true fd rs1 off)
  | (w, .fld fd rs1 off) => some (fpLoad w 8 false fd rs1 off)
  | (w, .fsw rs1 fs off) => some (fpStore w 4 rs1 fs off)
  | (w, .fsd rs1 fs off) => some (fpStore w 8 rs1 fs off)
  | (w, .fmvToFp d fd rs1) => some [.opaque (.toFp fd !d) [] [some rs1], nextL w]
  | (w, .fmvFromFp d rd fs) =>
    some (if rd = 0 then [nextL w] else [.opaque (.fromFp fs d) [some rd] [], nextL w])


/-! ### Floating-point runs -/

theorem view_eaExp (s : RV64Mixed.State) (rs1 : NoCompiler.Reg) (off : BitVec 12) :
    (eaExp rs1 off).eval (view s) = ea s.integer rs1 off := rfl

theorem fpLoad_run (w : RV64Mixed.Width) (n : Nat) (boxed : Bool) (fd rs1 : NoCompiler.Reg)
    (off : BitVec 12) (s : RV64Mixed.State) :
    MOp.run sem (fpLoad w n boxed fd rs1 off) (view s) =
      if aligned (ea s.integer rs1 off) n then
        (.ok (view ⟨s.integer.setPc (s.integer.pc + w.bytes),
          NoCompiler.State.upd s.fp fd (boxIf boxed (BitVec.ofNat 64 (readLE s.integer.mem (ea s.integer rs1 off) n)))⟩),
          [.rd (ea s.integer rs1 off) n])
      else (.fault, [.rd (ea s.integer rs1 off) n]) := by
  simp only [fpLoad, MOp.run_cons, MOp.exec1, MOp.step, view_eaExp]
  by_cases ha : aligned (ea s.integer rs1 off) n
  · simp only [aligned] at ha
    simp [ha, acc, seqR, MOp.run_cons, MOp.exec1, MOp.step, sem, nextL, VExp.eval, BinOp.eval, aligned]
    simp only [MState.setReg, MState.setRegs, view, liftM, RV64.Lower.view, NoCompiler.State.setPc,
      Shared.loadVal, boxIf]
    congr 1
    funext r; cases r <;> simp <;> rfl
  · simp only [aligned] at ha
    simp [ha, acc, seqR, sem, aligned]

theorem fpStore_run (w : RV64Mixed.Width) (n : Nat) (rs1 fs : NoCompiler.Reg) (off : BitVec 12)
    (s : RV64Mixed.State) :
    MOp.run sem (fpStore w n rs1 fs off) (view s) =
      if aligned (ea s.integer rs1 off) n then
        (.ok (view { s with integer := (s.integer.setMem (writeLE s.integer.mem (ea s.integer rs1 off)
          (s.fp fs).toNat n)).setPc (s.integer.pc + w.bytes) }), [.wr (ea s.integer rs1 off) n])
      else (.fault, [.wr (ea s.integer rs1 off) n]) := by
  have h1 : MOp.exec1 sem (view s) (.opaque (.fromFp fs true) [none] []) =
      (.ok ((view s).setReg none (s.fp fs)), []) := rfl
  have hea : (eaExp rs1 off).eval ((view s).setReg none (s.fp fs)) = ea s.integer rs1 off := by
    simp [eaExp, RV64.Lower.readReg, RV64.Lower.imm64, VExp.eval, BinOp.eval, MState.setReg, view, liftM, ea]
  have hv : ((view s).setReg none (s.fp fs)).reg none = s.fp fs := by simp [MState.setReg]
  simp only [fpStore, MOp.run_cons, h1, seqR]
  simp only [MOp.exec1, MOp.step, hea, VExp.eval, hv]
  by_cases ha : aligned (ea s.integer rs1 off) n
  · simp only [aligned] at ha
    simp [ha, acc, MOp.exec1, MOp.step, sem, nextL, VExp.eval, BinOp.eval, aligned]
    simp only [MState.setReg, view, liftM, RV64.Lower.view, NoCompiler.State.setPc,
      NoCompiler.State.setMem]
    congr 1
    funext r; cases r <;> simp <;> rfl
  · simp only [aligned] at ha
    simp [ha, acc, aligned]

/-- The state `ecall` hands to the environment. -/
def handoff : RV64Mixed.Width × RV64Mixed.Operation → RV64Mixed.State → Option RV64Mixed.State
  | (_, .integer .ecall), s => some s
  | _, _ => none

theorem nextL_run (w : RV64Mixed.Width) (t : RV64Mixed.State) :
    MOp.run sem [nextL w] (view t) = (.ok (view ⟨t.integer.setPc (t.integer.pc + w.bytes), t.fp⟩), []) :=
  rfl

theorem fmvToFp_run (w : RV64Mixed.Width) (d : Bool) (fd rs1 : NoCompiler.Reg) (s : RV64Mixed.State) :
    MOp.run sem [.opaque (.toFp fd !d) [] [some rs1], nextL w] (view s) =
      (.ok (view ⟨s.integer.setPc (s.integer.pc + w.bytes), NoCompiler.State.upd s.fp fd
        (if d then s.integer.reg rs1 else RV64Mixed.nanBox32 ((s.integer.reg rs1).setWidth 32))⟩), []) := by
  cases d <;> rfl

theorem fmvFromFp_run (w : RV64Mixed.Width) (d : Bool) (rd fs : NoCompiler.Reg) (s : RV64Mixed.State) :
    MOp.run sem (if rd = 0 then [nextL w] else [.opaque (.fromFp fs d) [some rd] [], nextL w]) (view s) =
      (.ok (view ⟨(s.integer.setReg rd (unboxIf d (s.fp fs))).setPc (s.integer.pc + w.bytes), s.fp⟩),
        []) := by
  by_cases h0 : rd = 0
  · subst h0
    simp only [ite_true, RV64.Lower.setReg_zero]
    rfl
  · simp only [h0, ite_false]
    have h1 : MOp.exec1 sem (view s) (MOp.opaque (.fromFp fs d) [some rd] []) =
        (.ok (view ⟨s.integer.setReg rd (unboxIf d (s.fp fs)), s.fp⟩), []) := by
      show (Out.ok (liftM ((RV64.Lower.view s.integer).setReg (some rd) (unboxIf d (s.fp fs))) s.fp), []) = _
      rw [RV64.Lower.view_setReg s.integer rd _ h0]
      rfl
    rw [MOp.run_cons, h1]
    simp only [seqR, nextL_run, RV64.Lower.State.setReg_pc, List.append_nil]

/-! ### The lowering as the shared obligation -/

/-- What a lowered run attempts to read and write. -/
def evs : RV64Mixed.Width × RV64Mixed.Operation → RV64Mixed.State → List (Ev 64)
  | (_, .integer i), s => RV64.Lower.evs i s.integer
  | (_, .flw _ rs1 off), s => [.rd (ea s.integer rs1 off) 4]
  | (_, .fld _ rs1 off), s => [.rd (ea s.integer rs1 off) 8]
  | (_, .fsw rs1 _ off), s => [.wr (ea s.integer rs1 off) 4]
  | (_, .fsd rs1 _ off), s => [.wr (ea s.integer rs1 off) 8]
  | _, _ => []

/-- The outcome a lowered run must have: the mixed step, viewed. -/
def outcome (i : RV64Mixed.Width × RV64Mixed.Operation) (s : RV64Mixed.State) : Out 64 Reg Aux :=
  match i with
  | (_, .integer .ecall) => .trap (view s)
  | (w, op) => (RV64Mixed.exec w op s).elim .fault (fun t => .ok (view t))

theorem outM_lift (w : RV64Mixed.Width) (i : Instr) (s : RV64Mixed.State) :
    liftOut s.fp (outM w i s.integer) = outcome (w, .integer i) s := by
  by_cases he : i = .ecall
  · subst he; rfl
  · have h1 : outM w i s.integer =
        (RV64Mixed.execInteger w i s.integer).elim .fault (fun t => .ok (RV64.Lower.view t)) := by
      cases i <;> simp_all [outM]
    have h2 : outcome (w, .integer i) s =
        (RV64Mixed.exec w (.integer i) s).elim .fault (fun t => .ok (view t)) := by
      cases i <;> simp_all [outcome]
    rw [h1, h2]
    simp only [RV64Mixed.exec]
    cases RV64Mixed.execInteger w i s.integer <;> rfl

theorem ite_aligned {α : Type} (a : Word) (n : Nat) (x y : α) :
    (if aligned a n then x else y) = if a.toNat % n = 0 then x else y := rfl

set_option maxHeartbeats 1000000 in
theorem lower_run (i : RV64Mixed.Width × RV64Mixed.Operation) (ops : List Op) (s : RV64Mixed.State)
    (hl : lower i = some ops) : MOp.run sem ops (view s) = (outcome i s, evs i s) := by
  obtain ⟨w, op⟩ := i
  cases op <;> simp only [lower, Option.some.injEq] at hl <;> subst hl
  case integer i =>
    show MOp.run sem (liftOps (lowerInt w i)) (liftM (RV64.Lower.view s.integer) s.fp) = _
    rw [run_lift, RV64.Lower.Mixed.lowerInt_run, liftR, outM_lift]
    rfl
  case flw fd rs1 off =>
    rw [fpLoad_run]
    by_cases ha : aligned (ea s.integer rs1 off) 4 <;> simp [ha, outcome, evs, RV64Mixed.exec, boxIf, read32]
  case fld fd rs1 off =>
    rw [fpLoad_run]
    by_cases ha : aligned (ea s.integer rs1 off) 8 <;> simp [ha, outcome, evs, RV64Mixed.exec, boxIf, read64]
  case fsw rs1 fs off =>
    rw [fpStore_run]
    by_cases ha : aligned (ea s.integer rs1 off) 4 <;> simp [ha, outcome, evs, RV64Mixed.exec]
  case fsd rs1 fs off =>
    rw [fpStore_run]
    by_cases ha : aligned (ea s.integer rs1 off) 8 <;> simp [ha, outcome, evs, RV64Mixed.exec]
  case fmvToFp d fd rs1 =>
    rw [fmvToFp_run]; simp [outcome, evs, RV64Mixed.exec]
  case fmvFromFp d rd fs =>
    rw [fmvFromFp_run]; cases d <;> simp [outcome, evs, RV64Mixed.exec, unboxIf]

theorem outcome_toOption (i : RV64Mixed.Width × RV64Mixed.Operation) (s : RV64Mixed.State) :
    (outcome i s).toOption = (RV64Mixed.exec i.1 i.2 s).map view := by
  obtain ⟨w, op⟩ := i
  by_cases he : op = .integer .ecall
  · subst he; simp [outcome, Out.toOption, RV64Mixed.exec, RV64Mixed.execInteger, exec_ecall]
  · have h : outcome (w, op) s = (RV64Mixed.exec w op s).elim .fault (fun t => .ok (view t)) := by
      rcases op with (_ | _) <;> first | rfl | (rename_i i; cases i <;> simp_all [outcome])
    rw [h]; cases RV64Mixed.exec w op s <;> rfl

theorem outcome_handoff (i : RV64Mixed.Width × RV64Mixed.Operation) (s : RV64Mixed.State) :
    (outcome i s).handoff = (handoff i s).map view := by
  obtain ⟨w, op⟩ := i
  by_cases he : op = .integer .ecall
  · subst he; rfl
  · have h : outcome (w, op) s = (RV64Mixed.exec w op s).elim .fault (fun t => .ok (view t)) := by
      rcases op with (_ | _) <;> first | rfl | (rename_i i; cases i <;> simp_all [outcome])
    have h' : handoff (w, op) s = none := by
      rcases op with (_ | _) <;> first | rfl | (rename_i i; cases i <;> simp_all [handoff])
    rw [h, h']; cases RV64Mixed.exec w op s <;> rfl

theorem allowed_iff (i : RV64Mixed.Width × RV64Mixed.Operation) (s : RV64Mixed.State) (P : Perm) :
    RV64Mixed.Allowed P i.2 s ↔
      (∀ e ∈ evs i s, e.allowedBy P) ∧ ∀ t, handoff i s = some t → SysOk P t.integer := by
  obtain ⟨w, op⟩ := i
  cases op
  case integer i =>
    cases i <;> simp [RV64Mixed.Allowed, InstrOk, evs, RV64.Lower.evs, handoff, Ev.allowedBy]
  all_goals simp [RV64Mixed.Allowed, evs, handoff, Ev.allowedBy]

def isa : IsaLowering 64 where
  State := RV64Mixed.State
  Instr := RV64Mixed.Width × RV64Mixed.Operation
  R := Reg
  X := Opaque
  A := Aux
  I := sem
  view := view
  unview := unview
  unview_view := unview_view
  exec i s := RV64Mixed.exec i.1 i.2 s
  InstrOk P i s := RV64Mixed.Allowed P i.2 s
  handoff := handoff
  handoffOk P s := SysOk P s.integer
  lower := lower
  lower_exact := by
    intro i ops s hl
    rw [lower_run i ops s hl, outcome_toOption]
  lower_access := by
    intro i ops s P hl _
    rw [lower_run i ops s hl]
    exact allowed_iff i s P
  lower_sys := by
    intro i ops s hl
    rw [lower_run i ops s hl, outcome_handoff]

end NoCompiler.Rel.RV64MixedLower
