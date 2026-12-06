import NoCompiler.ISA.RV64.Mixed
import NoCompiler.ISA.RV64.Lower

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

/-- The mixed state outside the fixed-width view: the floating-point registers, `fcsr` and the
    LR reservation. -/
structure Ext where
  fp : NoCompiler.Reg → Word
  fcsr : Word
  resv : Option Word

/-- The fixed-width `aux` and `Ext`. -/
abbrev Aux := RV64.Lower.Aux × Ext

/-- The integer registers as `State.reg` reads them, from the values of `allRegs`. -/
def regsOf (vs : List Word) (r : NoCompiler.Reg) : Word := vs.getD r.val 0

/-- All integer registers, in order (the sources of an `unmodeled` step). -/
def allRegs : List NoCompiler.Reg := List.finRange 32

/-- The registers an `unmodeled` step writes. -/
def outRegs : List NoCompiler.Reg := allRegs.filter (· ≠ 0)

/-- Operations run by this file's own functions: the fixed-width RV64 opaque operations, and
    the transfers between a value and a floating-point register. -/
inductive Opaque where
  | int (x : RV64.Lower.Opaque)
  /-- Write the source value to `fd`, NaN-boxed from its low word if `boxed`. -/
  | toFp (fd : NoCompiler.Reg) (boxed : Bool)
  /-- The value of `fs`, or the sign extension of its low word unless `double`. -/
  | fromFp (fs : NoCompiler.Reg) (double : Bool)
  /-- `RV64Mixed.unmodeledStep` on the integer registers (the sources, `allRegs`), the
      floating-point registers and `fcsr`; writes `outRegs`. -/
  | unmodeled (raw : RV64Mixed.Width × BitVec 32)
  /-- Set the reservation to the source value. -/
  | setResv
  /-- `1` if the reservation is the source value, else `0`; clears the reservation. -/
  | scCheck

def boxIf (boxed : Bool) (v : Word) : Word :=
  if boxed then RV64Mixed.nanBox32 (v.setWidth 32) else v

def unboxIf (double : Bool) (v : Word) : Word := if double then v else sext32 v

def sem : OpSem 64 Reg Opaque Aux where
  opSem x vs flags aux :=
    match x with
    | .int x => ([x.eval vs], flags, aux)
    | .toFp fd boxed =>
      ([], flags, (aux.1, { aux.2 with fp := NoCompiler.State.upd aux.2.fp fd (boxIf boxed (vs.headD 0)) }))
    | .fromFp fs double => ([unboxIf double (aux.2.fp fs)], flags, aux)
    | .unmodeled raw =>
      let r := RV64Mixed.unmodeledStep raw (regsOf vs) aux.2.fp aux.2.fcsr
      (outRegs.map r.1, flags, (aux.1, { aux.2 with fp := r.2.1, fcsr := r.2.2 }))
    | .setResv => ([], flags, (aux.1, { aux.2 with resv := some (vs.headD 0) }))
    | .scCheck =>
      ([if aux.2.resv = some (vs.headD 0) then 1 else 0], flags, (aux.1, { aux.2 with resv := none }))

abbrev Op := MOp 64 Reg Opaque
abbrev MS := MState 64 Reg Aux
abbrev FS := MState 64 Reg RV64.Lower.Aux

/-! ### The view -/

def liftM (m : FS) (fp : Ext) : MS :=
  { reg := m.reg, mem := m.mem, flags := m.flags, pc := m.pc, aux := (m.aux, fp) }

def unliftM (m : MS) : FS :=
  { reg := m.reg, mem := m.mem, flags := m.flags, pc := m.pc, aux := m.aux.1 }

def extOf (s : RV64Mixed.State) : Ext := ⟨s.fp, s.fcsr, s.resv⟩

def view (s : RV64Mixed.State) : MS := liftM (RV64.Lower.view s.integer) (extOf s)

def unview (m : MS) : RV64Mixed.State :=
  { integer := RV64.Lower.unview (unliftM m), fp := m.aux.2.fp, fcsr := m.aux.2.fcsr,
    resv := m.aux.2.resv }

theorem unview_view (s : RV64Mixed.State) : unview (view s) = s := by
  cases s with
  | mk integer fp fcsr resv =>
    show ({ integer := RV64.Lower.unview (RV64.Lower.view integer), fp := fp,
              fcsr := fcsr, resv := resv } : RV64Mixed.State) = ⟨integer, fp, fcsr, resv⟩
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

def liftOut (fp : Ext) : Out 64 Reg RV64.Lower.Aux → Out 64 Reg Aux
  | .ok m => .ok (liftM m fp)
  | .fault => .fault
  | .trap m => .trap (liftM m fp)

def liftR (fp : Ext) (r : Out 64 Reg RV64.Lower.Aux × List (Ev 64)) :
    Out 64 Reg Aux × List (Ev 64) :=
  (liftOut fp r.1, r.2)

section lift
variable (m : FS) (fp : Ext)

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
theorem exec1_lift (fp : Ext) (op : RV64.Lower.Op) (m : FS) :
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

theorem run_lift (fp : Ext) (ops : List RV64.Lower.Op) (m : FS) :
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

/-- Write `e` to `rd` (nothing for `x0`). -/
def writeM (rd : NoCompiler.Reg) (e : VExp 64 Reg) : List Op :=
  if rd = 0 then [] else [.setReg (some rd) e]

/-- `t` is a multiple of `n` (a power of two). -/
def alignedN (n : Nat) (t : VExp 64 Reg) : CExp 64 Reg :=
  .eq (.bin .and t (.lit (BitVec.ofNat 64 (n - 1)))) (.lit 0)

/-- The access of an LR/AMO load (`lw` sign-extends, `ld`). -/
def amoAcc (d : Bool) : Access :=
  acc (RV64Mixed.amoLoad d).width (RV64.Lower.ldSigned (RV64Mixed.amoLoad d))

/-- `lr`: load into the temporary, set the reservation, then write `rd`. -/
def lrOps (w : RV64Mixed.Width) (d : Bool) (rd rs1 : NoCompiler.Reg) : List Op :=
  [.load none (amoAcc d) (.reg (some rs1)), .opaque .setResv [] [some rs1]] ++
    writeM rd (.reg none) ++ [.setReg none (.lit 0), nextL w]

/-- `sc`: check alignment and the reservation (into the temporary), then store or not. -/
def scOps (w : RV64Mixed.Width) (d : Bool) (rd rs1 rs2 : NoCompiler.Reg) : List Op :=
  [.guard (alignedN (RV64Mixed.amoBytes d) (.reg (some rs1))), .opaque .scCheck [none] [some rs1],
    .ite (.eq (.reg none) (.lit 1))
      (.store (acc (RV64Mixed.amoBytes d) false) (.reg (some rs1)) (.reg (some rs2)) ::
        writeM rd (.lit 0))
      (writeM rd (.lit 1)),
    .setReg none (.lit 0), nextL w]

/-- The comparison operand of a signed AMO: the value or its low word, sign-extended. -/
def amoSE (d : Bool) (e : VExp 64 Reg) : VExp 64 Reg := if d then e else .sext 32 e

/-- The comparison operand of an unsigned AMO: the value or its low word, zero-extended. -/
def amoUE (d : Bool) (e : VExp 64 Reg) : VExp 64 Reg := if d then e else .zext 32 e

/-- The store of an AMO, with the loaded value in the temporary. -/
def amoStore (op : RV64Mixed.AmoOp) (d : Bool) (rs1 rs2 : NoCompiler.Reg) : List Op :=
  let st (v : VExp 64 Reg) : Op := .store (acc (RV64Mixed.amoBytes d) false) (.reg (some rs1)) v
  let old : VExp 64 Reg := .reg none
  let v : VExp 64 Reg := .reg (some rs2)
  match op with
  | .swap => [st v]
  | .add => [st (.bin .add old v)]
  | .xor => [st (.bin .xor old v)]
  | .and => [st (.bin .and old v)]
  | .or => [st (.bin .or old v)]
  | .min => [.ite (.slt (amoSE d old) (amoSE d v)) [st old] [st v]]
  | .max => [.ite (.slt (amoSE d old) (amoSE d v)) [st v] [st old]]
  | .minu => [.ite (.ult (amoUE d old) (amoUE d v)) [st old] [st v]]
  | .maxu => [.ite (.ult (amoUE d old) (amoUE d v)) [st v] [st old]]

/-- `amo`: load into the temporary, store the new value, then write `rd`. -/
def amoOps (w : RV64Mixed.Width) (op : RV64Mixed.AmoOp) (d : Bool) (rd rs1 rs2 : NoCompiler.Reg) :
    List Op :=
  [.load none (amoAcc d) (.reg (some rs1))] ++ amoStore op d rs1 rs2 ++ writeM rd (.reg none) ++
    [.setReg none (.lit 0), nextL w]

/-- An `unmodeled` instruction: one opaque operation over all integer registers. -/
def unmodeledOps (w : RV64Mixed.Width) (raw : RV64Mixed.Width × BitVec 32) : List Op :=
  [.opaque (.unmodeled raw) (outRegs.map some) (allRegs.map some), nextL w]

def lower : RV64Mixed.Width × RV64Mixed.Operation → Option (List Op)
  | (w, .integer i) => some (liftOps (lowerInt w i))
  | (w, .flw fd rs1 off) => some (fpLoad w 4 true fd rs1 off)
  | (w, .fld fd rs1 off) => some (fpLoad w 8 false fd rs1 off)
  | (w, .fsw rs1 fs off) => some (fpStore w 4 rs1 fs off)
  | (w, .fsd rs1 fs off) => some (fpStore w 8 rs1 fs off)
  | (w, .fmvToFp d fd rs1) => some [.opaque (.toFp fd !d) [] [some rs1], nextL w]
  | (w, .fmvFromFp d rd fs) =>
    some (if rd = 0 then [nextL w] else [.opaque (.fromFp fs d) [some rd] [], nextL w])
  | (w, .lr d rd rs1) => some (lrOps w d rd rs1)
  | (w, .sc d rd rs1 rs2) => some (scOps w d rd rs1 rs2)
  | (w, .amo op d rd rs1 rs2) => some (amoOps w op d rd rs1 rs2)
  | (w, .unmodeled raw) => some (unmodeledOps w raw)


/-! ### Floating-point runs -/

theorem view_eaExp (s : RV64Mixed.State) (rs1 : NoCompiler.Reg) (off : BitVec 12) :
    (eaExp rs1 off).eval (view s) = ea s.integer rs1 off := rfl

theorem fpLoad_run (w : RV64Mixed.Width) (n : Nat) (boxed : Bool) (fd rs1 : NoCompiler.Reg)
    (off : BitVec 12) (s : RV64Mixed.State) :
    MOp.run sem (fpLoad w n boxed fd rs1 off) (view s) =
      if aligned (ea s.integer rs1 off) n then
        (.ok (view { s with
          integer := s.integer.setPc (s.integer.pc + w.bytes)
          fp := NoCompiler.State.upd s.fp fd
            (boxIf boxed (BitVec.ofNat 64 (readLE s.integer.mem (ea s.integer rs1 off) n))) }),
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
    MOp.run sem [nextL w] (view t) = (.ok (view { t with integer := t.integer.setPc (t.integer.pc + w.bytes) }), []) :=
  rfl

theorem fmvToFp_run (w : RV64Mixed.Width) (d : Bool) (fd rs1 : NoCompiler.Reg) (s : RV64Mixed.State) :
    MOp.run sem [.opaque (.toFp fd !d) [] [some rs1], nextL w] (view s) =
      (.ok (view { s with
        integer := s.integer.setPc (s.integer.pc + w.bytes)
        fp := NoCompiler.State.upd s.fp fd
          (if d then s.integer.reg rs1 else RV64Mixed.nanBox32 ((s.integer.reg rs1).setWidth 32)) }),
        []) := by
  cases d <;> rfl

theorem fmvFromFp_run (w : RV64Mixed.Width) (d : Bool) (rd fs : NoCompiler.Reg) (s : RV64Mixed.State) :
    MOp.run sem (if rd = 0 then [nextL w] else [.opaque (.fromFp fs d) [some rd] [], nextL w]) (view s) =
      (.ok (view { s with integer := (s.integer.setReg rd (unboxIf d (s.fp fs))).setPc (s.integer.pc + w.bytes) }),
        []) := by
  by_cases h0 : rd = 0
  · subst h0
    simp only [ite_true, RV64.Lower.setReg_zero]
    rfl
  · simp only [h0, ite_false]
    have h1 : MOp.exec1 sem (view s) (MOp.opaque (.fromFp fs d) [some rd] []) =
        (.ok (view { s with integer := s.integer.setReg rd (unboxIf d (s.fp fs)) }), []) := by
      show (Out.ok (liftM ((RV64.Lower.view s.integer).setReg (some rd) (unboxIf d (s.fp fs))) (extOf s)), []) = _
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
  | (_, .lr d _ rs1), s => [.rd (s.integer.reg rs1) (RV64Mixed.amoBytes d)]
  | (_, .sc d _ rs1 _), s =>
    if aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d) ∧ s.resv = some (s.integer.reg rs1) then
      [.wr (s.integer.reg rs1) (RV64Mixed.amoBytes d)]
    else []
  | (_, .amo _ d _ rs1 _), s =>
    if aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d) then
      [.rd (s.integer.reg rs1) (RV64Mixed.amoBytes d), .wr (s.integer.reg rs1) (RV64Mixed.amoBytes d)]
    else [.rd (s.integer.reg rs1) (RV64Mixed.amoBytes d)]
  | _, _ => []

/-- The outcome a lowered run must have: the mixed step, viewed. -/
def outcome (i : RV64Mixed.Width × RV64Mixed.Operation) (s : RV64Mixed.State) : Out 64 Reg Aux :=
  match i with
  | (_, .integer .ecall) => .trap (view s)
  | (w, op) => (RV64Mixed.exec w op s).elim .fault (fun t => .ok (view t))

theorem outM_lift (w : RV64Mixed.Width) (i : Instr) (s : RV64Mixed.State) :
    liftOut (extOf s) (outM w i s.integer) = outcome (w, .integer i) s := by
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

/-! ### LR/SC/AMO and unmodeled runs -/

theorem amoAcc_bytes (d : Bool) : (amoAcc d).bytes = RV64Mixed.amoBytes d := by cases d <;> rfl
theorem amoAcc_align (d : Bool) : (amoAcc d).align = RV64Mixed.amoBytes d := by cases d <;> rfl

theorem view_reg_some (s : RV64Mixed.State) (r : NoCompiler.Reg) : (view s).reg (some r) = s.integer.reg r := rfl

theorem run_ok {op : Op} {ops : List Op} {m m' : MS} {es : List (Ev 64)}
    (h : MOp.exec1 sem m op = (.ok m', es)) :
    MOp.run sem (op :: ops) m = ((MOp.run sem ops m').1, es ++ (MOp.run sem ops m').2) := by
  rw [MOp.run_cons, h]; rfl

theorem run_fault' {op : Op} {ops : List Op} {m : MS} {es : List (Ev 64)}
    (h : MOp.exec1 sem m op = (.fault, es)) : MOp.run sem (op :: ops) m = (.fault, es) := by
  rw [MOp.run_cons, h]; rfl

/-- The view of `s` with the temporary holding `v`. -/
def viewT (s : RV64Mixed.State) (v : Word) : MS := (view s).setReg none v

@[simp] theorem viewT_reg_none (s : RV64Mixed.State) (v : Word) : (viewT s v).reg none = v := by
  simp [viewT, MState.setReg]
@[simp] theorem viewT_reg_some (s : RV64Mixed.State) (v : Word) (r : NoCompiler.Reg) :
    (viewT s v).reg (some r) = s.integer.reg r := by
  simp [viewT, MState.setReg]; rfl

theorem viewT_zero (s : RV64Mixed.State) : viewT s 0 = view s := by
  simp only [viewT, MState.setReg, view, liftM, RV64.Lower.view]
  congr 1
  funext x; cases x <;> simp

theorem view_setReg (s : RV64Mixed.State) {rd : NoCompiler.Reg} (h : rd ≠ 0) (x : Word) :
    (view s).setReg (some rd) x = view { s with integer := s.integer.setReg rd x } := by
  simp only [view, setReg_lift, RV64.Lower.view_setReg _ _ _ h]; rfl

theorem viewT_setReg (s : RV64Mixed.State) (v : Word) {rd : NoCompiler.Reg} (h : rd ≠ 0) (x : Word) :
    (viewT s v).setReg (some rd) x = viewT { s with integer := s.integer.setReg rd x } v := by
  simp only [viewT]
  rw [← view_setReg s h x]
  simp only [MState.setReg]
  congr 1
  funext y
  by_cases h1 : y = some rd <;> by_cases h2 : y = none <;> simp_all

theorem viewT_setTemp (s : RV64Mixed.State) (v x : Word) : (viewT s v).setReg none x = viewT s x := by
  simp only [viewT, MState.setReg]
  congr 1
  funext y
  by_cases h : y = none <;> simp [h]

theorem writeM_run (rd : NoCompiler.Reg) (e : VExp 64 Reg) (s : RV64Mixed.State) (v : Word)
    (ops : List Op) :
    MOp.run sem (writeM rd e ++ ops) (viewT s v) =
      MOp.run sem ops (viewT { s with integer := s.integer.setReg rd (e.eval (viewT s v)) } v) := by
  unfold writeM
  by_cases h0 : rd = 0
  · subst h0; simp [RV64.Lower.setReg_zero]
  · simp only [h0, ite_false, List.singleton_append]
    rw [run_ok (m' := viewT { s with integer := s.integer.setReg rd (e.eval (viewT s v)) } v) (es := [])]
    · simp
    · simp only [MOp.exec1, MOp.step]
      rw [viewT_setReg s v h0]

/-- Clear the temporary and fall through. -/
theorem tail_run (w : RV64Mixed.Width) (s : RV64Mixed.State) (v : Word) :
    MOp.run sem [.setReg none (.lit 0), nextL w] (viewT s v) =
      (.ok (view { s with integer := s.integer.setPc (s.integer.pc + w.bytes) }), []) := by
  rw [run_ok (m' := view s) (es := [])]
  · rw [nextL_run]; rfl
  · simp only [MOp.exec1, MOp.step, VExp.eval]
    rw [viewT_setTemp, viewT_zero]

theorem load_ok (s : RV64Mixed.State) (d : Bool) (rs1 : NoCompiler.Reg)
    (h : aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d)) :
    MOp.exec1 sem (view s) (.load none (amoAcc d) (.reg (some rs1))) =
      (.ok (viewT s (NoCompiler.loadVal (RV64Mixed.amoLoad d) s.integer.mem (s.integer.reg rs1))),
        [.rd (s.integer.reg rs1) (RV64Mixed.amoBytes d)]) := by
  have h' : (s.integer.reg rs1).toNat % (amoAcc d).align = 0 := by rw [amoAcc_align]; exact h
  simp only [MOp.exec1, MOp.step, VExp.eval, view_reg_some, sem, Bool.true_and, amoAcc_bytes]
  simp only [h', decide_true, ite_true]
  unfold amoAcc
  rw [RV64.Lower.loadVal_acc]
  rfl

theorem load_fault (s : RV64Mixed.State) (d : Bool) (rs1 : NoCompiler.Reg)
    (h : ¬ aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d)) :
    MOp.exec1 sem (view s) (.load none (amoAcc d) (.reg (some rs1))) =
      (.fault, [.rd (s.integer.reg rs1) (RV64Mixed.amoBytes d)]) := by
  have h' : ¬ (s.integer.reg rs1).toNat % (amoAcc d).align = 0 := by rw [amoAcc_align]; exact h
  simp only [MOp.exec1, MOp.step, VExp.eval, view_reg_some, sem, Bool.true_and, amoAcc_bytes]
  simp only [h', decide_false, Bool.false_eq_true, ite_false]

theorem lr_run (w : RV64Mixed.Width) (d : Bool) (rd rs1 : NoCompiler.Reg) (s : RV64Mixed.State) :
    MOp.run sem (lrOps w d rd rs1) (view s) = (outcome (w, .lr d rd rs1) s, evs (w, .lr d rd rs1) s) := by
  simp only [lrOps, outcome, evs, RV64Mixed.exec, List.cons_append, List.nil_append]
  by_cases ha : aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d)
  · simp only [ha, ite_true]
    rw [run_ok (load_ok s d rs1 ha)]
    rw [run_ok (m' := viewT { s with resv := some (s.integer.reg rs1) }
      (NoCompiler.loadVal (RV64Mixed.amoLoad d) s.integer.mem (s.integer.reg rs1))) (es := [])]
    · rw [writeM_run, tail_run]
      simp only [List.append_nil, Option.elim, VExp.eval, viewT_reg_none,
        RV64.Lower.State.setReg_pc]
    · rfl
  · simp only [ha, ite_false]
    rw [run_fault' (load_fault s d rs1 ha)]
    rfl

theorem writeM_run' (rd : NoCompiler.Reg) (e : VExp 64 Reg) (s : RV64Mixed.State) (v : Word) :
    MOp.run sem (writeM rd e) (viewT s v) =
      (.ok (viewT { s with integer := s.integer.setReg rd (e.eval (viewT s v)) } v), []) := by
  simpa using writeM_run rd e s v []

theorem run_ite (c : CExp 64 Reg) (t e ops : List Op) (m : MS) :
    MOp.run sem (.ite c t e :: ops) m =
      seqR (if c.eval m then MOp.run sem t m else MOp.run sem e m) (MOp.run sem ops) := by
  rw [MOp.run_cons]; rfl

theorem seqR_ok (m : MS) (es : List (Ev 64)) (k : MS → Out 64 Reg Aux × List (Ev 64)) :
    seqR (.ok m, es) k = ((k m).1, es ++ (k m).2) := rfl

theorem mask_eq_zero (x : Word) (k : Nat) (hk : k ≤ 3) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1) = 0#64) ↔ aligned x (2 ^ k) := by
  have hm : (2 ^ k - 1) % 2 ^ 64 = 2 ^ k - 1 :=
    Nat.mod_eq_of_lt (by have : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk; omega)
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, hm, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, hm, Nat.and_two_pow_sub_one_eq_mod]
    exact h

theorem alignedN_eval (d : Bool) (e : VExp 64 Reg) (m : MS) :
    (alignedN (RV64Mixed.amoBytes d) e).eval m = decide (aligned (e.eval m) (RV64Mixed.amoBytes d)) := by
  have key : ∀ k, k ≤ 3 → (alignedN (2 ^ k) e).eval m = decide (aligned (e.eval m) (2 ^ k)) := by
    intro k hk
    simp only [alignedN, CExp.eval, VExp.eval, BinOp.eval]
    by_cases h : aligned (e.eval m) (2 ^ k)
    · rw [decide_eq_true h]; exact beq_iff_eq.mpr ((mask_eq_zero _ k hk).mpr h)
    · rw [decide_eq_false h]
      exact beq_eq_false_iff_ne.mpr fun h' => h ((mask_eq_zero _ k hk).mp h')
  cases d
  · exact key 2 (by decide)
  · exact key 3 (by decide)

theorem store_ok (s : RV64Mixed.State) (v : Word) (d : Bool) (rs1 : NoCompiler.Reg) (e : VExp 64 Reg)
    (h : aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d)) :
    MOp.exec1 sem (viewT s v) (.store (acc (RV64Mixed.amoBytes d) false) (.reg (some rs1)) e) =
      (.ok (viewT { s with integer := s.integer.setMem (writeLE s.integer.mem (s.integer.reg rs1)
          (e.eval (viewT s v)).toNat (RV64Mixed.amoBytes d)) } v),
        [.wr (s.integer.reg rs1) (RV64Mixed.amoBytes d)]) := by
  have h' : (s.integer.reg rs1).toNat % (acc (RV64Mixed.amoBytes d) false).align = 0 := h
  simp only [MOp.exec1, MOp.step, VExp.eval, viewT_reg_some, sem, Bool.true_and, h', decide_true,
    ite_true]
  rfl

theorem scCheck_ok (s : RV64Mixed.State) (rs1 : NoCompiler.Reg) :
    MOp.exec1 sem (view s) (.opaque .scCheck [none] [some rs1]) =
      (.ok (viewT { s with resv := none }
        (if s.resv = some (s.integer.reg rs1) then 1 else 0)), []) := rfl

theorem sc_run (w : RV64Mixed.Width) (d : Bool) (rd rs1 rs2 : NoCompiler.Reg) (s : RV64Mixed.State) :
    MOp.run sem (scOps w d rd rs1 rs2) (view s) =
      (outcome (w, .sc d rd rs1 rs2) s, evs (w, .sc d rd rs1 rs2) s) := by
  simp only [scOps, outcome, evs, RV64Mixed.exec]
  by_cases ha : aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d)
  · rw [run_ok (m' := view s) (es := [])
      (by simp only [MOp.exec1, MOp.step, alignedN_eval]; rw [decide_eq_true (by exact ha)]; rfl)]
    rw [run_ok (scCheck_ok s rs1), run_ite]
    by_cases hr : s.resv = some (s.integer.reg rs1)
    · simp only [hr, ite_true, CExp.eval, VExp.eval, viewT_reg_none, beq_self_eq_true, ha, and_self]
      rw [run_ok (store_ok { s with resv := none } 1 d rs1 _ ha), writeM_run', seqR_ok, tail_run]
      simp only [List.nil_append, List.append_nil, Option.elim, VExp.eval, viewT_reg_some,
        RV64.Lower.State.setReg_pc]
      rfl
    · have h10 : ((0 : Word) == 1) = false := by decide
      simp only [hr, ite_false, CExp.eval, VExp.eval, viewT_reg_none, h10, and_false,
        Bool.false_eq_true, ha, ite_true]
      rw [writeM_run', seqR_ok, tail_run]
      simp only [List.append_nil, Option.elim, VExp.eval, RV64.Lower.State.setReg_pc]
  · rw [run_fault' (by simp only [MOp.exec1, MOp.step, alignedN_eval]; rw [decide_eq_false (by exact ha)]; rfl)]
    simp [ha]

theorem amoSE_eval (d : Bool) (e : VExp 64 Reg) (m : MS) :
    (amoSE d e).eval m = RV64Mixed.amoS d (e.eval m) := by cases d <;> rfl

theorem amoUE_eval (d : Bool) (e : VExp 64 Reg) (m : MS) :
    (amoUE d e).eval m = RV64Mixed.amoU d (e.eval m) := by cases d <;> rfl

theorem amoStore_run (op : RV64Mixed.AmoOp) (d : Bool) (rs1 rs2 : NoCompiler.Reg) (s : RV64Mixed.State)
    (old : Word) (rest : List Op) (h : aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d)) :
    MOp.run sem (amoStore op d rs1 rs2 ++ rest) (viewT s old) =
      let m' := viewT { s with integer := s.integer.setMem (writeLE s.integer.mem (s.integer.reg rs1)
        (RV64Mixed.amoVal op d old (s.integer.reg rs2)).toNat (RV64Mixed.amoBytes d)) } old
      ((MOp.run sem rest m').1, [.wr (s.integer.reg rs1) (RV64Mixed.amoBytes d)] ++ (MOp.run sem rest m').2) := by
  cases op <;> simp only [amoStore, List.cons_append, List.nil_append]
  case swap | add | xor | and | or => rw [run_ok (store_ok _ _ d rs1 _ h)]; rfl
  all_goals
    rw [run_ite]
    simp only [CExp.eval, amoSE_eval, amoUE_eval, VExp.eval, viewT_reg_none, viewT_reg_some,
      RV64Mixed.amoVal]
    split <;> (rw [run_ok (store_ok _ _ d rs1 _ h), MOp.run_nil, seqR_ok]; rfl)

theorem amo_run (w : RV64Mixed.Width) (op : RV64Mixed.AmoOp) (d : Bool) (rd rs1 rs2 : NoCompiler.Reg)
    (s : RV64Mixed.State) :
    MOp.run sem (amoOps w op d rd rs1 rs2) (view s) =
      (outcome (w, .amo op d rd rs1 rs2) s, evs (w, .amo op d rd rs1 rs2) s) := by
  simp only [amoOps, outcome, evs, RV64Mixed.exec, List.singleton_append, List.append_assoc,
    List.cons_append]
  by_cases ha : aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d)
  · simp only [ha, ite_true]
    rw [MOp.run_cons, load_ok s d rs1 ha, seqR_ok]
    simp only [List.nil_append]
    rw [amoStore_run _ _ _ _ _ _ _ ha]
    simp only
    rw [writeM_run, tail_run]
    simp only [List.append_nil, Option.elim, VExp.eval, viewT_reg_none, RV64.Lower.State.setReg_pc]
    rfl
  · simp only [ha, ite_false]
    rw [MOp.run_cons, load_fault s d rs1 ha]
    rfl

theorem setRegs_map {A : Type} (g : Reg → Word) :
    ∀ (ds : List Reg) (m : MState 64 Reg A),
      m.setRegs ds (ds.map g) = { m with reg := fun y => if y ∈ ds then g y else m.reg y }
  | [], m => by simp [MState.setRegs]
  | d :: ds, m => by
    simp only [List.map_cons, MState.setRegs, setRegs_map g ds, MState.setReg]
    congr 1
    funext y
    by_cases h1 : y ∈ ds <;> by_cases h2 : y = d <;> simp_all

theorem regsOf_view (s : RV64Mixed.State) :
    regsOf ((allRegs.map some).map (view s).reg) = s.integer.reg := by
  funext r
  simp [regsOf, allRegs, view_reg_some]

theorem mem_outRegs (x : NoCompiler.Reg) : some x ∈ outRegs.map some ↔ x ≠ 0 := by
  simp [outRegs, allRegs]

theorem unmodeled_run (w : RV64Mixed.Width) (raw : RV64Mixed.Width × BitVec 32) (s : RV64Mixed.State) :
    MOp.run sem (unmodeledOps w raw) (view s) =
      (outcome (w, .unmodeled raw) s, evs (w, .unmodeled raw) s) := by
  let r := RV64Mixed.unmodeledStep raw s.integer.reg s.fp s.fcsr
  let t0 : RV64Mixed.State :=
    { integer := { s.integer with regs := fun x => if x = 0 then s.integer.regs 0 else r.1 x },
      fp := r.2.1, fcsr := r.2.2, resv := s.resv }
  have h1 : MOp.exec1 sem (view s) (.opaque (.unmodeled raw) (outRegs.map some) (allRegs.map some)) =
      (.ok (view t0), []) := by
    simp only [MOp.exec1, MOp.step, sem, regsOf_view]
    have hv : ∀ g : NoCompiler.Reg → Word,
        outRegs.map g = (outRegs.map some).map (fun o => Option.elim o 0 g) := by
      intro g; simp [List.map_map, Function.comp_def]
    rw [hv (RV64Mixed.unmodeledStep raw s.integer.reg (view s).aux.snd.fp (view s).aux.snd.fcsr).1,
      setRegs_map]
    simp only [view, liftM, RV64.Lower.view, extOf, t0, ite_true]
    congr 2
    simp only [MState.mk.injEq, true_and]
    refine ⟨?_, rfl⟩
    funext y
    cases y with
    | none => simp [outRegs]
    | some x =>
      by_cases hx : x = 0
      · subst hx; simp [mem_outRegs, NoCompiler.State.reg]
      · simp [mem_outRegs, hx, NoCompiler.State.reg]; rfl
  simp only [unmodeledOps]
  rw [run_ok h1, nextL_run]
  rfl

theorem ite_aligned {α : Type} (a : Word) (n : Nat) (x y : α) :
    (if aligned a n then x else y) = if a.toNat % n = 0 then x else y := rfl

set_option maxHeartbeats 1000000 in
theorem lower_run (i : RV64Mixed.Width × RV64Mixed.Operation) (ops : List Op) (s : RV64Mixed.State)
    (hl : lower i = some ops) : MOp.run sem ops (view s) = (outcome i s, evs i s) := by
  obtain ⟨w, op⟩ := i
  cases op <;> simp only [lower, Option.some.injEq] at hl <;> subst hl
  case integer i =>
    show MOp.run sem (liftOps (lowerInt w i)) (liftM (RV64.Lower.view s.integer) (extOf s)) = _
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
  case lr d rd rs1 => exact lr_run w d rd rs1 s
  case sc d rd rs1 rs2 => exact sc_run w d rd rs1 rs2 s
  case amo op d rd rs1 rs2 => exact amo_run w op d rd rs1 rs2 s
  case unmodeled raw => exact unmodeled_run w raw s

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
  case sc d rd rs1 rs2 =>
    by_cases ha : aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d) <;>
    by_cases hr : s.resv = some (s.integer.reg rs1) <;>
    simp [RV64Mixed.Allowed, evs, handoff, Ev.allowedBy, ha, hr]
  case amo op d rd rs1 rs2 =>
    by_cases ha : aligned (s.integer.reg rs1) (RV64Mixed.amoBytes d) <;>
    simp [RV64Mixed.Allowed, evs, handoff, Ev.allowedBy, ha]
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
