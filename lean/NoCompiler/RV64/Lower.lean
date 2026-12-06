import NoCompiler.RV64.Lower.Base

/-!
The RV64 lowering (`RV64.Lower.isa : Shared.IsaLowering 64`): every RV64 instruction except
`ecall` lowered to shared micro-operations, with the exact correspondence of `Shared/MOp`.

`ecall` has no lowering yet: its permission judgement (`SysOk`, a buffer whose length is a
register) is not a list of accesses of a micro-operation run (coordination with the owner of
`Shared/MOp`, D). `unimp` lowers to a fault.

Register operations the shared expressions state directly (add, sub, logic, shifts, `mul`,
Zba `shNadd`, Zbb `andn`/`orn`/`xnor`, `lui`, `auipc`, `addi`, `xori`, `ori`, `andi`, immediate
shifts) lower to `setReg`; the others (comparisons, high products, division, remainders, the
32-bit forms, rotates, Zbb one-operand operations) to an `opaque` run by `Machine.lean`'s own
evaluation function.
-/
namespace NoCompiler.RV64.Lower

open NoCompiler.Shared

/-! ### The lowering -/

def imm64 (imm : BitVec 12) : VExp 64 Reg := .lit (imm.signExtend 64)

/-- The effective address `rs1 + off`. -/
def eaExp (rs1 : NoCompiler.Reg) (off : BitVec 12) : VExp 64 Reg := .bin .add (readReg rs1) (imm64 off)

def acc (w : Nat) (signed : Bool) : Access := { bytes := w, align := w, signed := signed }

def ldSigned : LdOp → Bool
  | .lb | .lh | .lw => true
  | _ => false

def brCond (op : BrOp) (a b : VExp 64 Reg) : CExp 64 Reg :=
  match op with
  | .beq => .eq a b
  | .bne => .not (.eq a b)
  | .blt => .slt a b
  | .bge => .not (.slt a b)
  | .bltu => .ult a b
  | .bgeu => .not (.ult a b)

/-- Register-register operations the shared expressions state directly. -/
def rExp (op : ROp) (x y : VExp 64 Reg) : Option (VExp 64 Reg) :=
  match op with
  | .add => some (.bin .add x y)
  | .sub => some (.bin .sub x y)
  | .sll => some (.bin .shl x (.bin .and y (.lit 63)))
  | .srl => some (.bin .lshr x (.bin .and y (.lit 63)))
  | .sra => some (.bin .ashr x (.bin .and y (.lit 63)))
  | .xor => some (.bin .xor x y)
  | .or => some (.bin .or x y)
  | .and => some (.bin .and x y)
  | .mul => some (.bin .mul x y)
  | .sh1add => some (.bin .add (.bin .shl x (.lit 1)) y)
  | .sh2add => some (.bin .add (.bin .shl x (.lit 2)) y)
  | .sh3add => some (.bin .add (.bin .shl x (.lit 3)) y)
  | .andn => some (.bin .and x (.not y))
  | .orn => some (.bin .or x (.not y))
  | .xnor => some (.not (.bin .xor x y))
  | _ => none

def iExp (op : IOp) (x : VExp 64 Reg) (imm : VExp 64 Reg) : Option (VExp 64 Reg) :=
  match op with
  | .addi => some (.bin .add x imm)
  | .xori => some (.bin .xor x imm)
  | .ori => some (.bin .or x imm)
  | .andi => some (.bin .and x imm)
  | _ => none

def shExp (op : ShOp) (x : VExp 64 Reg) (n : BitVec 6) : Option (VExp 64 Reg) :=
  match op with
  | .slli => some (.bin .shl x (.lit (n.setWidth 64)))
  | .srli => some (.bin .lshr x (.lit (n.setWidth 64)))
  | .srai => some (.bin .ashr x (.lit (n.setWidth 64)))
  | _ => none

/-- A register write and the fall-through. -/
def alu (rd : NoCompiler.Reg) (e : Option (VExp 64 Reg)) (x : Opaque) (srcs : List NoCompiler.Reg) :
    List Op :=
  (match e with
   | some e => write rd e
   | none => writeOp rd x srcs) ++ [next]

def lower : Instr → Option (List Op)
  | .lui rd imm => some (write rd (.lit ((imm.setWidth 32 <<< 12).signExtend 64)) ++ [next])
  | .auipc rd imm =>
    some (write rd (.bin .add .pc (.lit ((imm.setWidth 32 <<< 12).signExtend 64))) ++ [next])
  | .jal rd off =>
    let t : VExp 64 Reg := .bin .add .pc (.lit (off.signExtend 64))
    some ([.guard (aligned4 t)] ++ write rd (.bin .add .pc (.lit 4)) ++ [.setPc t])
  | .jalr rd rs1 off =>
    -- the target is computed before `rd` is written (`rd` may be `rs1`)
    some ([.setReg none (.bin .and (eaExp rs1 off) (.lit (~~~1))), .guard (aligned4 (.reg none))] ++
      write rd (.bin .add .pc (.lit 4)) ++ [.setPc (.reg none), .setReg none (.lit 0)])
  | .branch op rs1 rs2 off =>
    let t : VExp 64 Reg := .bin .add .pc (.lit (off.signExtend 64))
    some [.ite (brCond op (readReg rs1) (readReg rs2)) [.guard (aligned4 t), .setPc t] [next]]
  | .load op rd rs1 off =>
    some (if rd = 0 then [.load none (acc op.width (ldSigned op)) (eaExp rs1 off), .setReg none (.lit 0), next]
          else [.load (some rd) (acc op.width (ldSigned op)) (eaExp rs1 off), next])
  | .store op rs1 rs2 off => some [.store (acc op.width false) (eaExp rs1 off) (readReg rs2), next]
  | .iop op rd rs1 imm =>
    some (alu rd (iExp op (readReg rs1) (imm64 imm)) (.i op (imm.signExtend 64)) [rs1])
  | .addiw rd rs1 imm => some (alu rd none (.addiw (imm.signExtend 64)) [rs1])
  | .shift op rd rs1 sh => some (alu rd (shExp op (readReg rs1) sh) (.sh op sh.toNat) [rs1])
  | .shiftw op rd rs1 sh => some (alu rd none (.shw op sh.toNat) [rs1])
  | .rop op rd rs1 rs2 => some (alu rd (rExp op (readReg rs1) (readReg rs2)) (.r op) [rs1, rs2])
  | .rwop op rd rs1 rs2 => some (alu rd none (.rw op) [rs1, rs2])
  | .uop op rd rs1 => some (alu rd none (.u op) [rs1])
  | .unimp => some [.guard (.not .tt)]
  | .ecall => some [.sys]

/-! ### Values -/

theorem rExp_eval {op : ROp} {e} (s : State) (rs1 rs2 : NoCompiler.Reg)
    (h : rExp op (readReg rs1) (readReg rs2) = some e) :
    e.eval (view s) = evalR op (s.reg rs1) (s.reg rs2) := by
  cases op <;> simp [rExp] at h <;> subst h <;>
    simp [VExp.eval, BinOp.eval, evalR, readReg, nat_and63]

theorem iExp_eval {op : IOp} {e} (s : State) (rs1 : NoCompiler.Reg) (imm : BitVec 12)
    (h : iExp op (readReg rs1) (imm64 imm) = some e) :
    e.eval (view s) = evalI op (s.reg rs1) (imm.signExtend 64) := by
  cases op <;> simp [iExp] at h <;> subst h <;> simp [VExp.eval, BinOp.eval, evalI, readReg, imm64]

theorem shExp_eval {op : ShOp} {e} (s : State) (rs1 : NoCompiler.Reg) (n : BitVec 6)
    (h : shExp op (readReg rs1) n = some e) :
    e.eval (view s) = evalSh op (s.reg rs1) n.toNat := by
  have hn : (n.setWidth 64).toNat = n.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans n.isLt (by decide))
  cases op <;> simp [shExp] at h <;> subst h <;> simp [VExp.eval, BinOp.eval, evalSh, readReg, hn]

theorem opaque_eval (x : Opaque) (s : State) (srcs : List NoCompiler.Reg) :
    (sem.opSem x ((srcs.map some).map (view s).reg) (view s).flags (view s).aux) =
      ([x.eval (srcs.map s.reg)], (view s).flags, (view s).aux) := by
  simp [sem, List.map_map, Function.comp_def]

theorem loadVal_acc (op : LdOp) (m : Word → Byte) (a : Word) :
    Shared.loadVal m (acc op.width (ldSigned op)) a = NoCompiler.loadVal op m a := by
  cases op <;> rfl

theorem brCond_eval (op : BrOp) (s : State) (rs1 rs2 : NoCompiler.Reg) :
    (brCond op (readReg rs1) (readReg rs2)).eval (view s) = evalBr op (s.reg rs1) (s.reg rs2) := by
  cases op <;> simp [brCond, CExp.eval, VExp.eval, evalBr, readReg, bne]

/-! ### Runs -/

/-- What a lowered run reads and writes, by instruction (on completion). -/
def evs (i : Instr) (s : State) : List (Ev 64) :=
  match i with
  | .load op _ rs1 off => if aligned (ea s rs1 off) op.width then [.rd (ea s rs1 off) op.width] else []
  | .store op rs1 _ off => if aligned (ea s rs1 off) op.width then [.wr (ea s rs1 off) op.width] else []
  | _ => []

/-- The outcome a lowered run must have: the RV64 step, viewed. -/
def outcome (i : Instr) (s : State) : Out 64 Reg Aux :=
  match i with
  | .ecall => .trap (view s)
  | i => (exec i s).elim .fault (fun s' => .ok (view s'))

/-- The state `ecall` hands to the environment (the system-call model, `Sys`). -/
def handoff : Instr → State → Option State
  | .ecall, s => some s
  | _, _ => none

theorem write_run (rd : NoCompiler.Reg) (e : VExp 64 Reg) (s : State) :
    MOp.run sem (write rd e) (view s) = (.ok (view (s.setReg rd (e.eval (view s)))), []) := by
  by_cases h : rd = 0
  · subst h; simp [write, State.setReg]
  · simp only [write, h, ite_false, MOp.run_cons, MOp.exec1, MOp.step, seqR, MOp.run_nil,
      view_setReg s rd _ h, List.append_nil]

theorem writeOp_run (rd : NoCompiler.Reg) (x : Opaque) (srcs : List NoCompiler.Reg) (s : State) :
    MOp.run sem (writeOp rd x srcs) (view s) =
      (.ok (view (s.setReg rd (x.eval (srcs.map s.reg)))), []) := by
  by_cases h : rd = 0
  · subst h; simp [writeOp, State.setReg]
  · have hop : MOp.exec1 sem (view s) (.opaque x [some rd] (srcs.map some)) =
        (.ok (view (s.setReg rd (x.eval (srcs.map s.reg)))), []) := by
      rw [← view_setReg s rd _ h]
      simp only [MOp.exec1, MOp.step]
      rw [opaque_eval]
      rfl
    simp only [writeOp, h, ite_false, MOp.run_cons, hop, seqR, MOp.run_nil, List.append_nil]

theorem then_next (r : Out 64 Reg Aux × List (Ev 64)) (s' : State) (h : r = (.ok (view s'), [])) :
    seqR r (MOp.run sem [next]) = (.ok (view (s'.setPc (s'.pc + 4))), []) := by
  subst h; simp only [seqR, next_run, List.nil_append]

theorem write_next_run (rd : NoCompiler.Reg) (e : VExp 64 Reg) (s : State) :
    MOp.run sem (write rd e ++ [next]) (view s) =
      (.ok (view ((s.setReg rd (e.eval (view s))).setPc (s.pc + 4))), []) := by
  rw [MOp.run_append, then_next _ _ (write_run rd e s), State.setReg_pc]

theorem writeOp_next_run (rd : NoCompiler.Reg) (x : Opaque) (srcs : List NoCompiler.Reg) (s : State) :
    MOp.run sem (writeOp rd x srcs ++ [next]) (view s) =
      (.ok (view ((s.setReg rd (x.eval (srcs.map s.reg))).setPc (s.pc + 4))), []) := by
  rw [MOp.run_append, then_next _ _ (writeOp_run rd x srcs s), State.setReg_pc]

theorem alu_run (rd : NoCompiler.Reg) (e : Option (VExp 64 Reg)) (x : Opaque)
    (srcs : List NoCompiler.Reg) (s : State) (v : Word)
    (he : ∀ e', e = some e' → e'.eval (view s) = v) (hx : e = none → x.eval (srcs.map s.reg) = v) :
    MOp.run sem (alu rd e x srcs) (view s) = (.ok (view ((s.setReg rd v).setPc (s.pc + 4))), []) := by
  cases e with
  | some e' => simp only [alu]; rw [write_next_run, he e' rfl]
  | none => simp only [alu]; rw [writeOp_next_run, hx rfl]

theorem MState_setReg_comm (m : MState 64 Reg Aux) (a b : Reg) (u v : Word) (h : a ≠ b) :
    (m.setReg a u).setReg b v = (m.setReg b v).setReg a u := by
  simp only [MState.setReg]
  congr 1
  funext r
  by_cases ha : r = a <;> by_cases hb : r = b <;> simp_all

theorem view_jump (s : State) (t : Word) :
    ({ (view s).setReg none t with pc := t }).setReg none 0 = view (s.setPc t) := by
  simp only [MState.setReg, view, State.setPc]
  congr 1
  funext r
  cases r <;> simp [State.reg]

theorem ite_pos {α : Type} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

theorem ite_neg {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  simp [h]

/-! ### One micro-operation at a time -/

section steps
variable (m m' : MState 64 Reg Aux) (ops : List Op)

theorem step_setReg (d : Reg) (e : VExp 64 Reg) :
    MOp.exec1 sem m (.setReg d e) = (.ok (m.setReg d (e.eval m)), []) := by
  simp only [MOp.exec1, MOp.step]

theorem step_setPc (e : VExp 64 Reg) :
    MOp.exec1 sem m (.setPc e) = (.ok { m with pc := e.eval m }, []) := by
  simp only [MOp.exec1, MOp.step]

theorem step_guard (c : CExp 64 Reg) :
    MOp.exec1 sem m (.guard c) = (if c.eval m then .ok m else .fault, []) := by
  simp only [MOp.exec1, MOp.step]

variable {m m' ops}

theorem run_ok {op : Op} {es} (h : MOp.exec1 sem m op = (.ok m', es)) :
    MOp.run sem (op :: ops) m = ((MOp.run sem ops m').1, es ++ (MOp.run sem ops m').2) := by
  rw [MOp.run_cons, h]; rfl

theorem run_ok_nil {op : Op} (h : MOp.exec1 sem m op = (.ok m', [])) :
    MOp.run sem (op :: ops) m = MOp.run sem ops m' := by
  rw [run_ok h]; simp

theorem run_fault {op : Op} {es} (h : MOp.exec1 sem m op = (.fault, es)) :
    MOp.run sem (op :: ops) m = (.fault, es) := by
  rw [MOp.run_cons, h]; rfl

end steps

theorem aligned4_eval (e : VExp 64 Reg) (m : MState 64 Reg Aux) :
    (aligned4 e).eval m = decide (aligned (e.eval m) 4) := by
  simp only [aligned4, CExp.eval, VExp.eval, BinOp.eval]
  by_cases h : aligned (e.eval m) 4
  · rw [decide_eq_true h]; exact beq_iff_eq.mpr ((and3_eq_zero _).mpr h)
  · rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr fun h' => h ((and3_eq_zero _).mp h')

theorem run_guard4_ok (e : VExp 64 Reg) (m : MState 64 Reg Aux) (ops : List Op)
    (h : aligned (e.eval m) 4) : MOp.run sem (.guard (aligned4 e) :: ops) m = MOp.run sem ops m := by
  apply run_ok_nil
  rw [step_guard, aligned4_eval, decide_eq_true h]; rfl

theorem run_guard4_fault (e : VExp 64 Reg) (m : MState 64 Reg Aux) (ops : List Op)
    (h : ¬ aligned (e.eval m) 4) : MOp.run sem (.guard (aligned4 e) :: ops) m = (.fault, []) := by
  apply run_fault
  rw [step_guard, aligned4_eval, decide_eq_false h]; rfl

theorem setReg_zero (s : State) (v : Word) : s.setReg 0 v = s := ite_pos rfl

theorem eaExp_eval (s : State) (rs1 : NoCompiler.Reg) (off : BitVec 12) :
    (eaExp rs1 off).eval (view s) = ea s rs1 off := rfl

/-- RV64 has no physical access check beyond alignment (the default `accessOk`). -/
@[simp] theorem sem_accessOk (a : Aux) (st : Bool) (x : Word) (n : Nat) : sem.accessOk a st x n = true := rfl

theorem step_load (s : State) (d : Reg) (w : Nat) (sg : Bool) (a : VExp 64 Reg)
    (ha : aligned (a.eval (view s)) w) :
    MOp.exec1 sem (view s) (.load d (acc w sg) a) =
      (.ok ((view s).setReg d (Shared.loadVal s.mem (acc w sg) (a.eval (view s)))),
        [.rd (a.eval (view s)) w]) := by
  simp only [MOp.exec1, MOp.step, sem_accessOk, Bool.true_and, decide_eq_true_eq]
  split
  · rfl
  · rename_i h; exact absurd ha h

theorem step_load_fault (s : State) (d : Reg) (w : Nat) (sg : Bool) (a : VExp 64 Reg)
    (ha : ¬ aligned (a.eval (view s)) w) :
    MOp.exec1 sem (view s) (.load d (acc w sg) a) = (.fault, []) := by
  simp only [MOp.exec1, MOp.step, sem_accessOk, Bool.true_and, decide_eq_true_eq]
  split
  · rename_i h; exact absurd h ha
  · rfl

theorem step_store (s : State) (w : Nat) (a v : VExp 64 Reg) (ha : aligned (a.eval (view s)) w) :
    MOp.exec1 sem (view s) (.store (acc w false) a v) =
      (.ok (view (s.setMem (writeLE s.mem (a.eval (view s)) (v.eval (view s)).toNat w))),
        [.wr (a.eval (view s)) w]) := by
  simp only [MOp.exec1, MOp.step, sem_accessOk, Bool.true_and, decide_eq_true_eq]
  split
  · rfl
  · rename_i h; exact absurd ha h

theorem step_store_fault (s : State) (w : Nat) (a v : VExp 64 Reg)
    (ha : ¬ aligned (a.eval (view s)) w) :
    MOp.exec1 sem (view s) (.store (acc w false) a v) = (.fault, []) := by
  simp only [MOp.exec1, MOp.step, sem_accessOk, Bool.true_and, decide_eq_true_eq]
  split
  · rename_i h; exact absurd h ha
  · rfl

theorem outcome_some {i : Instr} {s s' : State} (h : exec i s = some s') : outcome i s = .ok (view s') := by
  cases i <;> simp [outcome, h]
  case ecall => simp [exec_ecall] at h

theorem outcome_none {i : Instr} {s : State} (h : exec i s = none) (hi : i ≠ .ecall := by simp) :
    outcome i s = .fault := by
  cases i <;> simp [outcome, h]
  case ecall => exact hi rfl

set_option maxHeartbeats 1000000 in
/-- Every lowered run: the RV64 step's outcome, and the accesses `evs`. -/
theorem lower_run (i : Instr) (ops : List Op) (s : State) (hl : lower i = some ops) :
    MOp.run sem ops (view s) = (outcome i s, evs i s) := by
  cases i <;> simp only [lower, Option.some.injEq, reduceCtorEq] at hl <;> subst hl
  case ecall => simp [MOp.run_cons, MOp.exec1, MOp.step, seqR, outcome, evs]
  case lui rd imm =>
    rw [write_next_run]; simp [outcome, evs, exec, VExp.eval]
  case auipc rd imm =>
    rw [write_next_run]; simp [outcome, evs, exec, VExp.eval, BinOp.eval]
  case iop op rd rs1 imm =>
    rw [alu_run rd _ _ _ s (evalI op (s.reg rs1) (imm.signExtend 64)) (fun e h => iExp_eval s rs1 imm h)
      (fun _ => by simp [Opaque.eval])]
    simp [outcome, evs, exec]
  case addiw rd rs1 imm =>
    rw [alu_run rd none _ _ s (sext32 (s.reg rs1 + imm.signExtend 64)) (by simp) (fun _ => by simp [Opaque.eval])]
    simp [outcome, evs, exec]
  case shift op rd rs1 sh =>
    rw [alu_run rd _ _ _ s (evalSh op (s.reg rs1) sh.toNat) (fun e h => shExp_eval s rs1 sh h)
      (fun _ => by simp [Opaque.eval])]
    simp [outcome, evs, exec]
  case shiftw op rd rs1 sh =>
    rw [alu_run rd none _ _ s (evalShW op (s.reg rs1) sh.toNat) (by simp) (fun _ => by simp [Opaque.eval])]
    simp [outcome, evs, exec]
  case rop op rd rs1 rs2 =>
    rw [alu_run rd _ _ _ s (evalR op (s.reg rs1) (s.reg rs2)) (fun e h => rExp_eval s rs1 rs2 h)
      (fun _ => by simp [Opaque.eval])]
    simp [outcome, evs, exec]
  case rwop op rd rs1 rs2 =>
    rw [alu_run rd none _ _ s (evalRW op (s.reg rs1) (s.reg rs2)) (by simp) (fun _ => by simp [Opaque.eval])]
    simp [outcome, evs, exec]
  case uop op rd rs1 =>
    rw [alu_run rd none _ _ s (evalU op (s.reg rs1)) (by simp) (fun _ => by simp [Opaque.eval])]
    simp [outcome, evs, exec]
  case unimp =>
    simp [MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, seqR, outcome, evs, exec]
  case store op rs1 rs2 off =>
    by_cases ha : aligned (ea s rs1 off) op.width
    · have hx : exec (.store op rs1 rs2 off) s =
          some ((s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc (s.pc + 4)) := by
        unfold exec; exact ite_pos ha
      rw [run_ok (step_store s op.width (eaExp rs1 off) (readReg rs2) ha), next_run, outcome_some hx,
        show evs (.store op rs1 rs2 off) s = [.wr (ea s rs1 off) op.width] from ite_pos ha]
      rfl
    · have hx : exec (.store op rs1 rs2 off) s = none := by unfold exec; exact ite_neg ha
      rw [run_fault (step_store_fault s op.width (eaExp rs1 off) (readReg rs2) ha), outcome_none hx,
        show evs (.store op rs1 rs2 off) s = [] from ite_neg ha]
  case load op rd rs1 off =>
    by_cases ha : aligned (ea s rs1 off) op.width
    · have hx : exec (.load op rd rs1 off) s =
          some ((s.setReg rd (NoCompiler.loadVal op s.mem (ea s rs1 off))).setPc (s.pc + 4)) := by
        unfold exec; exact ite_pos ha
      rw [outcome_some hx, show evs (.load op rd rs1 off) s = [.rd (ea s rs1 off) op.width] from ite_pos ha]
      by_cases h0 : rd = 0
      · have hl := step_load s none op.width (ldSigned op) (eaExp rs1 off) ha
        rw [eaExp_eval, loadVal_acc] at hl
        subst h0
        simp only [ite_true]
        rw [run_ok hl, run_ok_nil (step_setReg _ _ _), show VExp.eval _ (.lit (0 : Word)) = 0 from rfl,
          view_clear, next_run, setReg_zero]
        rfl
      · have hl := step_load s (some rd) op.width (ldSigned op) (eaExp rs1 off) ha
        rw [eaExp_eval, loadVal_acc] at hl
        simp only [h0, ite_false]
        rw [view_setReg s rd _ h0] at hl
        rw [run_ok hl, next_run]
        simp only [State.setReg_pc, List.append_nil]
    · have hx : exec (.load op rd rs1 off) s = none := by unfold exec; exact ite_neg ha
      rw [outcome_none hx, show evs (.load op rd rs1 off) s = [] from ite_neg ha]
      by_cases h0 : rd = 0 <;> simp only [h0, ite_true, ite_false] <;>
        exact run_fault (step_load_fault s _ op.width (ldSigned op) (eaExp rs1 off) ha)
  case branch op rs1 rs2 off =>
    have hc := brCond_eval op s rs1 rs2
    by_cases hb : evalBr op (s.reg rs1) (s.reg rs2) = true
    · by_cases ha : aligned (s.pc + off.signExtend 64) 4
      · have ha' := (and3_eq_zero _).mpr ha
        simp [MOp.run_cons, MOp.exec1, hc, hb, MOp.step, seqR, aligned4, CExp.eval, VExp.eval, BinOp.eval,
          ha', outcome, evs, exec, jumpTo, ha]
        rfl
      · have ha' : ¬ (s.pc + off.signExtend 64 &&& 3#64 = 0#64) := fun h => ha ((and3_eq_zero _).mp h)
        simp [MOp.run_cons, MOp.exec1, hc, hb, MOp.step, seqR, aligned4, CExp.eval, VExp.eval, BinOp.eval,
          ha', outcome, evs, exec, jumpTo, ha]
    · simp [MOp.run_cons, MOp.exec1, hc, hb, MOp.step, seqR, next, VExp.eval, BinOp.eval,
        outcome, evs, exec]
      rfl
  case jal rd off =>
    have hx : exec (.jal rd off) s = jumpTo (s.setReg rd (s.pc + 4)) (s.pc + off.signExtend 64) := by
      unfold exec; rfl
    simp only [List.cons_append, List.nil_append, evs]
    by_cases ha : aligned (s.pc + off.signExtend 64) 4
    · rw [run_guard4_ok (.bin .add .pc (.lit (off.signExtend 64))) (view s) _ ha, outcome_some (hx.trans (ite_pos ha))]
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
    · rw [run_guard4_fault (.bin .add .pc (.lit (off.signExtend 64))) (view s) _ ha,
        outcome_none (hx.trans (ite_neg ha))]
  case jalr rd rs1 off =>
    let t := (s.reg rs1 + off.signExtend 64) &&& ~~~1#64
    have hx : exec (.jalr rd rs1 off) s = jumpTo (s.setReg rd (s.pc + 4)) t := by
      unfold exec; rfl
    simp only [List.cons_append, List.nil_append, evs]
    rw [run_ok_nil (step_setReg _ _ _)]
    have ht : (VExp.bin .and (eaExp rs1 off) (.lit (~~~1)) : VExp 64 Reg).eval (view s) = t := rfl
    rw [ht]
    have hreg : ((view s).setReg none t).reg none = t := by simp [MState.setReg]
    by_cases ha : aligned t 4
    · rw [run_guard4_ok _ _ _ (by simpa [VExp.eval, hreg] using ha), outcome_some (hx.trans (ite_pos ha))]
      have hw : ∀ v, ((view s).setReg none t).setReg (some rd) v =
          if rd = 0 then ((view s).setReg none t).setReg (some rd) v
          else (view (s.setReg rd v)).setReg none t := by
        intro v; split
        · rfl
        · rename_i h0
          rw [MState_setReg_comm _ _ _ _ _ (by simp), view_setReg s rd _ h0]
      by_cases h0 : rd = 0
      · subst h0
        simp only [write, ite_true, List.nil_append]
        rw [run_ok_nil (step_setPc _ _), run_ok_nil (step_setReg _ _ _), MOp.run_nil, setReg_zero]
        simp only [VExp.eval, hreg]
        rw [← view_jump]
      · simp only [write, h0, ite_false, List.singleton_append]
        rw [run_ok_nil (step_setReg _ _ _)]
        have hpc : ((view s).setReg none t).pc = s.pc := rfl
        simp only [VExp.eval, BinOp.eval, hpc]
        rw [hw, ite_neg h0, run_ok_nil (step_setPc _ _), run_ok_nil (step_setReg _ _ _), MOp.run_nil]
        have hreg2 : ((view (s.setReg rd (s.pc + 4))).setReg none t).reg none = t := by
          simp [MState.setReg]
        simp only [VExp.eval, hreg2]
        rw [view_jump]
    · rw [run_guard4_fault _ _ _ (by simpa [VExp.eval, hreg] using ha),
        outcome_none (hx.trans (ite_neg ha))]

/-! ### The lowering as the shared obligation -/

theorem instrOk_iff (i : Instr) (ops : List Op) (s : State) (P : Perm) (hl : lower i = some ops)
    (hnf : (outcome i s) ≠ .fault) :
    InstrOk P i s ↔ (∀ e ∈ evs i s, e.allowedBy P) ∧ ∀ t, handoff i s = some t → SysOk P t := by
  cases i <;> simp only [lower, reduceCtorEq] at hl
  case ecall => simp [InstrOk, evs, handoff]
  case load op rd rs1 off =>
    by_cases ha : aligned (ea s rs1 off) op.width
    · simp [InstrOk, evs, ha, Ev.allowedBy, handoff]
    · exfalso; apply hnf; simp [outcome, exec, ea] at ha ⊢; simp [ha]
  case store op rs1 rs2 off =>
    by_cases ha : aligned (ea s rs1 off) op.width
    · simp [InstrOk, evs, ha, Ev.allowedBy, handoff]
    · exfalso; apply hnf; simp [outcome, exec, ea] at ha ⊢; simp [ha]
  all_goals simp [InstrOk, evs, handoff]

theorem outcome_toOption (i : Instr) (s : State) : (outcome i s).toOption = (exec i s).map view := by
  cases i
  case ecall => simp [outcome, exec_ecall, Out.toOption]
  all_goals (simp only [outcome]; cases exec _ s <;> rfl)

theorem outcome_handoff (i : Instr) (s : State) : (outcome i s).handoff = (handoff i s).map view := by
  cases i
  case ecall => simp [outcome, handoff, Out.handoff]
  all_goals (simp only [outcome, handoff]; cases exec _ s <;> rfl)

def isa : IsaLowering 64 where
  State := State
  Instr := Instr
  R := Reg
  X := Opaque
  A := Aux
  I := sem
  view := view
  unview := unview
  unview_view := unview_view
  exec := exec
  InstrOk := InstrOk
  handoff := handoff
  handoffOk := SysOk
  lower := lower
  lower_exact := by
    intro i ops s hl
    rw [lower_run i ops s hl, outcome_toOption]
  lower_access := by
    intro i ops s P hl hnf
    rw [lower_run i ops s hl] at hnf ⊢
    exact instrOk_iff i ops s P hl hnf
  lower_sys := by
    intro i ops s hl
    rw [lower_run i ops s hl, outcome_handoff]

end NoCompiler.RV64.Lower
