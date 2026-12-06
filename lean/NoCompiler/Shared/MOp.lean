import NoCompiler.Shared.Mem

/-!
Layer 1 of `docs/implementation/layered-soundness.md` §2: the shared micro-operation language and the
per-ISA lowering obligation.

An ISA lowers each instruction to a list of `MOp w R X`, run on `MState w R A` by the exact,
deterministic `MOp.run`, which also returns the access trace. `IsaLowering` is the whole ISA
obligation: an injective view of the ISA state, and for every lowered instruction

1. `lower_exact`: the ISA step *is* the lowered run (success and failure, both directions);
2. `lower_access`: the ISA permission judgement for a nonfaulting run accounts for the trace
   and the environment permission at any handoff;
3. `lower_sys`: a trap reached by the run hands exactly the ISA's state to the environment.

The checkers' transfer functions are proved against `MOp.run` once; the consequences of
1–3 that they need (`IsaLowering.exec_of_run_ok`, `exec_none_iff`, `safe_iff`) are proved here
once. This file states what instructions do, never why a checker is right.
-/
namespace NoCompiler.Shared

/-! ### Expressions -/

inductive BinOp
  | add | sub | mul | udiv | sdiv | and | or | xor | shl | lshr | ashr
  deriving DecidableEq, Repr

def BinOp.eval {w : Nat} : BinOp → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .udiv, a, b => a / b
  | .sdiv, a, b => a.sdiv b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b.toNat
  | .lshr, a, b => a >>> b.toNat
  | .ashr, a, b => a.sshiftRight b.toNat

/-- The flags. `q` is ARMv7E-M's sticky saturation flag (false elsewhere). -/
structure Flags where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  q : Bool := false
  deriving DecidableEq, Repr

inductive FlagBit | n | z | c | v | q
  deriving DecidableEq, Repr

def Flags.get (f : Flags) : FlagBit → Bool
  | .n => f.n | .z => f.z | .c => f.c | .v => f.v | .q => f.q

/-- Pure bit-vector expressions over registers, pc and flags. -/
inductive VExp (w : Nat) (R : Type) where
  | lit (v : BitVec w)
  | reg (r : R)
  | pc
  | bin (op : BinOp) (a b : VExp w R)
  | not (a : VExp w R)
  /-- Interpret the low `bits` as an unsigned value in the machine width. -/
  | zext (bits : Nat) (a : VExp w R)
  /-- Interpret the low `bits` as a signed value in the machine width. -/
  | sext (bits : Nat) (a : VExp w R)
  /-- `1` if the flag is set, else `0` (carry-in, `cset`). -/
  | flag (f : FlagBit)
  deriving DecidableEq

/-- Conditions. -/
inductive CExp (w : Nat) (R : Type) where
  | tt
  | eq (a b : VExp w R)
  | ult (a b : VExp w R)
  | slt (a b : VExp w R)
  | flag (f : FlagBit)
  | not (c : CExp w R)
  | and (c d : CExp w R)
  | or (c d : CExp w R)
  deriving DecidableEq

/-- How an instruction sets the flags. -/
inductive FlagExp (w : Nat) (R : Type) where
  /-- NZCV of `AddWithCarry a b cin` (`Shared.awc`); `q` unchanged. -/
  | awc (a b : VExp w R) (cin : CExp w R)
  /-- AddWithCarry at the operand width, retaining the existing Q flag. -/
  | awcN (bits : Nat) (a b : VExp w R) (cin : CExp w R)
  /-- N, Z of the value; C from the condition; V, Q unchanged (logical ops, shifts). -/
  | nzc (v : VExp w R) (c : CExp w R)
  /-- Explicit flags (`msr`, `ccmp` defaults). -/
  | set (n z c v : CExp w R)

/-- One memory access. Little-endian for every ISA (`Shared.readLE`/`writeLE`). -/
structure Access where
  bytes : Nat
  /-- The alignment the ISA requires; a misaligned access faults. `1`: none. -/
  align : Nat := 1
  /-- Sign-extend a load to the register width. -/
  signed : Bool := false
  deriving DecidableEq, Repr

inductive MOp (w : Nat) (R X : Type) where
  | setReg (d : R) (e : VExp w R)
  | load (d : R) (acc : Access) (a : VExp w R)
  | store (acc : Access) (a : VExp w R) (v : VExp w R)
  | setFlags (f : FlagExp w R)
  | setPc (t : VExp w R)
  | branch (c : CExp w R) (t : VExp w R)
  /-- The ISA faults unless `c` (e.g. SP alignment after C2). -/
  | guard (c : CExp w R)
  /-- `ds := (I.opSem x) (values of srcs, flags, aux)`, the ISA's own concrete function. -/
  | opaque (x : X) (ds : List R) (srcs : List R)
  /-- Hand the state to the ISA's environment. -/
  | sys
  /-- `c ? t : e`, e.g. IT-block conditional execution (the condition computed by an `opaque`
      into a temporary register). -/
  | ite (c : CExp w R) (t e : List (MOp w R X))

/-! ### States and the run -/

structure MState (w : Nat) (R A : Type) where
  reg : R → BitVec w
  mem : BitVec w → Byte
  flags : Flags
  pc : BitVec w
  /-- ISA-local state (ITSTATE, exit status, the environment's trace) so `view` is injective. -/
  aux : A

inductive Out (w : Nat) (R A : Type) where
  | ok (s : MState w R A)
  | fault
  /-- Stopped at `sys`, in this state. -/
  | trap (s : MState w R A)

def Out.toOption {w : Nat} {R A : Type} : Out w R A → Option (MState w R A)
  | .ok s => some s
  | .fault => none
  | .trap _ => none

/-- The state to pass to the environment when execution reaches a system operation. -/
def Out.handoff {w : Nat} {R A : Type} : Out w R A → Option (MState w R A)
  | .trap s => some s
  | .ok _ | .fault => none

/-- An attempted access of the run: `n` bytes read or written from `a`. -/
inductive Ev (w : Nat)
  | rd (a : BitVec w) (n : Nat)
  | wr (a : BitVec w) (n : Nat)
  deriving DecidableEq, Repr

def Ev.allowedBy {w : Nat} (P : Perm w) : Ev w → Prop
  | .rd a n => P.canRead a n
  | .wr a n => P.canWrite a n

theorem Ev.allowedBy_mono {P Q : Perm w} (h : P.le Q) {e : Ev w}
    (he : e.allowedBy P) : e.allowedBy Q := by
  cases e with
  | rd => exact Perm.canRead_mono h he
  | wr => exact Perm.canWrite_mono h he

/-- ISA-local opaque operations and physical memory effects. -/
structure OpSem (w : Nat) (R X A : Type) where
  opSem : X → List (BitVec w) → Flags → A → List (BitVec w) × Flags × A
  /-- Physical permission at the evaluated address. Pass `true` for a store. -/
  accessOk : A → Bool → BitVec w → Nat → Bool := fun _ _ _ _ => true
  /-- Update memory metadata only after a successful store. Addresses wrap at width `w`. -/
  storeAux : A → BitVec w → Nat → A := fun aux _ _ => aux

variable {w : Nat} {R X A : Type} [DecidableEq R]

namespace MState
variable (s : MState w R A)

def setReg (d : R) (v : BitVec w) : MState w R A :=
  { s with reg := fun r => if r = d then v else s.reg r }

end MState

def MState.setRegs : MState w R A → List R → List (BitVec w) → MState w R A
  | s, d :: ds, v :: vs => MState.setRegs (s.setReg d v) ds vs
  | s, _, _ => s

def VExp.eval (s : MState w R A) : VExp w R → BitVec w
  | .lit v => v
  | .reg r => s.reg r
  | .pc => s.pc
  | .bin op a b => op.eval (a.eval s) (b.eval s)
  | .not a => ~~~(a.eval s)
  | .zext bits a => ((a.eval s).setWidth bits).setWidth w
  | .sext bits a => ((a.eval s).setWidth bits).signExtend w
  | .flag f => if s.flags.get f then 1 else 0

def CExp.eval (s : MState w R A) : CExp w R → Bool
  | .tt => true
  | .eq a b => a.eval s == b.eval s
  | .ult a b => (a.eval s).ult (b.eval s)
  | .slt a b => (a.eval s).slt (b.eval s)
  | .flag f => s.flags.get f
  | .not c => !c.eval s
  | .and c d => c.eval s && d.eval s
  | .or c d => c.eval s || d.eval s

/-- `AddWithCarry` at width `w`, as `Shared.awc` (`Shared/Flags`) computes it: the result, N,
    Z, C, V. Restated here so this file depends only on `Shared/Mem`; `Shared.Flags.awc_eq`
    relates the two. -/
def awcFlags (x y : BitVec w) (cin : Bool) : Flags → Flags := fun f =>
  let c : Nat := if cin then 1 else 0
  let res : BitVec w := BitVec.ofNat w (x.toNat + y.toNat + c)
  { f with n := res.msb, z := res == 0#w, c := decide (2 ^ w ≤ x.toNat + y.toNat + c),
           v := decide (res.toInt ≠ x.toInt + y.toInt + (c : Int)) }

def FlagExp.eval (s : MState w R A) : FlagExp w R → Flags
  | .awc a b cin => awcFlags (a.eval s) (b.eval s) (cin.eval s) s.flags
  | .awcN bits a b cin =>
    awcFlags ((a.eval s).setWidth bits) ((b.eval s).setWidth bits) (cin.eval s) s.flags
  | .nzc v c => { s.flags with n := (v.eval s).msb, z := v.eval s == 0#w, c := c.eval s }
  | .set n z c v => { s.flags with n := n.eval s, z := z.eval s, c := c.eval s, v := v.eval s }

/-- A `k`-byte load at `a`, extended to `w` bits. -/
def loadVal (m : BitVec w → Byte) (acc : Access) (a : BitVec w) : BitVec w :=
  let v := readLE m a acc.bytes
  if acc.signed then (BitVec.ofNat (8 * acc.bytes) v).signExtend w else BitVec.ofNat w v

/-- One micro-operation: the outcome and the accesses it attempted. -/
def MOp.step (I : OpSem w R X A) (s : MState w R A) : MOp w R X → Out w R A × List (Ev w)
  | .setReg d e => (.ok (s.setReg d (e.eval s)), [])
  | .load d acc a =>
    let addr := a.eval s
    if I.accessOk s.aux false addr acc.bytes && decide (addr.toNat % acc.align = 0) then
      (.ok (s.setReg d (loadVal s.mem acc addr)), [.rd addr acc.bytes])
    else (.fault, [.rd addr acc.bytes])
  | .store acc a v =>
    let addr := a.eval s
    if I.accessOk s.aux true addr acc.bytes && decide (addr.toNat % acc.align = 0) then
      (.ok { s with mem := writeLE s.mem addr (v.eval s).toNat acc.bytes
                    aux := I.storeAux s.aux addr acc.bytes }, [.wr addr acc.bytes])
    else (.fault, [.wr addr acc.bytes])
  | .setFlags f => (.ok { s with flags := f.eval s }, [])
  | .setPc t => (.ok { s with pc := t.eval s }, [])
  | .branch c t => (.ok (if c.eval s then { s with pc := t.eval s } else s), [])
  | .guard c => (if c.eval s then .ok s else .fault, [])
  | .opaque x ds srcs =>
    let r := I.opSem x (srcs.map s.reg) s.flags s.aux
    (.ok { s.setRegs ds r.1 with flags := r.2.1, aux := r.2.2 }, [])
  | .sys => (.trap s, [])
  | .ite .. => (.ok s, [])  -- run by `MOp.run`

/-- Run `k` after `r` if `r` succeeded; the accesses in order. -/
def seqR (r : Out w R A × List (Ev w)) (k : MState w R A → Out w R A × List (Ev w)) :
    Out w R A × List (Ev w) :=
  match r with
  | (.ok s', es) => ((k s').1, es ++ (k s').2)
  | (o, es) => (o, es)

mutual
/-- One micro-operation, `ite` included. -/
def MOp.exec1 (I : OpSem w R X A) (s : MState w R A) : MOp w R X → Out w R A × List (Ev w)
  | .ite c t e => if c.eval s then MOp.run I t s else MOp.run I e s
  | op => MOp.step I s op

/-- The run: in order, stopping at the first fault or `sys`; the accesses in order. -/
def MOp.run (I : OpSem w R X A) : List (MOp w R X) → MState w R A → Out w R A × List (Ev w)
  | [], s => (.ok s, [])
  | op :: ops, s => seqR (MOp.exec1 I s op) (MOp.run I ops)
end

@[simp] theorem MOp.run_nil (I : OpSem w R X A) (s : MState w R A) :
    MOp.run I [] s = (.ok s, []) := by simp [MOp.run]

theorem MOp.run_cons (I : OpSem w R X A) (op : MOp w R X) (ops : List (MOp w R X))
    (s : MState w R A) : MOp.run I (op :: ops) s = seqR (MOp.exec1 I s op) (MOp.run I ops) := by
  simp [MOp.run]

omit [DecidableEq R] in
theorem seqR_assoc (r : Out w R A × List (Ev w)) (k₁ k₂ : MState w R A → Out w R A × List (Ev w)) :
    seqR (seqR r k₁) k₂ = seqR r (fun s => seqR (k₁ s) k₂) := by
  rcases r with ⟨o, es⟩
  cases o with
  | ok s =>
    simp only [seqR]
    rcases k₁ s with ⟨o', es'⟩
    cases o' <;> simp
  | fault => rfl
  | trap s => rfl

theorem MOp.run_append (I : OpSem w R X A) :
    ∀ (ops₁ ops₂ : List (MOp w R X)) (s : MState w R A),
      MOp.run I (ops₁ ++ ops₂) s = seqR (MOp.run I ops₁ s) (MOp.run I ops₂)
  | [], ops₂, s => by
    simp only [List.nil_append, MOp.run_nil, seqR, List.nil_append]
  | op :: ops₁, ops₂, s => by
    rw [List.cons_append, MOp.run_cons, MOp.run_cons, seqR_assoc]
    congr 1; funext s'; exact MOp.run_append I ops₁ ops₂ s'

/-! ### The per-ISA obligation -/

/-- An ISA's lowering to micro-operations, with the exact correspondence (§2.2). -/
structure IsaLowering (w : Nat) where
  State : Type
  Instr : Type
  R : Type
  X : Type
  A : Type
  [decR : DecidableEq R]
  I : OpSem w R X A
  view : State → MState w R A
  unview : MState w R A → State
  /-- `unview` is a left inverse (temporaries of the lowering make `view` not onto; a run's
      final state is in the image by `lower_exact`). -/
  unview_view : ∀ s, unview (view s) = s
  /-- The ISA's own (trusted) semantics for ordinary completion. -/
  exec : Instr → State → Option State
  /-- The ISA's permission judgement for one instruction. -/
  InstrOk : Perm w → Instr → State → Prop
  /-- The ISA state passed to the environment before an external step, if reached. -/
  handoff : Instr → State → Option State
  /-- Permission required by the environment at the state passed to it. -/
  handoffOk : Perm w → State → Prop := fun _ _ => True
  lower : Instr → Option (List (MOp w R X))
  /-- (1) exact, both directions, success and failure. -/
  lower_exact : ∀ i ops s, lower i = some ops →
    (exec i s).map view = (@MOp.run w R X A decR I ops (view s)).1.toOption
  /-- (2) On completion or handoff, the ISA's permission judgement covers the observed
      micro-op trace and any permissions required at the handoff. -/
  lower_access : ∀ i ops s P, lower i = some ops →
    (@MOp.run w R X A decR I ops (view s)).1 ≠ .fault →
    (InstrOk P i s ↔ (∀ e ∈ (@MOp.run w R X A decR I ops (view s)).2, e.allowedBy P) ∧
      ∀ t, handoff i s = some t → handoffOk P t)
  /-- (3) exact correspondence of the state handed to the environment. The run follows
      the chosen branches of nested conditionals and stops at the first trap or fault. -/
  lower_sys : ∀ i ops s, lower i = some ops →
    (handoff i s).map view = (@MOp.run w R X A decR I ops (view s)).1.handoff

namespace IsaLowering
variable (L : IsaLowering w)

/-- The lowered run of `i` at `s`. -/
def runAt (_i : L.Instr) (ops : List (MOp w L.R L.X)) (s : L.State) :
    Out w L.R L.A × List (Ev w) :=
  @MOp.run w L.R L.X L.A L.decR L.I ops (L.view s)

/-- Check a transfer only when the instruction has a lowering. -/
def checkTransfer (i : L.Instr) (check : List (MOp w L.R L.X) → Bool) : Bool :=
  (L.lower i).any check

theorem checkTransfer_sound {i : L.Instr} {check : List (MOp w L.R L.X) → Bool}
    (h : L.checkTransfer i check = true) :
    ∃ ops, L.lower i = some ops ∧ check ops = true := by
  cases hl : L.lower i with
  | none => simp [checkTransfer, hl] at h
  | some ops => exact ⟨ops, rfl, by simpa [checkTransfer, hl] using h⟩

/-- The lowered run succeeds with `m`: the ISA step exists and is `unview m`. -/
theorem exec_of_run_ok {i : L.Instr} {ops} {s : L.State} {m : MState w L.R L.A}
    (hl : L.lower i = some ops) (hr : (L.runAt i ops s).1 = .ok m) :
    L.exec i s = some (L.unview m) := by
  have h := L.lower_exact i ops s hl
  unfold runAt at hr
  rw [hr] at h
  simp only [Out.toOption] at h
  cases he : L.exec i s with
  | none => rw [he] at h; cases h
  | some s' =>
    rw [he] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h, L.unview_view]

/-- The ISA step is `none` exactly when the lowered run faults or stops at `sys`. -/
theorem exec_none_iff {i : L.Instr} {ops} {s : L.State} (hl : L.lower i = some ops) :
    L.exec i s = none ↔ (L.runAt i ops s).1.toOption = none := by
  have h := L.lower_exact i ops s hl
  unfold runAt
  rw [← h]
  cases L.exec i s <;> simp

/-- The ISA step result, viewed, is the run's. -/
theorem exec_view {i : L.Instr} {ops} {s s' : L.State} (hl : L.lower i = some ops)
    (he : L.exec i s = some s') : (L.runAt i ops s).1.toOption = some (L.view s') := by
  have h := L.lower_exact i ops s hl
  unfold runAt
  rw [← h, he]; rfl

/-- An ordinary ISA successor is exactly the completion of its lowered run. -/
theorem run_ok_of_exec {i : L.Instr} {ops} {s t : L.State} (hl : L.lower i = some ops)
    (he : L.exec i s = some t) : (L.runAt i ops s).1 = .ok (L.view t) := by
  have hv := L.exec_view hl he
  cases ho : (L.runAt i ops s).1 <;> simp_all [Out.toOption]

/-- A state given to the environment is exactly the trap result of its lowered run. -/
theorem run_trap_of_handoff {i : L.Instr} {ops} {s t : L.State} (hl : L.lower i = some ops)
    (he : L.handoff i s = some t) : (L.runAt i ops s).1 = .trap (L.view t) := by
  have hv := L.lower_sys i ops s hl
  change (L.handoff i s).map L.view = (L.runAt i ops s).1.handoff at hv
  rw [he] at hv
  cases ho : (L.runAt i ops s).1 <;> simp_all [Out.handoff]

/-- A trap hands the corresponding ISA state to the environment. -/
theorem handoff_of_run_trap {i : L.Instr} {ops} {s : L.State} {m : MState w L.R L.A}
    (hl : L.lower i = some ops) (hr : (L.runAt i ops s).1 = .trap m) :
    L.handoff i s = some (L.unview m) := by
  have h := L.lower_sys i ops s hl
  unfold runAt at hr
  rw [hr] at h
  cases hh : L.handoff i s with
  | none => simp [hh, Out.handoff] at h
  | some s' =>
    simp only [hh, Option.map_some, Out.handoff, Option.some.injEq] at h
    rw [← h, L.unview_view]

/-- Ordinary completion has no environment permission obligation. -/
theorem lower_access_ok {i : L.Instr} {ops} {s : L.State} {m : MState w L.R L.A}
    (P : Perm w) (hl : L.lower i = some ops) (hr : (L.runAt i ops s).1 = .ok m) :
    L.InstrOk P i s ↔ ∀ e ∈ (L.runAt i ops s).2, e.allowedBy P := by
  have hnone : L.handoff i s = none := by
    have hs := L.lower_sys i ops s hl
    unfold runAt at hr
    rw [hr] at hs
    cases ho : L.handoff i s <;> simp [ho, Out.handoff] at hs ⊢
  have hnf : (L.runAt i ops s).1 ≠ .fault := by simp [hr]
  rw [L.lower_access i ops s P hl hnf, hnone]
  simp [runAt]

/-- An ordinary lowered step remains permitted under a larger permission. -/
theorem instrOk_mono_of_exec {i : L.Instr} {ops} {s t : L.State} {P Q : Perm w}
    (hl : L.lower i = some ops) (he : L.exec i s = some t) (hPQ : P.le Q)
    (hp : L.InstrOk P i s) : L.InstrOk Q i s := by
  have hr := L.run_ok_of_exec hl he
  exact (L.lower_access_ok Q hl hr).mpr fun e hex =>
    Ev.allowedBy_mono hPQ ((L.lower_access_ok P hl hr).mp hp e hex)

/-- A trap requires permissions for the trace and for the state given to the environment. -/
theorem lower_access_trap {i : L.Instr} {ops} {s : L.State} {m : MState w L.R L.A}
    (P : Perm w) (hl : L.lower i = some ops) (hr : (L.runAt i ops s).1 = .trap m) :
    L.InstrOk P i s ↔ (∀ e ∈ (L.runAt i ops s).2, e.allowedBy P) ∧
      L.handoffOk P (L.unview m) := by
  have hnf : (L.runAt i ops s).1 ≠ .fault := by simp [hr]
  rw [L.lower_access i ops s P hl hnf, L.handoff_of_run_trap hl hr]
  simp [runAt]

/-- A fault has neither an ordinary successor nor an environment handoff. -/
theorem run_fault_iff {i : L.Instr} {ops} {s : L.State} (hl : L.lower i = some ops) :
    (L.runAt i ops s).1 = .fault ↔ L.exec i s = none ∧ L.handoff i s = none := by
  have hex := L.exec_none_iff (s := s) hl
  have hsys := L.lower_sys i ops s hl
  change (L.handoff i s).map L.view = (L.runAt i ops s).1.handoff at hsys
  have hn : L.handoff i s = none ↔ (L.runAt i ops s).1.handoff = none := by
    rw [← hsys]
    cases L.handoff i s <;> simp
  rw [hex, hn]
  cases (L.runAt i ops s).1 <;> simp [Out.toOption, Out.handoff]

/-- Safety of one step, as the checkers prove it: every access of the lowered run allowed and
    the run not faulting. -/
theorem safe_iff {i : L.Instr} {ops} {s : L.State} (P : Perm w) (hl : L.lower i = some ops) :
    (L.InstrOk P i s ∧ L.exec i s ≠ none) ↔
      ((∀ e ∈ (L.runAt i ops s).2, e.allowedBy P) ∧ (L.runAt i ops s).1.toOption ≠ none) := by
  rw [Ne, L.exec_none_iff hl]
  cases hr : (L.runAt i ops s).1 with
  | ok m => simp [hr, Out.toOption, L.lower_access_ok P hl hr]
  | fault | trap => simp [hr, Out.toOption]

end IsaLowering

end NoCompiler.Shared
