import NoCompiler.Shared.Mem

/-!
Layer 1 of `docs/isa/layered-soundness.md` §2: the shared micro-operation language and the
per-ISA lowering obligation.

An ISA lowers each instruction to a list of `MOp w R X`, run on `MState w R A` by the exact,
deterministic `MOp.run`, which also returns the access trace. `IsaLowering` is the whole ISA
obligation: a bijective view of the ISA state, and for every lowered instruction

1. `lower_exact`: the ISA step *is* the lowered run (success and failure, both directions);
2. `lower_access`: the ISA's permission judgement is "every access of the run is allowed";
3. `lower_sys`: a lowered `sys` is exactly the ISA's system-call step.

The checkers' transfer functions are proved against `MOp.run` once; the consequences of
1–3 that they need (`IsaLowering.exec_of_run_ok`, `exec_none_iff`, `safe_iff`) are proved here
once. This file states what instructions do, never why a checker is right.
-/
namespace NoCompiler.Shared

/-! ### Expressions -/

inductive BinOp
  | add | sub | mul | and | or | xor | shl | lshr | ashr
  deriving DecidableEq, Repr

def BinOp.eval {w : Nat} : BinOp → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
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
  /-- `1` if the flag is set, else `0` (carry-in, `cset`). -/
  | flag (f : FlagBit)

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

/-- How an instruction sets the flags. -/
inductive FlagExp (w : Nat) (R : Type) where
  /-- NZCV of `AddWithCarry a b cin` (`Shared.awc`); `q` unchanged. -/
  | awc (a b : VExp w R) (cin : CExp w R)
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
  /-- ISA-local state (ITSTATE, exit status, the environment's trace) so `view` is a bijection. -/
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

/-- An access of the run: `n` bytes read or written from `a`. -/
inductive Ev (w : Nat)
  | rd (a : BitVec w) (n : Nat)
  | wr (a : BitVec w) (n : Nat)
  deriving DecidableEq, Repr

def Ev.allowedBy {w : Nat} (P : Perm w) : Ev w → Prop
  | .rd a n => P.canRead a n
  | .wr a n => P.canWrite a n

/-- What the ISA supplies to run micro-operations: its opaque operations. -/
structure OpSem (w : Nat) (R X A : Type) where
  opSem : X → List (BitVec w) → Flags → A → List (BitVec w) × Flags × A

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
  | .nzc v c => { s.flags with n := (v.eval s).msb, z := v.eval s == 0#w, c := c.eval s }
  | .set n z c v => { s.flags with n := n.eval s, z := z.eval s, c := c.eval s, v := v.eval s }

/-- A `k`-byte load at `a`, extended to `w` bits. -/
def loadVal (m : BitVec w → Byte) (acc : Access) (a : BitVec w) : BitVec w :=
  let v := readLE m a acc.bytes
  if acc.signed then (BitVec.ofNat (8 * acc.bytes) v).signExtend w else BitVec.ofNat w v

/-- One micro-operation: the outcome and the accesses it performed. -/
def MOp.step (I : OpSem w R X A) (s : MState w R A) : MOp w R X → Out w R A × List (Ev w)
  | .setReg d e => (.ok (s.setReg d (e.eval s)), [])
  | .load d acc a =>
    let addr := a.eval s
    if addr.toNat % acc.align = 0 then
      (.ok (s.setReg d (loadVal s.mem acc addr)), [.rd addr acc.bytes])
    else (.fault, [])
  | .store acc a v =>
    let addr := a.eval s
    if addr.toNat % acc.align = 0 then
      (.ok { s with mem := writeLE s.mem addr (v.eval s).toNat acc.bytes }, [.wr addr acc.bytes])
    else (.fault, [])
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
  /-- The ISA's own (trusted) semantics. -/
  exec : Instr → State → Option State
  /-- The ISA's permission judgement for one instruction. -/
  InstrOk : Perm w → Instr → State → Prop
  /-- The instruction hands the state to the environment. -/
  isSys : Instr → Bool
  lower : Instr → Option (List (MOp w R X))
  /-- (1) exact, both directions, success and failure. -/
  lower_exact : ∀ i ops s, lower i = some ops →
    (exec i s).map view = (@MOp.run w R X A decR I ops (view s)).1.toOption
  /-- (2) the ISA's permission judgement is "every access of the run is allowed". -/
  lower_access : ∀ i ops s P, lower i = some ops →
    (InstrOk P i s ↔ ∀ e ∈ (@MOp.run w R X A decR I ops (view s)).2, e.allowedBy P)
  /-- (3) a lowered `sys` is exactly the ISA's system-call step. -/
  lower_sys : ∀ i ops, lower i = some ops → ((∃ o ∈ ops, o = .sys) ↔ isSys i = true)

namespace IsaLowering
variable (L : IsaLowering w)

/-- The lowered run of `i` at `s`. -/
def runAt (_i : L.Instr) (ops : List (MOp w L.R L.X)) (s : L.State) :
    Out w L.R L.A × List (Ev w) :=
  @MOp.run w L.R L.X L.A L.decR L.I ops (L.view s)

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

/-- Safety of one step, as the checkers prove it: every access of the lowered run allowed and
    the run not faulting. -/
theorem safe_iff {i : L.Instr} {ops} {s : L.State} (P : Perm w) (hl : L.lower i = some ops) :
    (L.InstrOk P i s ∧ L.exec i s ≠ none) ↔
      ((∀ e ∈ (L.runAt i ops s).2, e.allowedBy P) ∧ (L.runAt i ops s).1.toOption ≠ none) := by
  rw [L.lower_access i ops s P hl, Ne, L.exec_none_iff hl]; rfl

end IsaLowering

end NoCompiler.Shared
