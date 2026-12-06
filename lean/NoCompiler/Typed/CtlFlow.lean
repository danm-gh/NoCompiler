import NoCompiler.Typed.CheckBase
import NoCompiler.RV64.Lower
import NoCompiler.Generic.Transfer
import NoCompiler.Generic.Affine

/-!
Control transfers and affine register writes of the RV64 typed checker through the shared
lowering (M6d): branches, `jal zero`, the affine register writes (`lui`, `auipc`, `addi`,
`add`, `sub`, `slli`, `shNadd`), the register writes the lowering leaves opaque (by `Fn.arith`),
and loads and stores outside frame slots are checked by interpreting their lowered micro-operations
(`NoCompiler/RV64/Lower.lean`) with `Generic.Transfer`, on an abstract state of the type at the
point and the concrete program counter. The soundness of the step (execution, access
permissions, the successor's pc) comes from the lowering's correspondence
(`Generic.Transfer.checkInstruction_sound`); only the abstract domain's own transfers are proved
here (`Typed/Sound/CtlFlow.lean`).
-/
namespace NoCompiler.Typed.CtlFlow

open NoCompiler.Shared

abbrev LReg := RV64.Lower.Reg

/-- The abstract state: the type and the known program counter. -/
structure Q where
  S : STy
  pc : Word

/-- A branch condition as the lowering states it: the RV64 comparison and its registers. -/
def brOf : CExp 64 LReg → Option (BrOp × Reg × Reg)
  | .eq (.reg (some a)) (.reg (some b)) => some (.beq, a, b)
  | .not (.eq (.reg (some a)) (.reg (some b))) => some (.bne, a, b)
  | .slt (.reg (some a)) (.reg (some b)) => some (.blt, a, b)
  | .not (.slt (.reg (some a)) (.reg (some b))) => some (.bge, a, b)
  | .ult (.reg (some a)) (.reg (some b)) => some (.bltu, a, b)
  | .not (.ult (.reg (some a)) (.reg (some b))) => some (.bgeu, a, b)
  | _ => none

def known (q : Q) (c : CExp 64 LReg) : Option Bool :=
  Generic.Known.cond (fun _ => none) q.pc (fun _ => none) c

/-- The type's integer expression of a lowering register (none for the temporary). -/
def regIE (S : STy) : LReg → Option IExpr
  | some r => S.reg r
  | none => none

/-- The integer expression of an operand: `Generic.Affine` (add, sub, shifts by a constant,
    literals as signed integers, the known pc). -/
def affine (q : Q) (e : VExp 64 LReg) : Option IExpr :=
  Generic.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) e

/-- The checker's own rules the transfers use (defined in Check.lean, after this file). -/
structure Rules where
  facts : STy → BrOp → IExpr → IExpr → List Constr × List Constr
  load : STy → LdOp → Reg → IExpr → Option STy
  store : STy → Nat → Option IExpr → IExpr → Option STy
  /-- The instruction-level arithmetic rules (`Fn.arith`), for the operations the lowering
      leaves opaque (`Machine.lean`'s evaluation). -/
  arith : STy → Instr → Option STy

/-- The RV64 load a lowered access stands for. -/
def ldOf (acc : Access) : Option LdOp :=
  [LdOp.lb, .lh, .lw, .ld, .lbu, .lhu, .lwu].find? fun op =>
    acc == RV64.Lower.acc op.width (RV64.Lower.ldSigned op)

/-- The RV64 instruction an opaque register write of the lowering performs (`Lower.writeOp`). -/
def instrOf (x : RV64.Lower.Opaque) (rd : Reg) : List LReg → Option Instr
  | [some a, some b] =>
    match x with
    | .r op => some (.rop op rd a b)
    | .rw op => some (.rwop op rd a b)
    | _ => none
  | [some a] =>
    match x with
    | .u op => some (.uop op rd a)
    | .i op imm => if (imm.setWidth 12).signExtend 64 = imm then some (.iop op rd a (imm.setWidth 12)) else none
    | .sh op n => if n < 64 then some (.shift op rd a (BitVec.ofNat 6 n)) else none
    | .shw op n => if n < 32 then some (.shiftw op rd a (BitVec.ofNat 5 n)) else none
    | .addiw imm => if (imm.setWidth 12).signExtend 64 = imm then some (.addiw rd a (imm.setWidth 12)) else none
    | _ => none
  | _ => none

def step (f : Fn) (R : Rules) (q : Q) : RV64.Lower.Op → Option Q
  | .guard c => if known q c = some true then some q else none
  | .setPc e => (Generic.Known.eval (fun _ => none) q.pc (fun _ => none) e).map fun pc => { q with pc }
  -- a register write: its affine expression, else a fresh word (`sp` and `x0` are not written
  -- here: the frame rules own `sp`, and a lowering never writes `x0`)
  | .setReg (some rd) e =>
    if rd = 0 ∨ rd = 2 then none else
    some { q with S := match affine q e with
      | some ie => q.S.setReg rd (some ie)
      | none => Fn.anyWord q.S rd (f.freshAt q.S) }
  -- a load into a register other than `x0`/`sp`, at an affine address (`Fn.loadE`)
  | .load (some rd) acc a =>
    if rd = 0 ∨ rd = 2 then none else
    match ldOf acc, affine q a with
    | some op, some a0 => (R.load q.S op rd a0).map fun S => { q with S }
    | _, _ => none
  -- a store of a register at an affine address (`Fn.storeE`)
  | .store acc a (.reg (some r)) =>
    match affine q a with
    | some a0 =>
      if acc = RV64.Lower.acc acc.bytes false ∧ 0 < acc.bytes then
        (R.store q.S acc.bytes (q.S.reg r) a0).map fun S => { q with S }
      else none
    | none => none
  -- an opaque register write: the instruction's own arithmetic rule
  | .opaque x [some rd] srcs =>
    if rd = 0 ∨ rd = 2 then none else
    match instrOf x rd srcs with
    | some i => (R.arith q.S i).map fun S => { q with S }
    | none => none
  | _ => none

/-- On a branch edge: the facts of the comparison's outcome (`Fn.branchFacts`). -/
def assume (facts : STy → BrOp → IExpr → IExpr → List Constr × List Constr) (q : Q)
    (c : CExp 64 LReg) (b : Bool) : Option Q :=
  match brOf c with
  | some (op, r1, r2) =>
    match q.S.reg r1, q.S.reg r2 with
    | some e1, some e2 =>
      some { q with S := q.S.addFacts (if b then (facts q.S op e1 e2).1 else (facts q.S op e1 e2).2) }
    | _, _ => some q
  | none => some q

def transfer (f : Fn) (R : Rules) : Generic.Transfer 64 LReg RV64.Lower.Opaque Q where
  step := step f R
  assume := assume R.facts

/-- The index of a program counter inside the function, if it is one. -/
def Fn.indexOf (f : Fn) (pc : Word) : Nat := (pc - f.entry).toNat / 4

/-- Every lowered path ends at an instruction of the function, by an edge the checker accepts. -/
def Fn.flowOk (f : Fn) (R : Rules) (k : Nat) (S : STy) (i : Instr) : Bool :=
  RV64.Lower.isa.checkTransfer i fun ops =>
    (transfer f R).check ops ⟨S, f.pcOf k⟩ fun q =>
      f.pcOf (Fn.indexOf f q.pc) == q.pc && f.edge (some k) q.S (Fn.indexOf f q.pc)

end NoCompiler.Typed.CtlFlow
