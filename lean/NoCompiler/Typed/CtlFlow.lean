import NoCompiler.Typed.CheckBase
import NoCompiler.RV64.Lower
import NoCompiler.Generic.Transfer

/-!
Control transfers of the RV64 typed checker through the shared lowering (M6d): branches and
`jal zero` are checked by interpreting their lowered micro-operations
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

def step (q : Q) : RV64.Lower.Op → Option Q
  | .guard c => if known q c = some true then some q else none
  | .setPc e => (Generic.Known.eval (fun _ => none) q.pc (fun _ => none) e).map fun pc => { q with pc }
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

def transfer (facts : STy → BrOp → IExpr → IExpr → List Constr × List Constr) :
    Generic.Transfer 64 LReg RV64.Lower.Opaque Q where
  step := step
  assume := assume facts

/-- The index of a program counter inside the function, if it is one. -/
def Fn.indexOf (f : Fn) (pc : Word) : Nat := (pc - f.entry).toNat / 4

/-- Every lowered path ends at an instruction of the function, by an edge the checker accepts. -/
def Fn.ctlOk (f : Fn) (facts : STy → BrOp → IExpr → IExpr → List Constr × List Constr)
    (k : Nat) (S : STy) (i : Instr) : Bool :=
  RV64.Lower.isa.checkTransfer i fun ops =>
    (transfer facts).check ops ⟨S, f.pcOf k⟩ fun q =>
      f.pcOf (Fn.indexOf f q.pc) == q.pc && f.edge (some k) q.S (Fn.indexOf f q.pc)

end NoCompiler.Typed.CtlFlow
