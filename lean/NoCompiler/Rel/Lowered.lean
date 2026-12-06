import NoCompiler.Generic.Rel
import NoCompiler.Generic.Rel.Memory
import NoCompiler.RV64.Lower

/-!
The RV64 symbolic step of the generic relational checker (`Rel.Gen`), read off the RV64 lowering
(`RV64.Lower.isa`) by a `Generic.Rel.Symbolic` domain (`flow`); `Rel/LoweredSound.lean` proves it
with `Generic.Rel.sym_sound`.

The domain gives the terms `symStep` (Exec.lean) gives: it recognizes the expressions the
lowering writes for register operations (`rExp`, `iExp`, `shExp`, `eaExp`) and maps the opaque
operations to the term operators of the same name. `x0` reads `.lit 0` and is never written.
The lowering's temporary holds only the `jalr` target `T &&& ~~~1`, kept as the term `T`: a
constant, or the entry `ra` (`var 1`, a return).

`symL` adds what has no lowered successor: no instruction or `unimp` (no step), a misaligned
`jal`/`jalr` constant target (no step), `ecall` (unsupported).
-/
namespace NoCompiler.Rel.Lowered

open NoCompiler.Shared
open NoCompiler.RV64.Lower (Opaque)

abbrev LReg := NoCompiler.RV64.Lower.Reg

/-- The domain's state: the side, and the `jalr` target the temporary holds (`T &&& ~~~1`). -/
structure FlowState where
  side : Side
  tmp : Option Tm := none

/-- A register or the pc. -/
def atom (q : FlowState) : VExp 64 LReg → Option Tm
  | .lit v => some (.lit v)
  | .reg (some r) => some (if r.val = 0 then .lit 0 else q.side.regs r.val)
  | .pc => q.side.pc.map .lit
  | _ => none

def ringOp : BinOp → Option ROp
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .and => some .and | .or => some .or | .xor => some .xor
  | _ => none

def shAdd (k : Word) : Option ROp :=
  if k = 1 then some .sh1add else if k = 2 then some .sh2add else if k = 3 then some .sh3add
  else none

def regShift : BinOp → Option ROp
  | .shl => some .sll | .lshr => some .srl | .ashr => some .sra
  | _ => none

def immShift : BinOp → Option ShOp
  | .shl => some .slli | .lshr => some .srli | .ashr => some .srai
  | _ => none

/-- The term of a lowered register expression. -/
def word (q : FlowState) : VExp 64 LReg → Option Tm
  | .bin .add (.bin .shl x (.lit k)) y => do
    let op ← shAdd k
    let a ← atom q x
    let b ← atom q y
    pure (nf (.rop op a b))
  | .bin op x (.bin .and y (.lit m)) => do
    let op ← regShift op
    if m = 63 then
      let a ← atom q x
      let b ← atom q y
      pure (nf (.rop op a b))
    else none
  | .bin .and x (.not y) => do
    let a ← atom q x
    let b ← atom q y
    pure (nf (.rop .andn a b))
  | .bin .or x (.not y) => do
    let a ← atom q x
    let b ← atom q y
    pure (nf (.rop .orn a b))
  | .not (.bin .xor x y) => do
    let a ← atom q x
    let b ← atom q y
    pure (nf (.rop .xnor a b))
  | .bin op x (.lit n) =>
    match immShift op with
    | some sop =>
      if n.toNat < 64 then (atom q x).map fun a => nf (.sh sop a n.toNat) else none
    | none => do
      let op ← ringOp op
      let a ← atom q x
      pure (nf (.rop op a (.lit n)))
  | .bin op x y => do
    let op ← ringOp op
    let a ← atom q x
    let b ← atom q y
    pure (nf (.rop op a b))
  | e => atom q e

/-- The term of an opaque operation on its operands' terms. -/
def opTm : Opaque → List Tm → Option Tm
  | .r op, [a, b] => some (nf (.rop op a b))
  | .rw op, [a, b] => some (nf (.rwop op a b))
  | .u op, [a] => some (nf (.uop op a))
  | .i op imm, [a] => some (nf (.rop (iopR op) a (.lit imm)))
  | .sh op n, [a] => some (nf (.sh op a n))
  | .shw op n, [a] => some (nf (.shw op a n))
  | .addiw imm, [a] => some (nf (.rwop .addw a (.lit imm)))
  | _, _ => none

/-- A `jalr` target the checker follows: an aligned constant, or the entry `ra`. -/
def okJump : Tm → Bool
  | .lit t => (t &&& ~~~1) &&& 3 == 0
  | .var i => i == 1
  | _ => false

def setSide (q : FlowState) (side : Side) : FlowState := { q with side }

def flowStep (ld : LdOp → Tm → Tm → Tm) (q : FlowState) : RV64.Lower.Op → Option FlowState
  | .setReg none (.bin .and ea (.lit m)) =>
    if m = ~~~1 then (word q ea).map fun t => { q with tmp := some t } else none
  | .setReg none (.lit 0) => some { q with tmp := none }
  | .setReg (some r) e =>
    if r.val = 0 then none else (word q e).map fun t => setSide q (Gen.set q.side r.val t)
  | .load (some r) acc ea =>
    if r.val = 0 then none
    else do
      let a ← word q ea
      let v ← Generic.Rel.loadTerm ld acc q.side.mem a
      pure (setSide q (Gen.set q.side r.val v))
  | .load none _ _ => some { q with tmp := none }
  | .store acc ea e => do
    let a ← word q ea
    let v ← word q e
    pure (setSide q { q.side with mem := .st acc.bytes q.side.mem a v })
  | .guard (.eq (.bin .and (.reg none) (.lit m)) (.lit z)) =>
    if m = 3 ∧ z = 0 ∧ q.tmp.any okJump then some q else none
  | .guard (.eq (.bin .and t (.lit m)) (.lit z)) =>
    if m = 3 ∧ z = 0 then
      match word q t with
      | some (.lit v) => if v &&& 3 = 0 then some q else none
      | _ => none
    else none
  | .setPc (.reg none) =>
    match q.tmp with
    | some (.lit t) => some (setSide q { q.side with pc := some (t &&& ~~~1) })
    | some (.var 1) => some (setSide q { q.side with pc := none })
    | _ => none
  | .setPc e =>
    match word q e with
    | some (.lit v) => some (setSide q { q.side with pc := some v })
    | _ => none
  | .opaque x [some r] srcs =>
    if r.val = 0 then none
    else do
      let args ← srcs.mapM (atom q ∘ .reg)
      let t ← opTm x args
      pure (setSide q (Gen.set q.side r.val t))
  | _ => none

def branchOp : CExp 64 LReg → Option (BrOp × VExp 64 LReg × VExp 64 LReg)
  | .eq a b => some (.beq, a, b)
  | .not (.eq a b) => some (.bne, a, b)
  | .slt a b => some (.blt, a, b)
  | .not (.slt a b) => some (.bge, a, b)
  | .ult a b => some (.bltu, a, b)
  | .not (.ult a b) => some (.bgeu, a, b)
  | _ => none

/-- A branch condition, left to the path checker as `symStep` leaves it. -/
def flowCond (q : FlowState) (c : CExp 64 LReg) : Option (Generic.Rel.Cond Tm) := do
  let (op, a, b) ← branchOp c
  let x ← atom q a
  let y ← atom q b
  pure (.term (nf (.br op x y)))

def flow (ld : LdOp → Tm → Tm → Tm) :
    Generic.Rel.Symbolic 64 LReg Opaque Tm FlowState where
  step := flowStep ld
  cond := flowCond

/-- The lowered run of one instruction. -/
def lowered (ld : LdOp → Tm → Tm → Tm) (i : Instr) (σ : Side) : Res :=
  (Generic.Rel.sym RV64.Lower.isa (flow ld) 16 i { side := σ }).finish fun q => some q.side

/-- One instruction at `pc`. -/
def stepL (ld : LdOp → Tm → Tm → Tm) (pc : Word) (i : Instr) (σ : Side) : Res :=
  match i with
  | .unimp => .dead
  | .ecall => .stuck
  | .jal _ off => if aligned (pc + off.signExtend 64) 4 then lowered ld i σ else .dead
  | .jalr _ rs1 off =>
    match nf (.rop .add (σ.get rs1) (.lit (off.signExtend 64))) with
    | .lit t => if aligned (t &&& ~~~1) 4 then lowered ld i σ else .dead
    | _ => lowered ld i σ
  | _ => lowered ld i σ

/-- The instruction of the image at `pc`. -/
def symL (c : Code) (ld : LdOp → Tm → Tm → Tm) (pc : Word) (σ : Side) : Res :=
  match c.instr pc with
  | none => .dead
  | some i => stepL ld pc i σ

/-- RV64 as an instruction set of the generic checker. -/
def isa : Gen.Isa where
  inDom D p := decide (D.mem p)
  sym := symL
  ra := 1
  sp := 2

end NoCompiler.Rel.Lowered
