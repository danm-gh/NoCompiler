import NoCompiler.Generic.Rel
import NoCompiler.Generic.Rel.Memory
import NoCompiler.ISA.RV64.Lower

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

def bin2 (q : FlowState) (x y : VExp 64 LReg) (f : Tm → Tm → Tm) : Option Tm :=
  (atom q x).bind fun a => (atom q y).map fun b => f a b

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

/-! Views of expressions (one constructor each). -/

def binV : VExp 64 LReg → Option (BinOp × VExp 64 LReg × VExp 64 LReg)
  | .bin op a b => some (op, a, b)
  | _ => none

def litV : VExp 64 LReg → Option Word
  | .lit v => some v
  | _ => none

def notV : VExp 64 LReg → Option (VExp 64 LReg)
  | .not a => some a
  | _ => none

def litOfTm : Tm → Option Word
  | .lit v => some v
  | _ => none

/-- `(x << k) + y`, Zba `shNadd`. -/
def shAddW (q : FlowState) (e : VExp 64 LReg) : Option Tm :=
  (binV e).bind fun p => if p.1 = .add then
    (binV p.2.1).bind fun l => if l.1 = .shl then
      (litV l.2.2).bind fun k => (shAdd k).bind fun op => bin2 q l.2.1 p.2.2 fun a b => nf (.rop op a b)
    else none
  else none

/-- `x op (y & 63)`, a register shift. -/
def regShW (q : FlowState) (e : VExp 64 LReg) : Option Tm :=
  (binV e).bind fun p => (regShift p.1).bind fun op =>
    (binV p.2.2).bind fun r => if r.1 = .and ∧ litV r.2.2 = some 63 then
      bin2 q p.2.1 r.2.1 fun a b => nf (.rop op a b)
    else none

/-- `x & ~y`, `x | ~y`. -/
def notArgW (q : FlowState) (e : VExp 64 LReg) : Option Tm :=
  (binV e).bind fun p => (notV p.2.2).bind fun y =>
    if p.1 = .and then bin2 q p.2.1 y fun a b => nf (.rop .andn a b)
    else if p.1 = .or then bin2 q p.2.1 y fun a b => nf (.rop .orn a b)
    else none

/-- `~(x ^ y)`. -/
def xnorW (q : FlowState) (e : VExp 64 LReg) : Option Tm :=
  (notV e).bind fun x => (binV x).bind fun p =>
    if p.1 = .xor then bin2 q p.2.1 p.2.2 fun a b => nf (.rop .xnor a b) else none

/-- A shift by a constant. -/
def immW (q : FlowState) (e : VExp 64 LReg) : Option Tm :=
  (binV e).bind fun p => (immShift p.1).bind fun op => (litV p.2.2).bind fun n =>
    if n.toNat < 64 then (atom q p.2.1).map fun a => nf (.sh op a n.toNat) else none

/-- A ring or logic operation. -/
def ringW (q : FlowState) (e : VExp 64 LReg) : Option Tm :=
  (binV e).bind fun p => (ringOp p.1).bind fun op => bin2 q p.2.1 p.2.2 fun a b => nf (.rop op a b)

/-- The term of a lowered register expression. -/
def word (q : FlowState) (e : VExp 64 LReg) : Option Tm :=
  (shAddW q e).orElse fun _ => (regShW q e).orElse fun _ => (notArgW q e).orElse fun _ =>
    (xnorW q e).orElse fun _ => (immW q e).orElse fun _ => (ringW q e).orElse fun _ => atom q e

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

/-- A write of the temporary: the `jalr` target, or its clearing. -/
def tmpSet (q : FlowState) (e : VExp 64 LReg) : Option FlowState :=
  if e = .lit 0 then some { q with tmp := none }
  else (binV e).bind fun p =>
    if p.1 = .and ∧ litV p.2.2 = some (~~~1) then
      (word q p.2.1).map fun t => { q with tmp := some t }
    else none

/-- `t` is a multiple of 4. -/
def alignedT (q : FlowState) (t : VExp 64 LReg) : Bool :=
  if t = .reg none then q.tmp.any okJump
  else ((word q t).bind litOfTm).any fun v => v &&& 3 == 0

def guardOk (q : FlowState) : CExp 64 LReg → Bool
  | .eq l r => (binV l).any fun p => p.1 == .and && litV p.2.2 == some 3 && litV r == some 0 &&
      alignedT q p.2.1
  | _ => false

/-- The jump a `jalr` target term stands for. -/
def tmpJump : Tm → Option (Option Word)
  | .lit t => some (some (t &&& ~~~1))
  | .var i => if i = 1 then some none else none
  | _ => none

/-- A jump target: `some p`, or `none` for the entry `ra`. -/
def jumpOf (q : FlowState) (e : VExp 64 LReg) : Option (Option Word) :=
  if e = .reg none then q.tmp.bind tmpJump
  else ((word q e).bind litOfTm).map some

def opStep (q : FlowState) (x : Opaque) (ds srcs : List LReg) : Option FlowState :=
  match ds with
  | [some r] =>
    if r.val = 0 then none
    else (srcs.mapM fun s => atom q (.reg s)).bind fun args =>
      (opTm x args).map fun t => setSide q (Gen.set q.side r.val t)
  | _ => none

def flowStep (ld : LdOp → Tm → Tm → Tm) (q : FlowState) : RV64.Lower.Op → Option FlowState
  | .setReg none e => tmpSet q e
  | .setReg (some r) e =>
    if r.val = 0 then none else (word q e).map fun t => setSide q (Gen.set q.side r.val t)
  | .load (some r) acc ea =>
    if r.val = 0 then none
    else (word q ea).bind fun a => (Generic.Rel.loadTerm ld acc q.side.mem a).map fun v =>
      setSide q (Gen.set q.side r.val v)
  | .load none _ _ => some { q with tmp := none }
  | .store acc ea e =>
    (word q ea).bind fun a => (word q e).map fun v =>
      setSide q { q.side with mem := .st acc.bytes q.side.mem a v }
  | .guard c => if guardOk q c then some q else none
  | .setPc e => (jumpOf q e).map fun o => setSide q { q.side with pc := o }
  | .opaque x ds srcs => opStep q x ds srcs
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
def flowCond (q : FlowState) (c : CExp 64 LReg) : Option (Generic.Rel.Cond Tm) :=
  (branchOp c).bind fun p => (bin2 q p.2.1 p.2.2 fun x y => nf (.br p.1 x y)).map .term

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
