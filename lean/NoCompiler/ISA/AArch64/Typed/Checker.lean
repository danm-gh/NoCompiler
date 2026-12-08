import NoCompiler.Generic.TypedStore
import NoCompiler.Generic.TypedBindings
import NoCompiler.Generic.TypedProgram
import NoCompiler.Generic.TypedMemory
import NoCompiler.Generic.Typed
import NoCompiler.ISA.AArch64.Lower.MixedFlow
import NoCompiler.ISA.AArch64.Lower.VectorAccessFlow
import NoCompiler.ISA.AArch64.Lower.ScalarFlow
import NoCompiler.ISA.AArch64.Typed.Sem
import NoCompiler.ISA.AArch64.Lower.VectorFlow
import NoCompiler.ISA.AArch64.Lower.BranchFlow
import NoCompiler.ISA.AArch64.Lower.IndirectFlow
import NoCompiler.ISA.AArch64.Lower.AccessFlow
import NoCompiler.ISA.AArch64.Lower.PairFlow
import NoCompiler.ISA.AArch64.Lower.HandoffFlow
import NoCompiler.ISA.AArch64.Lower.Extension
import NoCompiler.Typed.Checker

/-
The Lean checker for typed AArch64, first profile.

The record and the edge discipline are those of the RISC-V checker (NoCompiler/Typed/Check.lean):
a type before every instruction, each instruction's rule computes the type after it, and every
edge is checked against the target's recorded type by entailment (`STy.ent`, certificates and
all) under an instantiation θ that the heuristic proposes and `sub` re-checks.

What differs from RISC-V:

* registers are x0 to x30 and sp (31); there is no zero register in the type (`xzr` reads are
  constants in the rules);
* the type holds the flags (NZCV) as a relation: the flags of `a − b` or `a + b` (`Flags`);
* memory does not change (no stores yet), so the capabilities are the signature's, fixed;
* loops are disjoint intervals of the code (no nesting yet), each with a measure.

Instructions of the profile: `movz`, `mov` (`orr` from xzr), `add`/`sub`/`adds`/`subs`/`cmp`
(shifted register with `lsl`, and immediate), `cbz`/`cbnz`, `b`, `b.eq`/`b.ne`, 64-bit `ldr`
(offset, pre- and post-index), `ret`.

Not trusted: `check_sound` (NoCompiler/A64/Sound) proves an accepted function meets its
signature.
-/
namespace NoCompiler.A64
open NoCompiler.Typed

/-- NZCV as the checker knows it: the flags of `a − b` (`sub`, from `subs`/`cmp`) or `a + b`
    (from `adds`/`cmn`), at 64 bits, or at 32 bits (`w32`: the operands' low words). -/
structure Flags where
  sub : Bool
  a : IExpr
  b : IExpr
  w32 : Bool := false
  deriving DecidableEq, Repr

/-- The modulus of the flags' arithmetic: 2^32 or 2^64. -/
def Flags.modulus (fl : Flags) : Nat := if fl.w32 then 2 ^ 32 else 2 ^ 64

/-- The type of a program point: registers (a register not listed is any word), facts, the
    flags, and where the entailments get their certificates. -/
structure Ty extends Generic.Typed.Ty Reg where
  flags : Option Flags := none
  certs : CertMode := .search
  /-- The stack: the 8-byte word at `sp₀ + c` (the entry sp) has type `e`, for each `(c, e)`. -/
  slots : Generic.Typed.Slots Int := []
  /-- The 4-byte words: the one at `sp₀ + c` is `e` modulo 2^32, for each `(c, e)` (`int`
      locals of -O0 code). -/
  slots4 : Generic.Typed.Slots Int := []
  /-- The vector registers among v8 to v15 whose low halves may differ from their entry values
      (AAPCS64 keeps them; the return needs none). An entry value saved in the stack is a slot
      holding the register's entry variable (`Fn.vVar`). -/
  vdirty : List Nat := []
  /-- The capabilities held beyond the signature's static ones (`Fn.caps`): the tokens it
      borrows, the heap units it takes, and what callees give. -/
  own : List HCap := []
  deriving DecidableEq, Repr

/-- The variables a capability mentions. -/
def capVars (c : Cap) : List Var :=
  c.guard.vars ++ match c.kind with
    | .bytes b => b.base.vars ++ b.len.vars ++ b.fields.flatMap (·.ty.vars)
    | .token _ => []

namespace Ty
def reg (S : Ty) (r : Reg) : Option IExpr := S.regs.lookup r

def setReg (S : Ty) (r : Reg) (e : IExpr) : Ty :=
  { S with regs := Generic.Typed.setBinding S.regs r e }

def addFacts (S : Ty) (ps : List Constr) : Ty := { S with facts := ps ++ S.facts }

/-- After a write of vector register `j`: among v8 to v15 it may now differ from its entry. -/
def markV (S : Ty) (j : BitVec 5) : Ty :=
  if 8 ≤ j.toNat ∧ j.toNat < 16 then { S with vdirty := j.toNat :: S.vdirty } else S

/-- After writes of the `n` vector registers `j, j+1, …` (mod 32). -/
def markVs (S : Ty) (j : BitVec 5) : Nat → Ty
  | 0 => S
  | n + 1 => (S.markV j).markVs (j + 1#5) n

/-- Vector register `i` holds its entry low half again. -/
def cleanV (S : Ty) (i : Nat) : Ty := { S with vdirty := S.vdirty.filter (· != i) }

def flagsMaxVar : Option Flags → Nat
  | none => 0
  | some fl => max fl.a.maxVar fl.b.maxVar

def maxVar (S : Ty) : Nat :=
  max (S.regs.foldr (fun p m => max p.2.maxVar m) 0)
    (max (S.facts.foldr (fun p m => max p.maxVar m) 0)
      (max (flagsMaxVar S.flags) (max (S.slots.foldr (fun p m => max p.2.maxVar m) 0)
        (max (S.slots4.foldr (fun p m => max p.2.maxVar m) 0)
          (S.own.foldr (fun c m => max (STy.capMaxVar c) m) 0)))))
end Ty

/-! ### Register access in the rules -/

/-- A general-purpose register x0 to x30 (not sp, not xzr), as the type numbers it. -/
def gpr? : Arm64.Reg → Option Reg
  | .gpr i => if i.toNat < 31 then some ⟨i.toNat, by omega⟩ else none
  | _ => none

/-- A register an operand may read as a value: x0 to x30, or sp where the encoding means sp. -/
def src? : Arm64.Reg → Option Reg
  | .sp => some Reg.sp
  | r => gpr? r

/-- The value of a source register, or the zero register's 0. -/
def readTy (S : Ty) : Arm64.Reg → Option IExpr
  | .xzr => some (.lit 0)
  | r => (src? r).bind S.reg

/-- The type after writing `e` to `rd`; `xzr` drops the value. `none`: not a register the rules
    write (sp is written only by frame rules, not yet in the profile). -/
def write (S : Ty) (rd : Arm64.Reg) (e : IExpr) : Option Ty :=
  match rd with
  | .xzr => some S
  | .sp => some (S.setReg Reg.sp e)
  | r => (gpr? r).map fun q => S.setReg q e

def valueDomain : Lower.ValueDomain Ty := ⟨readTy, write⟩

/-- The type after writing a value below `b` to `rd`: a fresh `x`, `0 ≤ x < b`. -/
def writeBelow (S : Ty) (rd : Arm64.Reg) (x : Var) (b : Nat) : Option Ty :=
  (write S rd (.var x)).map fun S' => S'.addFacts [.le (.lit 0) (.var x), .lt (.var x) (.lit b)]

/-- What a load leaves in its register: a zero-extended value below `2^(8·bytes)`; a
    sign-extended one any word (not followed yet). -/
def loadBound (sz : Arm64.MemWidth) (signed : Bool) : Nat :=
  if signed then 2 ^ 64 else 2 ^ (8 * sz.bytes)

/-- The type after writing an unknown word to `rd`: a fresh `x`, `0 ≤ x < 2^64`. -/
def writeAny (S : Ty) (rd : Arm64.Reg) (x : Var) : Option Ty :=
  (write S rd (.var x)).map fun S' => S'.addFacts [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64))]

/-- `SUB`/`SUBS` subtract; `ADDS`/`SUBS` set the flags. -/
def subOp : Arm64.AddSubOp → Bool
  | .SUB | .SUBS => true
  | .ADD | .ADDS => false

def flagOp : Arm64.AddSubOp → Bool
  | .ADDS | .SUBS => true
  | .ADD | .SUB => false

/-- A data-processing instruction: it writes one register (`xzr` drops the write), sets the
    flags when the Bool says so, and goes to the next instruction (`dp_exec`). The rules give
    its result an unknown value unless a more precise rule applies. -/
def dpDest : Arm64.Instr → Option (Arm64.Reg × Bool)
  | .logicalImm _ op rd _ _ => some (rd, op == .ANDS || op == .BICS)
  | .logicalShift _ op rd _ _ _ _ => some (rd, op == .ANDS || op == .BICS)
  | .moveWide _ _ rd _ _ => some (rd, false)
  | .bitfield _ _ rd _ _ _ => some (rd, false)
  | .extr _ rd _ _ _ => some (rd, false)
  | .addSubShift _ op rd _ _ _ _ => some (rd, flagOp op)
  | .addSubExt _ op rd _ _ _ _ => some (rd, flagOp op)
  | .addSubImm _ op rd _ _ _ => some (rd, flagOp op)
  | .addSubCarry _ op rd _ _ => some (rd, flagOp op)
  | .condSelect _ _ rd _ _ _ => some (rd, false)
  | .dataProc1 _ _ rd _ => some (rd, false)
  | .dataProc2 _ _ rd _ _ => some (rd, false)
  | .dataProc3 _ _ rd _ _ _ => some (rd, false)
  | .adr _ rd _ => some (rd, false)
  | .crc32 _ _ rd _ _ => some (rd, false)
  | _ => none

/-- An add or subtract of two known values, with its flags when it sets them. -/
def addSubTy (S : Ty) (op : Arm64.AddSubOp) (rd : Arm64.Reg) (a b : IExpr) : Option Ty :=
  (write S rd (if subOp op then a.sub b else a.add b)).map fun S' =>
    if flagOp op then { S' with flags := some { sub := subOp op, a := a, b := b } } else S'

/-- The type after writing to `rd` a value below 2^32 congruent to `e` modulo 2^32: a fresh `x`
    (a 32-bit result, zero-extended). -/
def write32 (S : Ty) (rd : Arm64.Reg) (x : Var) (e : IExpr) : Option Ty :=
  (write S rd (.var x)).map fun S' => S'.addFacts
    [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 32)), .dvd (2 ^ 32) (e.sub (.var x))]

/-- A 32-bit add or subtract of two known values (the operands' low words): the result as
    `write32`, the flags at 32 bits when it sets them. -/
def addSubTy32 (S : Ty) (op : Arm64.AddSubOp) (rd : Arm64.Reg) (x : Var) (a b : IExpr) : Option Ty :=
  (write32 S rd x (if subOp op then a.sub b else a.add b)).map fun S' =>
    if flagOp op then { S' with flags := some { sub := subOp op, a := a, b := b, w32 := true } }
    else S'

/-- An add or subtract with an operand of unknown value: an unknown word, unknown flags. -/
def addSubAny (S : Ty) (op : Arm64.AddSubOp) (rd : Arm64.Reg) (x : Var) : Option Ty :=
  (writeAny S rd x).map fun S' => if flagOp op then { S' with flags := none } else S'

/-- Z: the result of `a − b` (or `a + b`) is 0 (modulo the flags' width). -/
def eqZ (fl : Flags) : Constr :=
  .dvd fl.modulus ((if fl.sub then fl.a else fl.a.add fl.b).sub (if fl.sub then fl.b else .lit 0))

/-- The unsigned value of `e` modulo `M`: a fresh `x` in `[0, M)` with `M ∣ e − x`. Always a
    fresh variable, never a test of the facts, so that the Rust checker makes the same choice. -/
def urepT (M : Nat) (x : Var) (e : IExpr) : IExpr × List Constr :=
  (.var x, [.le (.lit 0) (.var x), .lt (.var x) (.lit M), .dvd M (e.sub (.var x))])

/-- The signed value of `e` modulo `M`: a fresh `x` in `[−M/2, M/2)` with `M ∣ e − x`. -/
def srepT (M : Nat) (x : Var) (e : IExpr) : IExpr × List Constr :=
  (.var x, [.le (.lit (-((M / 2 : Nat) : Int))) (.var x), .lt (.var x) (.lit ((M / 2 : Nat) : Int)),
    .dvd M (e.sub (.var x))])

/-! ### Values the rules follow exactly or by facts (`valInfo`)

Constants (`movz`/`movn`/`movk`, `orr` of a bitmask from `xzr`), bitfield moves (`lsl`, `lsr`,
`asr`, `ubfx`, `ubfiz`, `uxtb`/`uxth`), `and` with a low mask, and multiply-add by a constant.
Each gives the written expression and facts on fresh `x` (and `x + 1`). -/

/-- The register width in bits. -/
def wBits : Arm64.RegWidth → Nat
  | .W32 => 32
  | .W64 => 64

/-- `y` is `e` modulo 2^len, in [0, 2^len). -/
def lowFacts (y : Var) (len : Nat) (e : IExpr) : List Constr :=
  [.le (.lit 0) (.var y), .lt (.var y) (.lit (2 ^ len)), .dvd (2 ^ len) (e.sub (.var y))]

/-- `y` is `u` shifted right by `r` (floor): `2^r·y ≤ u < 2^r·y + 2^r`. -/
def shrFacts (u y : Var) (r : Nat) : List Constr :=
  [.le ((IExpr.var y).smul (2 ^ r)) (.var u),
    .lt (.var u) (((IExpr.var y).smul (2 ^ r)).add (.lit (2 ^ r)))]

/-- `y` is `u` rounded down to a multiple of 2^k: `2^k ∣ y`, `y ≤ u < y + 2^k`. -/
def alignFacts (u y : Var) (k : Nat) : List Constr :=
  [.dvd (2 ^ k) (.var y), .le (.var y) (.var u), .lt (.var u) ((IExpr.var y).add (.lit (2 ^ k)))]

/-- A bitfield move of `e` (`UBFM`, `SBFM` at 64 bits with `imms = 63`, that is `asr`): the
    facts and the written expression, as the upstream `evalBitfield` computes it. -/
def bfVal (x : Var) (w : Arm64.RegWidth) (op : Arm64.BitfieldOp) (e : IExpr) (immr imms : Nat) :
    Option (List Constr × IExpr) :=
  if immr < wBits w ∧ imms < wBits w then
    match op with
    | .UBFM =>
      if imms + 1 = wBits w then
        -- `lsr #immr`
        if immr = 0 then (if w = .W64 then some ([], e) else some (lowFacts x 32 e, .var x))
        else some ((urepT (2 ^ wBits w) x e).2 ++ shrFacts x (x + 1) immr, .var (x + 1))
      else if imms + 1 = immr then
        -- `lsl #(N − immr)`
        if w = .W64 then some ([], e.smul (2 ^ (wBits w - immr)))
        else some (lowFacts x 32 (e.smul (2 ^ (wBits w - immr))), .var x)
      else if immr ≤ imms then
        -- `ubfx #immr, #(imms − immr + 1)`
        if immr = 0 then some (lowFacts x (imms + 1) e, .var x)
        else some ([.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ (imms + 1 - immr)))], .var x)
      else
        -- `ubfiz #(N − immr), #(imms + 1)`
        some (lowFacts x (imms + 1) e, (IExpr.var x).smul (2 ^ (wBits w - immr)))
    | .SBFM =>
      if w = .W64 ∧ imms = 63 then
        -- `asr #immr`
        if immr = 0 then some ([], e)
        else some ((srepT (2 ^ 64) x e).2 ++ shrFacts x (x + 1) immr, .var (x + 1))
      else none
    | .BFM => none
  else none

def isNop : Arm64.Instr → Bool
  | .nop => true
  | _ => false

/-- What `adr` (`page = false`) or `adrp` at `pc` writes. -/
def adrVal (pc : Word) (page : Bool) (off : Word) : Int :=
  (((if page then pc &&& 0xfffffffffffff000#64 else pc) + off).toNat : Nat)

/-- The word `moveWide` writes, given the register's old value (`movk` keeps its other bits). -/
def mwWord (w : Arm64.RegWidth) (op : Arm64.MoveWideOp) (old : Word) (imm : BitVec 16)
    (hw : Nat) : Word :=
  let shifted : Word := (imm.zeroExtend 64) <<< hw
  let res : Word := match op with
    | .MOVZ => shifted
    | .MOVN => ~~~shifted
    | .MOVK =>
      ((match w with | .W32 => (old.truncate 32).zeroExtend 64 | .W64 => old) &&&
        ~~~(0xffff#64 <<< hw)) ||| shifted
  match w with
  | .W32 => (res.truncate 32).zeroExtend 64
  | .W64 => res

/-- A word at width `w`: the low word zero-extended at 32 bits. -/
def atWidth (w : Arm64.RegWidth) (v : Word) : Word :=
  match w with
  | .W32 => (v.truncate 32).zeroExtend 64
  | .W64 => v

/-- `m + 1` is a power of two `2^len`: the length of the low mask `m`. -/
def lowMaskLen (m : Nat) : Option Nat :=
  if 2 ^ Nat.log2 (m + 1) = m + 1 then some (Nat.log2 (m + 1)) else none

/-- `m = 2^j − 2^k` (a run of ones from bit `k` to bit `j − 1`): `(j, k)`. -/
def runMask (N m : Nat) : Option (Nat × Nat) :=
  let low := m - (m &&& (m - 1))
  let k := Nat.log2 low
  let j := Nat.log2 (m + low)
  if 2 ^ k = low ∧ 2 ^ j = m + low ∧ j ≤ N then some (j, k) else none

/-- `a · b` when one of them is a constant. -/
def mulConst (a b : IExpr) : Option IExpr :=
  if a.terms.isEmpty then some (b.smul a.const)
  else if b.terms.isEmpty then some (a.smul b.const)
  else none

/-- The register an instruction writes, facts on fresh `x` (and `x + 1`), and the written
    expression, for the instructions whose value the rules follow. -/
def valInfo (S : Ty) (x : Var) (pc : Word) : Arm64.Instr → Option (Arm64.Reg × List Constr × IExpr)
  | .moveWide w .MOVK rd imm hw =>
    match readTy S rd with
    | some e =>
      if e.terms.isEmpty then
        some (rd, [], .lit (mwWord w .MOVK (BitVec.ofInt 64 e.const) imm hw).toNat)
      else none
    | none => none
  | .moveWide w op rd imm hw => some (rd, [], .lit (mwWord w op 0 imm hw).toNat)
  | .bitfield w op rd rn immr imms =>
    match readTy S rn with
    | some e => (bfVal x w op e immr imms).map fun r => (rd, r)
    | none => none
  | .logicalImm w .ORR rd .xzr mask => some (rd, [], .lit (atWidth w mask).toNat)
  | .logicalImm w .AND rd rn mask =>
    match readTy S rn with
    | some e =>
      match lowMaskLen (atWidth w mask).toNat with
      | some len => some (rd, lowFacts x len e, .var x)
      | none =>
        -- a run of ones `2^j − 2^k`: `e` modulo 2^j, rounded down to a multiple of 2^k
        match runMask (wBits w) (atWidth w mask).toNat with
        | some (j, k) => some (rd, lowFacts x j e ++ alignFacts x (x + 1) k, .var (x + 1))
        | none => none
    | none => none
  -- `mvn` (`orn rd, xzr, rm`): the complement, −1 − e modulo 2^64
  | .logicalShift .W64 .ORN rd .xzr rm .LSL 0 =>
    (readTy S rm).map fun e => (rd, [], (IExpr.lit (-1)).sub e)
  -- `adr`/`adrp`: the instruction's address is known, so the result is a constant
  | .adr page rd off => some (rd, [], .lit (adrVal pc page off))
  | .dataProc3 w op rd rn rm ra =>
    if op = .MADD ∨ op = .MSUB then
      match readTy S rn, readTy S rm, readTy S ra with
      | some a, some b, some c =>
        match mulConst a b with
        | some p =>
          let r := if op = .MADD then c.add p else c.sub p
          if w = .W64 then some (rd, [], r) else some (rd, lowFacts x 32 r, .var x)
        | none => none
      | _, _, _ => none
    else none
  | _ => none

/-- `2^k ∣ x ⇔ 2^k ∣ a ∧ 2^k ∣ b` (the RV64 `orBitFact`). -/
def orBit (k : Nat) (x : Var) (a b : IExpr) : Constr :=
  .or (.and (.dvd (2 ^ k) (.var x)) (.and (.dvd (2 ^ k) a) (.dvd (2 ^ k) b)))
    (.and (.not (.dvd (2 ^ k) (.var x))) (.not (.and (.dvd (2 ^ k) a) (.dvd (2 ^ k) b))))

/-- `orr rd, rn, rm` of two registers (`rn` not `xzr`, which is `mov`): a fresh word `x` with
    `2^k ∣ x ⇔ 2^k ∣ a ∧ 2^k ∣ b` for `k ≤ 4` (an alignment test of both operands at once). -/
def orrInfo (S : Ty) (x : Var) : Arm64.Instr → Option (Arm64.Reg × List Constr × IExpr)
  | .logicalShift w .ORR rd rn rm .LSL 0 =>
    if rn = .xzr then none
    else match readTy S rn, readTy S rm with
      | some a, some b =>
        some (rd, [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ wBits w))] ++
          [1, 2, 3, 4].map (fun k => orBit k x a b), .var x)
      | _, _ => none
  | _ => none

/-- `valInfo`, else `orrInfo`. -/
def valInfo' (S : Ty) (x : Var) (pc : Word) (i : Arm64.Instr) :
    Option (Arm64.Reg × List Constr × IExpr) :=
  (valInfo S x pc i).orElse fun _ => orrInfo S x i

/-- A load through x0 to x30 (not sp, so no alignment check): the base, the address, the base
    register's value after the write-back, and facts about `y`, the variable that stands for a
    32-bit extended index (`[xn, wm, uxtw #k]`, `sxtw`): its low word, zero- or sign-extended. -/
def ldrAddr (S : Ty) (y : Var) : Arm64.AddrMode → Option (Arm64.Reg × IExpr × Option IExpr × List Constr)
  | .Offset base off | .UnscaledOffset base off =>
    ((src? base).bind S.reg).map fun e => (base, e.add (.lit off.toInt), none, [])
  | .PreIndex base off =>
    ((src? base).bind S.reg).map fun e =>
      (base, e.add (.lit off.toInt), some (e.add (.lit off.toInt)), [])
  | .PostIndex base off =>
    ((src? base).bind S.reg).map fun e => (base, e, some (e.add (.lit off.toInt)), [])
  | .RegOffset base index ext amt =>
    match (src? base).bind S.reg, readTy S index with
    | some e, some i =>
      if amt < 64 then
        if ext = .UXTX ∨ ext = .SXTX then some (base, e.add (i.smul (2 ^ amt)), none, [])
        else if ext = .UXTW then
          some (base, e.add ((IExpr.var y).smul (2 ^ amt)), none,
            [.le (.lit 0) (.var y), .lt (.var y) (.lit (2 ^ 32)), .dvd (2 ^ 32) (i.sub (.var y))])
        else if ext = .SXTW then
          some (base, e.add ((IExpr.var y).smul (2 ^ amt)), none,
            [.le (.lit (-2 ^ 31)) (.var y), .lt (.var y) (.lit (2 ^ 31)), .dvd (2 ^ 32) (i.sub (.var y))])
        else none
      else none
    | _, _ => none

/-- What the checker needs about one function. -/
structure Fn where
  sig : Sig
  entry : Word
  size : Nat
  /-- The variable standing for the entry value of each kept register: x30, then
      `preservedRegs` (x19 to x29, sp). -/
  regVar : List (Reg × Var)
  loops : List Loop := []
  /-- The record: the type before each instruction, by index. -/
  types : List (Nat × Ty)
  /-- Dense form of the same proof input, used by the certificate exporter.
      When supplied it is the point-state record checked by every edge and rule. -/
  indexedTypes : Option (Array (Option Ty)) := none
  /-- Fresh variables are allocated from here up. -/
  fresh : Nat
  entryCerts : CertMode := .search
  /-- The functions a `bl` may go to: entry address and signature (verified or external, as
      the program's theorem assumes them). -/
  callees : List (Word × Sig) := []
  /-- For each `blr`, by its index, the callees it may go to (their entry addresses). -/
  blrs : List (Nat × List Word) := []
  /-- The last instruction may be a call (`bl` to a callee whose exit condition is false, as
      `panic_bounds_check`): the address after the code is then a return address, kept out of
      the callees' domains (`span`, `apartFrom`). -/
  lastCall : Bool := false
  /-- The order τ of the points (word indices; RISC-V's natural loops): a
      loop is an interval of τ and an edge that does not go up in τ is a back edge. Empty: the
      address order. `structOk` requires τ empty or a permutation of the points. -/
  tau : List Nat := []
  /-- The variable standing for the entry low half of each of v8 to v15 the function saves and
      restores (by number). Empty: the function writes none of them. -/
  vVar : List (Nat × Var) := []
  /-- Entailments proved outside the checker (residual obligations; `Fn.assuming`), usable at
      every point (`STy.byLemma`). -/
  lemmas : List Lemma := []
  deriving Repr

/-- The registers the return check compares with their entry values. -/
def keptRegs : List Reg := Reg.x30 :: preservedRegs

namespace Fn
variable (f : Fn)

def pcOf (k : Nat) : Word := f.entry + BitVec.ofNat 64 (4 * k)
def tyAt (k : Nat) : Option Ty :=
  match f.indexedTypes with
  | none => f.types.lookup k
  | some types => types[k]?.getD none
def loopAt (k : Nat) : Option Loop := f.loops.find? (·.head == k)

/-- The position of point `k` in τ (the address itself when the record has no order). -/
def pos (k : Nat) : Nat := if f.tau = [] then k else f.tau.idxOf k

/-- Point `k` lies in the loop's interval of τ. -/
def inLoop (L : Loop) (k : Nat) : Bool := f.pos L.head ≤ f.pos k && f.pos k ≤ f.pos L.last

/-- A capability of the signature whose meaning depends on no token footprint: a byte range
    that is not a heap unit. -/
def isStatic (c : Cap) : Bool := match c.kind with
  | .bytes b => !b.heap
  | .token _ => false

/-- The capabilities held throughout: the signature's static ones (tokens and heap units are
    `Ty.own`), numbered by their place among the entry capabilities. -/
def caps : List HCap :=
  (f.sig.entryCaps.zipIdx.filter fun (c, _) => isStatic c).map fun (c, i) =>
    { id := i, cap := c, origin := some i }

/-- The entry capabilities that are not static: held in `Ty.own` from the entry. -/
def ownInit : List HCap :=
  (f.sig.entryCaps.zipIdx.filter fun (c, _) => !isStatic c).map fun (c, i) =>
    { id := i, cap := c, origin := some i }

/-- Parameters and entry values: never rebound. -/
def protectedVars : List Var := f.sig.params ++ f.regVar.map (·.2) ++ f.vVar.map (·.2)



/-- The type as the entailment procedure reads it: facts, and the capabilities' facts. -/
def sty (S : Ty) : STy :=
  { regs := [], facts := S.facts, caps := f.caps ++ S.own, certs := S.certs, lemmas := f.lemmas }

/-- The same with the static capabilities only: what a call may lend (`Typed.Fn.lends`). -/
def styS (S : Ty) : STy :=
  { regs := [], facts := S.facts, caps := f.caps, certs := S.certs, lemmas := f.lemmas }

def ent (S : Ty) (ψ : Constr) : Bool := (f.sty S).ent ψ
def entEqMod (S : Ty) (a b : IExpr) : Bool := (f.sty S).entEqMod a b

/-- The type at the entry, from the signature. -/
def initTy : Ty where
  regs := f.sig.inRegs ++ f.regVar.map (fun p => (p.1, .var p.2))
  facts := f.sig.pre ::
    (match f.regVar.lookup Reg.sp with
     | some x => [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64)), .dvd 16 (.var x),
                  .le (.lit f.sig.stack) (.var x)]
     | none => [])
  certs := f.entryCerts
  own := f.ownInit

/-! ### Edges -/

def flagsSub (S : Ty) (θ : Subst) : Option Flags → Option Flags → Bool
  | _, none => true
  | some fl, some fl' => fl.sub == fl'.sub && fl.w32 == fl'.w32 && f.entEqMod S fl.a (fl'.a.subst θ) &&
      f.entEqMod S fl.b (fl'.b.subst θ)
  | none, some _ => false

/-- Compare carried facts at their original positions first. Transitions
commonly change just a few facts; replay must not search the entire input
context again for every fact carried unchanged into the next point. -/
def factsSub (S : Ty) (θ : Subst) : List Constr → List Constr → Bool
  | _, [] => true
  | [], goals => goals.all fun p => f.ent S (p.subst θ)
  | p :: known, q :: goals =>
    let goal := q.subst θ
    ((θ.isEmpty && p == q) || (p == goal || f.ent S goal)) && factsSub S θ known goals

/-- `S ≤ θ S'`: every fact, register and the flags of `S'` follow from `S`. -/
def sub (S : Ty) (θ : Subst) (S' : Ty) : Bool :=
  f.factsSub S θ S.facts S'.facts &&
  S'.regs.all (fun (r, e') => match S.reg r with
    | some e => f.entEqMod S e (e'.subst θ)
    | none => false) &&
  f.flagsSub S θ S.flags S'.flags &&
  S'.slots.all (fun (c, e') => match S.slots.lookup c with
    | some e => f.entEqMod S e (e'.subst θ)
    | none => false) &&
  S'.slots4.all (fun (c, e') => match S.slots4.lookup c with
    | some e => f.ent S (.dvd (2 ^ 32) (e.sub (e'.subst θ)))
    | none => false) &&
  S.vdirty.all (S'.vdirty.contains ·) &&
  -- the target's own capabilities: each one of the source's, its footprint inside and its
  -- validity implied (RISC-V's `capSub`), identities distinct
  decide (S'.own.map (·.id)).Nodup &&
  S'.own.all (fun c' => S.own.any fun c => (f.sty S).capSub θ c c')

/-- `edgeOk` along a path that may be taken. -/
def edgeOk0 (k : Option Nat) (S S' : Ty) (k' : Nat) (θ : Subst) : Bool :=
  let back := match k with | some k => decide (f.pos k' ≤ f.pos k) | none => false
  decide (k' < f.size) &&
  θ.all (fun p => !f.protectedVars.contains p.1 &&
    f.loops.all fun K =>
      (match k with
       | some k => !(f.inLoop K k && f.inLoop K k' && !(back && K.head == k'))
       | none => true) || !K.meas.vars.contains p.1) &&
  f.sub S θ S' &&
  (if back && !f.sig.isPartial then
    match f.loopAt k', k with
    | some L, some k => f.inLoop L k && f.ent S (.le (.lit 0) L.meas) &&
        f.ent S (.lt (L.meas.subst θ) L.meas)
    | _, _ => false
   else true)

/-- Check the edge from instruction `k` (or the entry, `k = none`) to `k'`, the type after the
    instruction being `S`: the target's type and the measure, or `S` contradictory (a path
    never taken; the record's joins need not follow it). -/
def edgeOk (k : Option Nat) (S S' : Ty) (k' : Nat) (θ : Subst) : Bool :=
  f.edgeOk0 k S S' k' θ || (decide (k' < f.size) && f.ent S .ff)

/-- The register keys the RISC-V heuristic reads: `STy.reg` makes 0 the zero register, so x_r
    is passed as r + 1 (sp, whose variable is protected, is left out). -/
def heurRegs (S : Ty) : List (Reg × IExpr) :=
  S.regs.filterMap fun (r, e) => if r.val < 31 then some (r + 1, e) else none

def heur (S : Ty) : STy := { regs := heurRegs S, facts := S.facts }

/-- Check the edge; the instantiation is found heuristically (untrusted, `edgeOk` re-checks). -/
def edge (k : Option Nat) (S : Ty) (k' : Nat) : Bool :=
  match f.tyAt k' with
  -- no type at `k'` (past the end, after a call that does not return): the state is infeasible
  | none => f.ent S .ff
  | some S' =>
    -- Straight-line edges generally keep the same variables. Check that
    -- witness first, without rescanning both contexts to infer an empty one.
    ((k.map (· + 1) == some k') && f.edgeOk k S S' k' []) ||
    (    let back := match k with | some k => decide (f.pos k' ≤ f.pos k) | none => false
    let sv := (heur S).vars
    let changed := S'.regs.filterMap fun (r, e') =>
      match e'.asVar with
      | some y => if S.reg r == some e' then none else some y
      | none => none
    let bindable (x : Var) : Bool := !f.protectedVars.contains x &&
      f.loops.all fun K =>
        (match k with
         | some k => !(f.inLoop K k && f.inLoop K k' && !(back && K.head == k'))
         | none => true) || !K.meas.vars.contains x
    let nv := (if back then ((f.loopAt k').map (·.vars)).getD [] else []) ++
      ((heur S').vars.filter (fun x => !sv.contains x)).eraseDups ++
      (changed.filter bindable).eraseDups
    -- a variable a target slot holds alone takes the source slot's value (the registers'
    -- heuristic does not see slots)
    let θs : Subst := nv.filterMap fun y =>
      ((S'.slots.findSome? fun (c, e') => if e'.asVar == some y then S.slots.lookup c else none).orElse
        fun _ => S'.slots4.findSome? fun (c, e') =>
          if e'.asVar == some y then S.slots4.lookup c else none).map (y, ·)
    f.edgeOk k S S' k' (θs ++ (heur S).instantiate (heur S') nv))

/-! ### The rules -/

/-- Fresh variables for the instruction at a point of type `S`. -/
def freshAt (S : Ty) : Var := max f.fresh (S.maxVar + 1)

/-- The index of the instruction at `pcOf k + off`, if it is one of the function's. -/
def target (k : Nat) (off : Word) : Option Nat :=
  let t := f.pcOf k + off
  let j := (t - f.entry).toNat / 4
  if f.pcOf j = t ∧ j < f.size then some j else none

/-- The variable of the entry sp. -/
def spVar : Option Var := f.regVar.lookup Reg.sp

/-- The `n` bytes at `e` lie in the function's stack, `[sp₀ − stack, sp₀)` (`Spec.stackRegion`). -/
def stackFor (S : Ty) (e : IExpr) (n : Nat) : Bool :=
  match f.spVar with
  | some x => f.ent S (.le ((IExpr.var x).add (.lit (-(f.sig.stack : Int)))) e) &&
      f.ent S (.le (e.add (.lit n)) (.var x))
  | none => false

/-- `e` is `sp₀ + c`, syntactically: every term is on sp₀'s variable, the coefficients sum to 1. -/
def offOf (e : IExpr) : Option Int :=
  f.spVar.bind fun x =>
    if e.terms.all (fun t => t.2 == x) && (e.terms.map (·.1)).sum == 1 then some e.const else none

/-- An access through sp needs sp 16-byte aligned (upstream's `checkAddrSPAligned`). -/
def spOk (S : Ty) (base : Arm64.Reg) : Bool :=
  match base with
  | .sp => match S.reg Reg.sp with
    | some e => f.ent S (.dvd 16 e)
    | none => false
  | _ => true

/-- The slots after a store of `n` bytes of `v` at `e` in the stack: the overlapped ones go; an
    8-byte store at a known offset becomes a slot. An unknown offset forgets them all. -/
def slotsAfter (S : Ty) (e : IExpr) (n : Nat) (v : Option IExpr) : List (Int × IExpr) :=
  Generic.Typed.Slots.after S.slots 8 (f.offOf e) n v

/-- The 4-byte slots after a store of `n` bytes of `v` at `e` in the stack, as `slotsAfter`. -/
def slots4After (S : Ty) (e : IExpr) (n : Nat) (v : Option IExpr) : List (Int × IExpr) :=
  Generic.Typed.Slots.after S.slots4 4 (f.offOf e) n v

/-- The capability a load of `n` bytes at `e` uses: held, guard entailed, range entailed. -/
def capFor (S : Ty) (e : IExpr) (n : Nat) : Bool :=
  (f.caps ++ S.own).any fun c => match c.cap.kind with
    | .bytes b => Generic.Typed.byteAccessCheck (f.ent S) (f.ent S c.cap.guard) b e (.lit n)
    | .token _ => false

/-- The type after a load's base write-back, if it has one. -/
def wbTy (S : Ty) (base : Arm64.Reg) : Option IExpr → Ty
  | some e' => (write S base e').getD S
  | none => S

/-- The capability a store of `n` bytes at `e` uses: held writable (exclusive), guard and range
    entailed. -/
def capForW (S : Ty) (e : IExpr) (n : Nat) : Bool :=
  (f.caps ++ S.own).any fun c => c.cap.exclusive && match c.cap.kind with
    | .bytes b => Generic.Typed.byteAccessCheck (f.ent S) (f.ent S c.cap.guard) b e (.lit n)
    | .token _ => false

/-- The points a call may return to: the code, and the address after it when `lastCall`. -/
def span : Nat := if f.lastCall then f.size + 1 else f.size

/-- No capability's validity depends on the memory (bytes without fields, no tokens), so a
    store keeps them all valid. -/
def fieldless : Bool :=
  f.caps.all fun c => match c.cap.kind with
    | .bytes b => b.fields.isEmpty
    | .token _ => false

/-- A store of `n` bytes of the value `v` at `e` keeps every static capability valid: its fields
    (if any) are missed or overwritten with their types (`Generic.Typed.fieldsStoreOk`, M6's
    shared store rule); no tokens. Every capability without fields passes, so this accepts
    what `fieldless` does. -/
def storeKeeps (S : Ty) (e : IExpr) (n : Nat) (v : Option IExpr) : Bool :=
  f.caps.all fun c => match c.cap.kind with
    | .bytes b => Generic.Typed.fieldsStoreOk (f.ent S) 8 b e n v
    | .token _ => false

/-- A store (`str`, `strb`, `strh`, `stur…`): through x0 to x30, inside a writable capability; the
    base's write-back as for loads. Not a store (`none`) or rejected (`some none`). -/
def strSuccs (k : Nat) (S : Ty) : Arm64.Instr → Option (Option (List (Nat × Ty)))
  | .str sz rt addr => some <|
    match ldrAddr S (f.freshAt S) addr with
    | some (base, e, wb, ds) =>
      let S1 := S.addFacts ds
      if (f.capForW S1 e sz.bytes || f.stackFor S1 e sz.bytes) &&
          f.storeKeeps S1 e sz.bytes (readTy S1 rt) && f.spOk S1 base &&
          (wb.isNone || rt != base) &&
          Lower.checkAccess (.str sz rt addr) (f.pcOf k) true (Lower.accessSize sz) addr then
        let S2 := wbTy S1 base wb
        some [(k + 1, if f.stackFor S1 e sz.bytes then
          { S2 with slots := f.slotsAfter S1 e sz.bytes (readTy S rt),
                    slots4 := f.slots4After S1 e sz.bytes (readTy S rt) } else S2)]
      else none
    | none => none
  | _ => none

/-- The bytes of one register of a pair at width `w`. -/
def pairBytes : Arm64.RegWidth → Nat
  | .W32 => 4
  | .W64 => 8

/-- A SIMD/FP data-processing instruction (audit A-11): the general register it may write and
    the vector register it may write. `none`: not one (or a form the profile leaves out). The
    rule types no vector register; it only keeps v8 to v15 (callee-saved) unwritten. -/
def simdDst : Arm64.Instr → Option (Option Arm64.Reg × Option (BitVec 5))
  | .fmovGprVec _ _ _ opcode _ rd =>
    if opcode = 0b110 ∨ opcode = 0b000 ∨ opcode = 0b001 ∨ opcode = 0b100 ∨ opcode = 0b101 then
      some (some (Arm64.Reg.fromZRBits rd), none)
    else some (none, some rd)
  | .fpFixedConv _ _ rmode _ _ _ rd =>
    if rmode = 0b11 then some (some (Arm64.Reg.fromZRBits rd), none) else some (none, some rd)
  | .simdInsDup _ op _ imm4 _ rd =>
    if op = false ∧ (imm4 = 0b0111 ∨ imm4 = 0b0101) then some (some (Arm64.Reg.fromZRBits rd), none)
    else some (none, some rd)
  | .fpCompare .. | .fpCondCompare .. => some (none, none)
  | .fpDataProc1 _ _ _ rd | .fpDataProc2 _ _ _ _ rd | .fpImm _ _ rd | .fpCondSelect _ _ _ _ rd
  | .fpDataProc3 _ _ _ _ _ _ rd | .simdThreeSame _ _ _ _ _ _ rd | .simdTwoRegMisc _ _ _ _ _ rd
  | .simdAcrossLanes _ _ _ _ _ rd | .simdPermute _ _ _ _ _ rd | .simdExt _ _ _ _ rd
  | .simdTbl _ _ _ _ _ rd | .simdAddpScalar _ rd | .simdDupScalar _ _ rd | .simdPmull _ _ _ _ rd
  | .simdThreeDiff _ _ _ _ _ _ rd => some (none, some rd)
  | .simdImmShift _ _ immh _ opc _ rd =>
    if (immh = 0 ∧ opc.getLsbD 0 = true) ∨ (immh ≠ 0 ∧ opc = 0b11101) then none
    else some (none, some rd)
  | _ => none

/-- The SIMD/FP data-processing instruction leaves the flags alone (all but the compares). -/
def simdKeepsFlags : Arm64.Instr → Bool
  | .fpCompare .. | .fpCondCompare .. => false
  | _ => true

/-- The instruction runs on (upstream models its form): from one state, so from every state
    (`Sound/Simd.lean`: a SIMD/FP step faults for every state or for none). -/
def simdRuns (i : Arm64.Instr) : Bool := decide ((A64.exec i {}).status = .Running)

/-- The scalar register file is unchanged by a vector-only value operation. -/
def simdPureTy (S : Ty) (op : Lower.VectorOp) : Option Ty :=
  match simdDst op.val with
  | some (none, v) =>
    if simdRuns op.val then
      let S0 := v.elim S S.markV
      some { S0 with flags := if simdKeepsFlags op.val then S0.flags else none }
    else none
  | _ => none

/-- A SIMD/FP data-processing step (audit A-11): the general register it may write becomes an
    unknown word, the flags unknown after a compare (kept otherwise); no vector register is
    typed, and one of v8 to v15 it writes is marked (`Ty.markV`: its entry low half is gone). -/
def simdSuccs (k : Nat) (S : Ty) (i : Arm64.Instr) : Option (List (Nat × Ty)) :=
  match simdDst i with
  | some (g, v) =>
    if simdRuns i && Lower.checkSimdShape i then
      let S0 := match v with | some j => S.markV j | none => S
      (match g with
       | some r => writeAny S0 r (f.freshAt S0)
       | none => some S0).map fun (S' : Ty) =>
        [(k + 1, { S' with flags := if simdKeepsFlags i then S'.flags else none })]
    else none
  | none => none

/-- Not v8 to v15 (whose low halves are callee-saved). -/
def vFree (j : BitVec 5) : Bool := !(8 ≤ j.toNat && j.toNat < 16)

/-- What a store of the d register `vt` leaves in its stack slot: the entry low half's variable,
    when `vt` is one of v8 to v15 and still holds it. -/
def vSaved (S : Ty) (vt : BitVec 5) : Option IExpr :=
  if vFree vt || S.vdirty.contains vt.toNat then none else (f.vVar.lookup vt.toNat).map .var

/-- A d register loaded from a stack slot holding its entry low half. -/
def vBack (S : Ty) (sz : Arm64.SimdMemSize) (vt : BitVec 5) (e : IExpr) : Bool :=
  match sz, f.vVar.lookup vt.toNat, (f.offOf e).bind (S.slots.lookup ·) with
  | .D64, some x, some v => f.stackFor S e 8 && f.entEqMod S v (.var x)
  | _, _, _ => false

/-- After a load of `vt` from `e`: a d register loaded from a stack slot holding its entry low
    half holds it again, any other load marks it. -/
def vLoad (S : Ty) (sz : Arm64.SimdMemSize) (vt : BitVec 5) (e : IExpr) : Ty :=
  if f.vBack S sz vt e then S.cleanV vt.toNat else S.markV vt

/-- The type after an 8-byte store of `v` (if known) at `e` in the stack. -/
def dStore (S : Ty) (e : IExpr) (v : Option IExpr) : Ty :=
  { S with slots := f.slotsAfter S e 8 v, slots4 := f.slots4After S e 8 none }

/-- SIMD/FP loads and stores (`ldr`/`str` of b/h/s/d/q registers, `ldp`/`stp` of them, `ld1`/`st1`
    of whole registers; audit A-11): a load inside a held capability or the stack, a store inside
    a held writable capability (which keeps the stack's slots) or, for d registers, the stack
    (8-byte slots: how v8 to v15 are saved). A load writes no general register but the base's
    write-back. `none`: not one. -/
def simdMemCoreSuccs (k : Nat) (S : Ty) : Arm64.Instr → Option (List (Nat × Ty))
  | .ldrSimd sz vt addr =>
    (ldrAddr S (f.freshAt S) addr).bind fun (base, e, wb, ds) =>
      let S1 := S.addFacts ds
      if (f.capFor S1 e sz.bytes || f.stackFor S1 e sz.bytes) && f.spOk S1 base then
        some [(k + 1, wbTy (f.vLoad S1 sz vt e) base wb)]
      else none
  | .ldpSimd sz vt1 vt2 addr =>
    (ldrAddr S (f.freshAt S) addr).bind fun (base, e, wb, ds) =>
      let S1 := S.addFacts ds
      if (f.capFor S1 e (2 * sz.bytes) || f.stackFor S1 e (2 * sz.bytes)) && f.spOk S1 base then
        some [(k + 1, wbTy (f.vLoad (f.vLoad S1 sz vt1 e) sz vt2 (e.add (.lit sz.bytes))) base wb)]
      else none
  | .strSimd sz vt addr =>
    (ldrAddr S (f.freshAt S) addr).bind fun (base, e, wb, ds) =>
      let S1 := S.addFacts ds
      if f.capForW S1 e sz.bytes && f.fieldless && f.spOk S1 base then
        some [(k + 1, wbTy S1 base wb)]
      else if sz == .D64 && f.stackFor S1 e 8 && f.fieldless && f.spOk S1 base then
        some [(k + 1, wbTy (f.dStore S1 e (f.vSaved S1 vt)) base wb)]
      else none
  | .stpSimd sz vt1 vt2 addr =>
    (ldrAddr S (f.freshAt S) addr).bind fun (base, e, wb, ds) =>
      let S1 := S.addFacts ds
      if f.capForW S1 e (2 * sz.bytes) && f.fieldless && f.spOk S1 base then
        some [(k + 1, wbTy S1 base wb)]
      else if sz == .D64 && f.stackFor S1 e 16 && f.fieldless && f.spOk S1 base then
        some [(k + 1, wbTy (f.dStore (f.dStore S1 e (f.vSaved S1 vt1)) (e.add (.lit 8))
          (f.vSaved S1 vt2)) base wb)]
      else none
  | .simdLd1r _ size rn postIdx rm vt =>
    let n := (Arm64.MemWidth.ofBits size).bytes
    match (src? rn).bind S.reg with
    | some e =>
      if (f.capFor S e n || f.stackFor S e n) && f.spOk S rn then
        let S' := S.markV vt
        if postIdx then
          (if rm == 31#5 then some (IExpr.lit n) else readTy S (Arm64.Reg.fromZRBits rm)).bind fun d =>
            (write S' rn (e.add d)).map fun S'' => [(k + 1, S'')]
        else some [(k + 1, S')]
      else none
    | none => none
  -- `ld1`/`st1` (multiple structures, one to four registers) at the base register's value; a
  -- post-index adds the size or a register
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    let n := nregs * (Arm64.SimdMemSize.ofQ q).bytes
    match (src? rn).bind S.reg with
    | some e =>
      let ok := if isLoad then f.capFor S e n || f.stackFor S e n else f.capForW S e n && f.fieldless
      let S' := if isLoad then S.markVs vt nregs else S
      if ok && f.spOk S rn && 0 < nregs then
        if postIdx then
          (if rm == 31#5 then some (IExpr.lit n) else readTy S (Arm64.Reg.fromZRBits rm)).bind fun d =>
            (write S' rn (e.add d)).map fun S'' => [(k + 1, S'')]
        else some [(k + 1, S')]
      else none
    | none => none
  | _ => none

def simdMemSuccs (k : Nat) (S : Ty) (i : Arm64.Instr) : Option (List (Nat × Ty)) :=
  if Lower.checkVectorMemory (f.pcOf k) i then f.simdMemCoreSuccs k S i else none

/-- A register pair through a held capability (`stp`/`ldp` of x or w registers, not `ldpsw`):
    both words inside one capability (writable and exclusive for `stp`, which keeps the stack's
    slots: a capability is apart from the stack); `ldp` gives each register a fresh value below
    `2^(8·bytes)`. `none`: not such a pair, and the stack's pair rule is tried next. -/
def pairMemSuccs (k : Nat) (S : Ty) : Arm64.Instr → Option (List (Nat × Ty))
  | .stp w rt1 rt2 addr =>
    match ldrAddr S (f.freshAt S) addr with
    | some (base, e, wb, ds) =>
      let S1 := S.addFacts ds
      if f.capForW S1 e (2 * pairBytes w) && f.fieldless && f.spOk S1 base &&
          (wb.isNone || (rt1 != base && rt2 != base)) && Lower.checkStorePair w rt1 rt2 addr then
        some [(k + 1, wbTy S1 base wb)]
      else none
    | none => none
  | .ldp w false rt1 rt2 addr =>
    match ldrAddr S (f.freshAt S) addr, gpr? rt1, gpr? rt2 with
    | some (base, e, wb, ds), some _, some _ =>
      let S1 := S.addFacts ds
      if f.capFor S1 e (2 * pairBytes w) && f.spOk S1 base && rt1 != rt2 &&
          (wb.isNone || (rt1 != base && rt2 != base)) && Lower.checkLoadPair w false rt1 rt2 addr then
        ((writeBelow (wbTy S1 base wb) rt1 (f.freshAt S1) (2 ^ (8 * pairBytes w))).bind
          fun S2 => writeBelow S2 rt2 (f.freshAt S2) (2 ^ (8 * pairBytes w))).map
          fun S' => [(k + 1, S')]
      else none
    | _, _, _ => none
  | _ => none

/-- A register pair through the stack (`stp`/`ldp` of x registers, the frame's save and restore):
    each word a slot. `ldp` needs both slots known. Not a pair (`none`) or rejected (`some none`). -/
def pairSuccs (k : Nat) (S : Ty) : Arm64.Instr → Option (Option (List (Nat × Ty)))
  | .stp .W64 rt1 rt2 addr => some <|
    match ldrAddr S (f.freshAt S) addr with
    | some (base, e, wb, ds) =>
      let S1 := S.addFacts ds
      if f.stackFor S1 e 16 && f.fieldless && f.spOk S1 base &&
          (wb.isNone || (rt1 != base && rt2 != base)) && Lower.checkStorePair .W64 rt1 rt2 addr then
        let sl1 := f.slotsAfter S1 e 8 (readTy S rt1)
        let sl2 := f.slotsAfter { S1 with slots := sl1 } (e.add (.lit 8)) 8 (readTy S rt2)
        some [(k + 1, { wbTy S1 base wb with slots := sl2, slots4 := f.slots4After S1 e 16 none })]
      else none
    | none => none
  | .ldp .W64 false rt1 rt2 addr => some <|
    match ldrAddr S (f.freshAt S) addr with
    | some (base, e, wb, ds) =>
      let S1 := S.addFacts ds
      if f.stackFor S1 e 16 && f.spOk S1 base && rt1 != rt2 &&
          (wb.isNone || (rt1 != base && rt2 != base)) && Lower.checkLoadPair .W64 false rt1 rt2 addr then
        match (f.offOf e).bind fun c => S1.slots.lookup c,
            (f.offOf (e.add (.lit 8))).bind fun c => S1.slots.lookup c with
        | some a, some b =>
          ((write (wbTy S1 base wb) rt1 a).bind fun S2 => write S2 rt2 b).map fun S' => [(k + 1, S')]
        | _, _ => none
      else none
    | none => none
  | _ => none

/-- A load's successor (the `ldr` rule): a stack slot's value when the load reads it whole,
    else a fresh value below the width's bound. -/
def ldrSuccs (k : Nat) (S : Ty) (w : Arm64.RegWidth) (sz : Arm64.MemWidth) (signed : Bool)
    (rt : Arm64.Reg) (addr : Arm64.AddrMode) : Option (List (Nat × Ty)) :=
  match ldrAddr S (f.freshAt S) addr, gpr? rt with
  | some (base, e, wb, ds), some _ =>
    -- the index's facts first, then the loaded value as the next fresh variable
    let S1 := S.addFacts ds
    if (f.capFor S1 e sz.bytes || f.stackFor S1 e sz.bytes) && f.spOk S1 base &&
        (wb.isNone || rt != base) &&
        Lower.checkAccess (.ldr w sz signed rt addr) (f.pcOf k) false (Lower.accessSize sz signed) addr then
      let hit := if f.stackFor S1 e sz.bytes && sz == .X64 && w == .W64 && !signed then
        (f.offOf e).bind fun c => S1.slots.lookup c else none
      let hit4 := if f.stackFor S1 e sz.bytes && sz == .W32 && (!signed || w == .W64) then
        (f.offOf e).bind fun c => S1.slots4.lookup c else none
      match hit, hit4 with
      | some v, _ => (write (wbTy S1 base wb) rt v).map fun S' => [(k + 1, S')]
      | none, some v =>
        -- a 4-byte slot's value: zero-extended (`ldr w`) or sign-extended (`ldrsw`)
        if signed then
          let r := srepT (2 ^ 32) (f.freshAt S1) v
          (write (wbTy S1 base wb) rt r.1).map fun S' => [(k + 1, S'.addFacts r.2)]
        else (write32 (wbTy S1 base wb) rt (f.freshAt S1) v).map fun S' => [(k + 1, S')]
      | none, none => (writeBelow (wbTy S1 base wb) rt (f.freshAt S1) (loadBound sz signed)).map
          fun S' => [(k + 1, S')]
    else none
  | _, _ => none

/-- What condition `cond` says about the flags, as facts on the representatives of the operands
    (fresh `x` and `x + 1` when needed) and the condition itself: `(defs, p)` with the defs true
    and `p` holding exactly when the condition does. Unsigned and signed comparisons after a
    subtraction; equality after either. `none`: the rules know nothing (N, V alone). -/
def condInfo (x : Var) (fl : Flags) : Arm64.CondCode → Option (List Constr × Constr)
  | .EQ => some ([], eqZ fl)
  | .NE => some ([], .not (eqZ fl))
  | c =>
    if fl.sub then
      let ua := urepT fl.modulus x fl.a
      let ub := urepT fl.modulus (x + 1) fl.b
      let sa := srepT fl.modulus x fl.a
      let sb := srepT fl.modulus (x + 1) fl.b
      match c with
      | .CS => some (ua.2 ++ ub.2, .le ub.1 ua.1)
      | .CC => some (ua.2 ++ ub.2, .lt ua.1 ub.1)
      | .HI => some (ua.2 ++ ub.2, .lt ub.1 ua.1)
      | .LS => some (ua.2 ++ ub.2, .le ua.1 ub.1)
      | .GE => some (sa.2 ++ sb.2, .le sb.1 sa.1)
      | .LT => some (sa.2 ++ sb.2, .lt sa.1 sb.1)
      | .GT => some (sa.2 ++ sb.2, .lt sb.1 sa.1)
      | .LE => some (sa.2 ++ sb.2, .le sa.1 sb.1)
      | _ => none
    else
      -- after `a + b`: C is the carry out of the unsigned sum, N ≠ V the sign of the signed sum
      let ua := urepT fl.modulus x fl.a
      let ub := urepT fl.modulus (x + 1) fl.b
      let sa := srepT fl.modulus x fl.a
      let sb := srepT fl.modulus (x + 1) fl.b
      let M : IExpr := .lit (fl.modulus : Int)
      match c with
      | .CS => some (ua.2 ++ ub.2, .le M (ua.1.add ub.1))
      | .CC => some (ua.2 ++ ub.2, .lt (ua.1.add ub.1) M)
      | .HI => some (ua.2 ++ ub.2, .lt M (ua.1.add ub.1))
      | .LS => some (ua.2 ++ ub.2, .le (ua.1.add ub.1) M)
      | .GE => some (sa.2 ++ sb.2, .le (.lit 0) (sa.1.add sb.1))
      | .LT => some (sa.2 ++ sb.2, .lt (sa.1.add sb.1) (.lit 0))
      | .GT => some (sa.2 ++ sb.2, .lt (.lit 0) (sa.1.add sb.1))
      | .LE => some (sa.2 ++ sb.2, .le (sa.1.add sb.1) (.lit 0))
      | _ => none

/-- `csel`/`csinc` (also `cset`, `cinc`) after flags the rules know: the result is a fresh `y`
    (after `condInfo`'s two) at the instruction's width, the first operand's value where the
    condition holds and the second's (plus one for `csinc`) where it does not. Otherwise `none`
    (the data-processing default: an unknown word). -/
def selSuccs (k : Nat) (S : Ty) : Arm64.Instr → Option (List (Nat × Ty))
  | .condSelect w op rd rn rm cond =>
    match S.flags with
    | some fl =>
      if op = .CSEL ∨ op = .CSINC then
        match condInfo (f.freshAt S) fl cond, readTy S rn, readTy S rm with
        | some (ds, p), some a, some b =>
          let y : Var := f.freshAt S + 2
          let M : Nat := if w = .W32 then 2 ^ 32 else 2 ^ 64
          let b' := if op = .CSINC then b.add (.lit 1) else b
          let sel := Constr.or (.and p (.dvd M ((IExpr.var y).sub a)))
            (.and (.not p) (.dvd M ((IExpr.var y).sub b')))
          (write S rd (.var y)).map fun S' =>
            [(k + 1, S'.addFacts (ds ++ [.le (.lit 0) (.var y), .lt (.var y) (.lit M), sel]))]
        | _, _, _ => none
      else none
    | none => none
  | _ => none

/-- The successors of instruction `k` (type `S`) and the types after it; `none` rejects it. -/
def succs (k : Nat) (S : Ty) : Arm64.Instr → Option (List (Nat × Ty))
  | .moveWide .W64 .MOVZ rd imm hw =>
    (write S rd (.lit ((imm.toNat * 2 ^ hw : Nat) : Int))).map fun S' => [(k + 1, S')]
  | .logicalShift .W64 .ORR rd .xzr rm .LSL amt =>
    match readTy S rm with
    | some e => if amt < 64 then (write S rd (e.smul (2 ^ amt))).map fun S' => [(k + 1, S')]
        else (writeAny S rd (f.freshAt S)).map fun S' => [(k + 1, S')]
    | none => (writeAny S rd (f.freshAt S)).map fun S' => [(k + 1, S')]
  | .addSubShift .W64 op rd rn rm .LSL amt =>
    if amt < 64 then
      match readTy S rn, readTy S rm with
      | some a, some b => (addSubTy S op rd a (b.smul (2 ^ amt))).map fun S' => [(k + 1, S')]
      | _, _ => (addSubAny S op rd (f.freshAt S)).map fun S' => [(k + 1, S')]
    else none
  | .addSubImm .W64 op rd rn imm sh =>
    if rd = .sp ∧ flagOp op then none
    else match readTy S rn with
    | some a => (addSubTy S op rd a (.lit (if sh then imm.toNat * 4096 else imm.toNat))).map
        fun S' => [(k + 1, S')]
    | none => (addSubAny S op rd (f.freshAt S)).map fun S' => [(k + 1, S')]
  -- 32-bit forms: the operands' low words, a zero-extended 32-bit result
  | .logicalShift .W32 .ORR rd .xzr rm .LSL amt =>
    match readTy S rm with
    | some e => if amt < 32 then (write32 S rd (f.freshAt S) (e.smul (2 ^ amt))).map fun S' => [(k + 1, S')]
        else (writeAny S rd (f.freshAt S)).map fun S' => [(k + 1, S')]
    | none => (writeAny S rd (f.freshAt S)).map fun S' => [(k + 1, S')]
  | .addSubShift .W32 op rd rn rm .LSL amt =>
    if amt < 32 then
      match readTy S rn, readTy S rm with
      | some a, some b => (addSubTy32 S op rd (f.freshAt S) a (b.smul (2 ^ amt))).map fun S' => [(k + 1, S')]
      | _, _ => (addSubAny S op rd (f.freshAt S)).map fun S' => [(k + 1, S')]
    else none
  | .addSubImm .W32 op rd rn imm sh =>
    if rd = .sp then none
    else match readTy S rn with
    | some a => (addSubTy32 S op rd (f.freshAt S) a (.lit (if sh then imm.toNat * 4096 else imm.toNat))).map
        fun S' => [(k + 1, S')]
    | none => (addSubAny S op rd (f.freshAt S)).map fun S' => [(k + 1, S')]
  | .cbz w nz rt off =>
    match readTy S rt, f.target k off with
    | some e, some j =>
      -- the register at the instruction's width is zero
      let z := Constr.dvd (if w = .W32 then 2 ^ 32 else 2 ^ 64) (e.sub (.lit 0))
      let (taken, fall) := if nz then (Constr.not z, z) else (z, Constr.not z)
      some [(j, S.addFacts [taken]), (k + 1, S.addFacts [fall])]
    -- an untracked register: both ways, nothing learned
    | none, some j => some [(j, S), (k + 1, S)]
    | _, none => none
  | .tbz _ nz rt bit off =>
    match readTy S rt, f.target k off with
    | some e, some j =>
      if bit < 64 then
        -- bit `bit` is 0 exactly when `e` modulo 2^(bit+1), a fresh `x`, is below 2^bit
        let x := f.freshAt S
        let z := Constr.lt (.var x) (.lit (2 ^ bit))
        let (taken, fall) := if nz then (Constr.not z, z) else (z, Constr.not z)
        some [(j, S.addFacts (lowFacts x (bit + 1) e ++ [taken])),
          (k + 1, S.addFacts (lowFacts x (bit + 1) e ++ [fall]))]
      else some [(j, S), (k + 1, S)]
    | none, some j => some [(j, S), (k + 1, S)]
    | _, none => none
  | .bCond cond off =>
    match S.flags, f.target k off with
    | some fl, some j =>
      match condInfo (f.freshAt S) fl cond with
      | some (ds, p) => some [(j, S.addFacts (ds ++ [p])), (k + 1, S.addFacts (ds ++ [.not p]))]
      | none => some [(j, S), (k + 1, S)]
    -- flags the rules do not know: both ways, nothing learned
    | none, some j => some [(j, S), (k + 1, S)]
    | _, none => none
  | .b off => (f.target k off).map fun j => [(j, S)]
  | .ldr w sz signed rt addr => f.ldrSuccs k S w sz signed rt addr

  -- `adr`/`adrp`: the instruction's address is known, so the result is a constant
  -- a conditional compare: flags the rules do not follow
  | .condCompareReg .. | .condCompareImm .. => some [(k + 1, { S with flags := none })]
  | i => match valInfo' S (f.freshAt S) (f.pcOf k) i with
    | some (rd, ds, e) => (write S rd e).map fun S' => [(k + 1, S'.addFacts ds)]
    | none => match f.selSuccs k S i with
      | some r => some r
      | none => match f.pairMemSuccs k S i with
      | some r => some r
      | none => match f.strSuccs k S i with
      | some r => r
      | none => match f.pairSuccs k S i with
      | some r => r
      | none => match f.simdSuccs k S i with
      | some r => some r
      | none => match f.simdMemSuccs k S i with
      | some r => some r
      | none => if isNop i then some [(k + 1, S)] else match dpDest i with
        | some (rd, fl) => (writeAny S rd (f.freshAt S)).map fun S' =>
            [(k + 1, if fl then { S' with flags := none } else S')]
        | none => none

/-- The exit, as the instantiation heuristic reads it (`heur`). -/
def outHeur : STy :=
  { regs := heurRegs { regs := f.sig.outRegs, facts := [] }, facts := [f.sig.post] }

/-- The `take` clause a `give` clause (its `out` variables instantiated by θ) is carved from:
    held (guard entailed), writable if the given range is, the range inside it. -/
def giveFrom (S : Ty) (θ : Subst) (c : Cap) : Option Nat :=
  match c.kind with
  | .bytes x =>
    let b := x.base.subst θ
    let l := x.len.subst θ
    (f.sig.take.zipIdx.find? fun (t, _) => f.ent S t.guard && match t.kind with
      | .bytes y => !y.heap && (x.mode == .ro || y.mode == .rw) &&
          f.ent S (.and (.le y.base b) (.and (.le (b.add l) (y.base.add y.len)) (.le (.lit 0) l)))
      | .token _ => false).map (·.2)
  | .token _ => none

/-- The own heap unit a `heap` give clause is: held, unguarded, without fields, with the
    clause's base and length (instantiated by θ). Its identity. -/
def giveUnit (S : Ty) (θ : Subst) (c : Cap) : Option Nat :=
  match c.kind with
  | .bytes x =>
    (S.own.find? fun e => e.cap.guard == .tt && match e.cap.kind with
      | .bytes y => y.heap && y.fields.isEmpty &&
          f.ent S (.and (.eq y.base (x.base.subst θ)) (.eq y.len (x.len.subst θ)))
      | .token _ => false).map (·.id)
  | .token _ => none

/-- Where a `give` clause comes from: a byte range from a `take` clause (`inl`, its index), a
    heap unit from an own one (`inr`, its identity). -/
def giveSrc (S : Ty) (θ : Subst) (c : Cap) : Option (Nat ⊕ Nat) :=
  if isStatic c then (f.giveFrom S θ c).map Sum.inl else (f.giveUnit S θ c).map Sum.inr

/-- The `give` clauses: each from a `take` clause or an own heap unit, two from the same one
    apart if either is written. -/
def givesOk (S : Ty) (θ : Subst) : Bool :=
  match f.sig.give.mapM (f.giveSrc S θ) with
  | none => false
  | some ids =>
    let gs := (f.sig.give.zip ids).zipIdx
    gs.all fun ((c, a), i) => gs.all fun ((d, b), j) =>
      i == j || a != b || (!c.exclusive && !d.exclusive) ||
      match c.kind, d.kind with
      | .bytes x, .bytes y => f.ent S (.or
          (.le ((x.base.subst θ).add (x.len.subst θ)) (y.base.subst θ))
          (.le ((y.base.subst θ).add (y.len.subst θ)) (x.base.subst θ)))
      | _, _ => false

/-- The exit conditions at a point: the `out` registers, the exit constraint and the given
    ranges hold under an instantiation of the `out` variables. -/
def retOut (S : Ty) : Bool :=
  let θ := (heur S).instantiate f.outHeur f.sig.outVars
  θ.all (fun p => f.sig.outVars.contains p.1) &&
  f.sig.outRegs.all (fun (r, e) => match S.reg r with
    | some v => f.entEqMod S v (e.subst θ)
    | none => false) &&
  f.ent S (f.sig.post.subst θ) && f.givesOk S θ &&
  -- the borrowed tokens are held again
  f.ownInit.all (fun c => decide (f.sig.borrow.length ≤ c.id) || S.own.contains c)

/-- The kept registers (x30, x19 to x29, sp) hold their entry values. -/
def retKept (S : Ty) : Bool :=
  f.regVar.all (fun (r, x) => match S.reg r with
    | some e => f.entEqMod S e (.var x)
    | none => false) && S.vdirty.isEmpty

/-- The return check (`ret` through x30): the kept registers hold their entry values, and the
    exit conditions hold. -/
def retOk (S : Ty) : Bool := f.retKept S && f.retOut S

/-! ### Calls -/

/-- A callee the call rule takes: byte ranges borrowed or taken without fields (not heap
    units), its signature scoped (what it gives is not used: without tokens a given range lies
    in a taken one, which the caller held already), x30 not an argument, no
    kept register a result. -/
def calleeOk (g : Sig) : Bool :=
  g.entryCaps.all (fun c => c.guard == .tt && match c.kind with
    | .bytes x => x.fields.isEmpty && !x.heap
    | .token _ => false) &&
  g.inRegs.all (fun p => p.1 != Reg.x30) &&
  g.outRegs.all (fun p => !keptRegs.contains p.1 &&
    p.2.vars.all (fun y => g.params.contains y || g.outVars.contains y)) &&
  g.post.vars.all (fun y => g.params.contains y || g.outVars.contains y) &&
  decide g.outVars.Nodup && g.outVars.all (fun y => !g.params.contains y)

/-- The value of the callee's parameter `y`: the register its `in` clause types by `y` alone, or
    the constant its entry constraint fixes `y` to. (Untrusted: the rule checks the entry
    conditions under the result.) -/
def callArg0 (S : Ty) (g : Sig) (y : Var) : Option IExpr :=
  match g.inRegs.find? (fun p => p.2.asVar == some y) with
  | some (r, _) => S.reg r
  | none => (Typed.Fn.pinned y g.pre).map IExpr.lit

/-- A parameter that is the bare length of a taken heap unit (`free [p, n]`) takes the length of
    the own heap unit whose base is the clause's, instantiated as `callArg0` does. (Untrusted,
    as `callArg0`.) -/
def unitArg (S : Ty) (g : Sig) (y : Var) : Option IExpr :=
  let θ0 : Subst := g.params.filterMap fun z => (callArg0 S g z).map (z, ·)
  g.take.findSome? fun c => match c.kind with
    | .bytes x =>
      if x.heap && x.len.asVar == some y then
        S.own.findSome? fun d => match d.cap.kind with
          | .bytes u => if u.heap && u.base == x.base.subst θ0 then some u.len else none
          | .token _ => none
      else none
    | .token _ => none

def callArg (S : Ty) (g : Sig) (y : Var) : Option IExpr :=
  (callArg0 S g y).orElse fun _ => unitArg S g y

def callInst (S : Ty) (g : Sig) : Option Subst :=
  g.params.mapM fun y => (callArg S g y).map (y, ·)

/-- What a callee takes it keeps: lent from a writable capability this function took, not from
    one it borrowed (that one it must give back), as RISC-V's `callHeldOk`. -/
def takesOk (g : Sig) (ls : List (BytesCap × HCap)) : Bool :=
  (ls.drop g.borrow.length).all fun p =>
    p.2.cap.exclusive && !(p.2.origin.any (· < f.sig.borrow.length))

/-- sp at the call is `sp₀ + c`: 16-byte aligned, at or below sp₀, with the callee's stack
    inside ours. -/
def callStack (S : Ty) (g : Sig) : Option Int :=
  match S.reg Reg.sp with
  | some e => match f.offOf e with
    | some c => if c ≤ 0 ∧ (g.stack : Int) ≤ f.sig.stack + c ∧ c % 16 = 0 then some c else none
    | none => none
  | none => none

/-- The type after the call returns, the callee's `out` variables renamed to `x, x + 1, …`:
    the registers the callee keeps (x19 to x29, sp) as they were, its `out` registers and exit
    constraint, nothing else; the stack slots at or above the call's sp `sp₀ + c` (the callee
    writes only below it and inside the ranges it borrows, which miss the stack). -/
def afterCallAt (S : Ty) (g : Sig) (θ : Subst) (c : Int) (x : Var) : Ty :=
  let ρ := θ ++ g.outVars.zipIdx.map fun (p : Var × Nat) => (p.1, IExpr.var (x + p.2))
  { regs := S.regs.filter (fun p => preservedRegs.contains p.1) ++
      g.outRegs.map (fun p => (p.1, p.2.subst ρ))
    facts := g.post.subst ρ :: S.facts
    flags := none
    certs := S.certs
    slots := S.slots.filter (fun p => decide (c ≤ p.1))
    slots4 := S.slots4.filter (fun p => decide (c ≤ p.1))
    vdirty := S.vdirty
    own := S.own }

/-- `afterCallAt` with the variables after the type's. -/
def afterCall (S : Ty) (g : Sig) (θ : Subst) (c : Int) : Ty := afterCallAt S g θ c (f.freshAt S)

/-- A call from point `k` to the callee at `t` in the table, returning to `k + 1`: the callee's `in`
    registers and entry constraint under its instantiated parameters, its ranges lent from
    held capabilities (apart where one is written), its stack inside ours; no capability whose
    validity the callee could break (`fieldless`). -/
def callAtS (k : Nat) (S : Ty) (t : Word) : Bool :=
  match f.callees.lookup t with
  | none => false
  | some g =>
    calleeOk g && (!g.isPartial || f.sig.isPartial) && f.fieldless && decide (k + 1 < f.span) &&
    match callInst S g, f.callStack S g with
    | some θ, some c =>
      (g.inRegs.all fun p => match S.reg p.1 with
        | some e => f.entEqMod S e (p.2.subst θ)
        | none => false) &&
      f.ent S (g.pre.subst θ) &&
      (match Typed.Fn.lends (f.styS S) g θ with
       | some ls => Typed.Fn.lendsApart (f.styS S) ls && f.takesOk g ls
       | none => false) &&
      f.edge (some k) (f.afterCall S g θ c) (k + 1)
    | _, _ => false

/-! ### Calls on own capabilities (allocator style: tokens, heap units) -/

/-- A callee that works on own capabilities: it borrows tokens (unguarded), takes whole heap
    units (unguarded, `rw`, without fields), gives `rw` byte ranges without fields (guarded or
    not, heap units only with the allocator token borrowed), at most one token, its signature
    scoped as `calleeOk`'s. -/
def tokCalleeOk (g : Sig) : Bool :=
  decide (g.borrow.length ≤ 1) &&
  g.borrow.all (fun b => b.cap.guard == .tt && match b.cap.kind with
    | .token _ => true
    | .bytes _ => false) &&
  g.take.all (fun t => t.guard == .tt && match t.kind with
    | .bytes x => x.fields.isEmpty && x.mode == .rw && x.heap
    | .token _ => false) &&
  g.give.all (fun c => (capVars c).all (fun y => g.params.contains y || g.outVars.contains y) &&
    match c.kind with
    | .bytes x => x.fields.isEmpty && x.mode == .rw &&
        (!x.heap || g.borrow.any fun b => b.cap.kind == .token heapTok)
    | .token _ => false) &&
  g.inRegs.all (fun p => p.1 != Reg.x30) &&
  g.outRegs.all (fun p => !keptRegs.contains p.1 &&
    p.2.vars.all (fun y => g.params.contains y || g.outVars.contains y)) &&
  g.post.vars.all (fun y => g.params.contains y || g.outVars.contains y) &&
  decide g.outVars.Nodup && g.outVars.all (fun y => !g.params.contains y)

/-- The own capability a callee's clause is lent from: a held token of the name, or a held heap
    unit whose range is the clause's (instantiated by θ) exactly (a unit stays whole). -/
def tokLend (S : Ty) (θ : Subst) (c : Cap) : Option HCap :=
  match c.kind with
  | .token t => S.own.find? fun d => d.cap.guard == .tt && match d.cap.kind with
    | .token u => u == t
    | .bytes _ => false
  | .bytes x => S.own.find? fun d => match d.cap.kind with
    | .bytes y => y.heap && y.mode == .rw && f.ent S d.cap.guard &&
        f.ent S (.eq y.base (x.base.subst θ)) && f.ent S (.eq y.len (x.len.subst θ))
    | .token _ => false

/-- The first identity above every held one's (static and own). -/
def nextId (S : Ty) : Nat := max f.sig.entryCaps.length ((S.own.map (·.id)).foldr max 0 + 1)

/-- The type after a call on own capabilities: as `afterCallAt`, the own capabilities without
    the taken units (`srcs`, the sources of the callee's clauses, the takes after the borrows)
    and with the given ranges (renamed, new identities). -/
def afterTokCall (S : Ty) (g : Sig) (θ : Subst) (c : Int) (x : Var) (srcs : List HCap) : Ty :=
  let ρ := θ ++ g.outVars.zipIdx.map fun (p : Var × Nat) => (p.1, IExpr.var (x + p.2))
  let taken := (srcs.drop g.borrow.length).map (·.id)
  { Fn.afterCallAt S g θ c x with
    own := S.own.filter (fun d => !taken.contains d.id) ++
      g.give.zipIdx.map fun (p : Cap × Nat) =>
        { id := f.nextId S + p.2, cap := p.1.subst ρ, origin := none } }

/-- A call from point `k` to a callee on own capabilities (`tokCalleeOk`) at `t`: its clauses
    lent from distinct own capabilities, a borrowed token the only own one of its name (the
    callee may change its footprint). -/
def tokCallAt (k : Nat) (S : Ty) (t : Word) : Bool :=
  match f.callees.lookup t with
  | none => false
  | some g =>
    tokCalleeOk g && (!g.isPartial || f.sig.isPartial) && f.fieldless && decide (k + 1 < f.span) &&
    match callInst S g, f.callStack S g with
    | some θ, some c =>
      (g.inRegs.all fun p => match S.reg p.1 with
        | some e => f.entEqMod S e (p.2.subst θ)
        | none => false) &&
      f.ent S (g.pre.subst θ) &&
      (match g.entryCaps.mapM (f.tokLend S θ) with
       | some srcs => decide (srcs.map (·.id)).Nodup &&
           (srcs.take g.borrow.length).all (fun d =>
             S.own.all fun e => e.id == d.id || !(e.cap.kind == d.cap.kind)) &&
           f.edge (some k) (f.afterTokCall S g θ c (f.freshAt S) srcs) (k + 1)
       | none => false)
    | _, _ => false

/-- A call from point `k` to the callee at `t`: on static capabilities, or on own ones. -/
def callAt (k : Nat) (S : Ty) (t : Word) : Bool := f.callAtS k S t || f.tokCallAt k S t

/-- `bl` from point `k`. -/
def callOk (k : Nat) (S : Ty) (off : Word) : Bool := f.callAt k S (f.pcOf k + off)

/-- `blr` from point `k`: the register holds one of the record's callees for it (a disjunction
    entailed, as RISC-V's register calls), and the call checks for each. -/
def blrOk (k : Nat) (S : Ty) (rn : Arm64.Reg) : Bool :=
  match src? rn, f.blrs.lookup k with
  | some r, some ts => match S.reg r with
    | some e => !ts.isEmpty && ts.all (f.callAt k S) && f.ent S (Typed.Fn.regCallCases e ts)
    | none => false
  | _, _ => false

/-- `b` from point `k` to a callee in the table (a tail call): the frame given back (the kept
    registers, x30 included, hold their entry values), the callee's entry conditions as for
    `bl`, and where the callee returns (to our caller) the exit conditions hold of the type after
    the call. -/
def tailOk (k : Nat) (S : Ty) (off : Word) : Bool :=
  match f.callees.lookup (f.pcOf k + off) with
  | none => false
  | some g =>
    calleeOk g && (!g.isPartial || f.sig.isPartial) && f.fieldless && f.retKept S &&
    match callInst S g, f.callStack S g with
    | some θ, some c =>
      (g.inRegs.all fun p => match S.reg p.1 with
        | some e => f.entEqMod S e (p.2.subst θ)
        | none => false) &&
      f.ent S (g.pre.subst θ) &&
      (match Typed.Fn.lends (f.styS S) g θ with
       | some ls => Typed.Fn.lendsApart (f.styS S) ls && f.takesOk g ls
       | none => false) &&
      f.retOut (f.afterCall S g θ c)
    | _, _ => false

/-- The instruction's successors, each edge checked. -/
def succsOk (k : Nat) (S : Ty) (i : Arm64.Instr) : Bool :=
  Lower.checkScalarBody i &&
    (match f.succs k S i with
    | some outs => outs.all fun (k', S') => f.edge (some k) S' k'
    | none => false)
/-! ### System calls (`svc #0`) -/

/-- The bytes `[b, b + n)` lie in a held capability, writable when `w`: guard and range entailed. -/
def capForN (S : Ty) (b n : IExpr) (w : Bool) : Bool :=
  (f.caps ++ S.own).any fun c => (!w || c.cap.exclusive) && match c.cap.kind with
    | .bytes x => Generic.Typed.byteAccessCheck (f.ent S) (f.ent S c.cap.guard) x b n
    | .token _ => false

/-- The register `x_i` (`i < 31`) in the numbering of types. -/
def xReg (i : Nat) : Reg := ⟨i % 32, Nat.mod_lt _ (by decide)⟩

/-- The type after a returning system call `c` whose buffer has length `n`: x0 a fresh value
    with the call's result constraint. Nothing else in the type changes: the registers but x0,
    the flags and the vector registers are kept, and a buffer's bytes are neither a slot (they
    lie in a capability) nor a field (`fieldless`). -/
def svcAfter (S : Ty) (c : SysCall) (n : IExpr) : Ty :=
  (S.setReg 0 (.var (f.freshAt S))).addFacts [c.res.subst [(0, .var (f.freshAt S)), (1, n)]]

/-- `svc #0` at point `k` under the contract `K`: x8 a known number of one of its calls; a call
    that ends the process needs nothing more; a returning one needs its buffer (pointer and
    length registers known, `0 ≤ n < 2^64`) in a held capability, writable if it writes it (and
    then no capability with fields), and the edge to `k + 1` from the type after it. -/
def svcOk (K : SysContract) (k : Nat) (S : Ty) : Bool :=
  match S.reg 8 with
  | none => false
  | some e =>
    e.terms.isEmpty &&
    match K.calls.find? (fun c => c.num == BitVec.ofInt 64 e.const) with
    | none => false
    | some c =>
      (!c.exits || f.sig.exits == .mayExit) &&
      ((c.exits && c.buf.isNone) ||
      (decide (k + 1 < f.size) && c.res.vars.all (· < 2) &&
        match c.buf with
        | none => f.edge (some k) (f.svcAfter S c (.lit 0)) (k + 1)
        | some (p, n, w) =>
          decide (p < 31) && decide (n < 31) &&
          match S.reg (xReg p), S.reg (xReg n) with
          | some b, some l =>
            f.ent S (.and (.le (.lit 0) l) (.lt l (.lit (2 ^ 64)))) &&
            (!w || f.fieldless) && f.capForN S b l w &&
            f.edge (some k) (f.svcAfter S c l) (k + 1)
          | _, _ => false))


/-- Check the lowered PC transitions of ordinary direct branches and NOP. -/
def controlOk (k : Nat) : Arm64.Instr → Bool
  | .nop => Lower.checkFlow .nop (f.pcOf k) (f.pcOf (k + 1))
  | .ret r => Lower.checkIndirect (.ret r) r (f.pcOf k)
  | .bl off => Lower.checkScalar (.bl off)
  | .blr r => Lower.checkScalar (.blr r)
  | .b off =>
    if (f.callees.lookup (f.pcOf k + off)).isSome then Lower.checkScalar (.b off)
    else (f.target k off).any (fun j => Lower.checkFlow (.b off) (f.pcOf k) (f.pcOf j))
  | .cbz w nz r off =>
    (f.target k off).any fun j =>
      Lower.checkBranch (.cbz w nz r off) (Lower.testZero w nz r) (f.pcOf k) (f.pcOf j) (f.pcOf (k + 1))
  | .tbz w nz r bit off =>
    (f.target k off).any fun j =>
      Lower.checkBranch (.tbz w nz r bit off) (Lower.testBit nz r bit) (f.pcOf k) (f.pcOf j) (f.pcOf (k + 1))
  | .bCond c off =>
    (f.target k off).any fun j =>
      Lower.checkBranch (.bCond c off) (Lower.condition c) (f.pcOf k) (f.pcOf j) (f.pcOf (k + 1))
  | .system false imm => Lower.checkHandoff (.system false imm) (f.pcOf k)
  | _ => true

/-- Recheck the type transition of a PC-relative value through the shared transfer. -/
def valueOk (k : Nat) (S : Ty) : Arm64.Instr → Bool
  | .adr page rd off =>
    (write S rd (.lit (adrVal (f.pcOf k) page off))).any fun S' =>
      Lower.checkValue valueDomain (.adr page rd off) (f.pcOf k) S (fun q =>
        decide (q.ty = S' ∧ q.flow.pc = f.pcOf (k + 1)))
  | i =>
    match Lower.vectorOp? i with
    | none => true
    | some op =>
      (simdPureTy S op).any fun S' =>
        Lower.checkVector simdPureTy i (f.pcOf k) S (fun q =>
          decide (q.ty = S' ∧ q.flow.pc = f.pcOf (k + 1)))

/-- Check instruction `k`, decoded as `i`, at a point of type `S`. -/
def ruleAt (k : Nat) (S : Ty) (i : Arm64.Instr) : Bool :=
  (Lower.isaAll.checkTransfer (.inl i) (fun _ => true) && f.controlOk k i && f.valueOk k S i) &&
  match i with
  | .ret (.gpr 30) => f.retOk S
  | .bl off => f.callOk k S off
  | .blr rn => f.blrOk k S rn
  | .b off => if (f.callees.lookup (f.pcOf k + off)).isSome then f.tailOk k S off
    else f.succsOk k S (.b off)
  | .system false imm => decide (imm = 0#16) && f.svcOk sysEnv k S
  | _ => f.succsOk k S i

/-- The successors of an instruction of the extension layer (`A64/Ext`): dot product writes one
    vector register (marked, as for upstream's SIMD; `Ext.exec_fields`) and nothing else. -/
def extSuccs (k : Nat) (S : Ty) : Ext.Instr → List (Nat × Ty)
  | .dot d => [(k + 1, S.markV d.rd)]

/-- Check an extension instruction at point `k`. -/
def extRule (k : Nat) (S : Ty) (e : Ext.Instr) : Bool :=
  Lower.checkExtTransfer e &&
  (Fn.extSuccs k S e).all fun (k', S') => f.edge (some k) S' k'

/-- Check instruction `k` of the image: upstream's decoding, else the extension layer's. -/
def instr (c : Code) (k : Nat) : Bool :=
  match f.tyAt k, instrAt c (f.pcOf k) with
  | some S, some i => f.ruleAt k S i
  | some S, none => match extAt c (f.pcOf k) with
    | some e => f.extRule k S e
    | none => false
  | none, _ => true

/-- Check a named program-point type without looking it up in the full record. -/
def instrWithType (c : Code) (k : Nat) (S : Ty) : Bool :=
  match instrAt c (f.pcOf k) with
  | some i => f.ruleAt k S i
  | none => match extAt c (f.pcOf k) with
    | some e => f.extRule k S e
    | none => false

theorem instr_of_type {c : Code} {k : Nat} {S : Ty}
    (atType : f.tyAt k = some S) (checked : f.instrWithType c k S = true) :
    f.instr c k = true := by
  cases h : instrAt c (f.pcOf k) <;> simpa [instr, instrWithType, atType, h] using checked

/-- The signature mentions parameters on entry and parameters and `out` variables on exit, and
    stays inside this profile: borrowed byte capabilities (not heap units) that come back as they
    went, borrowed tokens (unguarded), taken
    byte capabilities, given byte ranges without fields. -/
def sigOk : Bool :=
  let σ := f.sig
  let fv (b : BytesCap) := b.base.vars ++ b.len.vars ++ b.fields.flatMap (·.ty.vars)
  -- `take`: byte ranges, as borrowed ones; `give`: unguarded byte ranges without fields, out
  -- of the taken ones (`givesOk`)
  σ.take.all (fun t => match t.kind with
    | .bytes x => (!x.heap || (x.fields.isEmpty && x.mode == .rw)) &&
        (t.guard.vars ++ fv x).all σ.params.contains
    | .token _ => false) &&
  σ.give.all (fun c => c.guard == .tt && match c.kind with
    | .bytes x => x.fields.isEmpty && (!x.heap || x.mode == .rw) &&
        (x.base.vars ++ x.len.vars).all (fun y => σ.params.contains y || σ.outVars.contains y)
    | .token _ => false) &&
  σ.borrow.all (fun b => match b.cap.kind with
    | .bytes x => !x.heap && b.outFields == x.fields && (b.cap.guard.vars ++ fv x).all σ.params.contains
    | .token _ => b.cap.guard == .tt) &&
  (σ.inRegs.all fun p => p.2.vars.all σ.params.contains) &&
  σ.pre.vars.all σ.params.contains &&
  (σ.outRegs.all fun p => p.2.vars.all (fun y => σ.params.contains y || σ.outVars.contains y)) &&
  σ.post.vars.all (fun y => σ.params.contains y || σ.outVars.contains y) &&
  σ.outVars.Nodup && (σ.outVars.all fun y => !σ.params.contains y)

/-- The structural conditions: variables apart and below `fresh`, loops nested or apart. -/
def structOk : Bool :=
  f.sigOk &&
  f.regVar.map (·.1) == keptRegs &&
  f.protectedVars.Nodup &&
  (f.protectedVars.all (· < f.fresh)) &&
  (f.sig.outVars.all fun y => !f.protectedVars.contains y) &&
  (f.tau.isEmpty || (f.tau.length == f.size && (List.range f.size).all f.tau.contains)) &&
  (f.loops.all fun L => f.pos L.head ≤ f.pos L.last && L.head < f.size && L.last < f.size &&
     L.vars.all (fun x => x < f.fresh && !f.protectedVars.contains x) &&
     L.meas.vars.all (· < f.fresh)) &&
  -- loops in the order of their heads (in τ), each apart from or inside the ones before it
  decide (f.loops.Pairwise fun K L => f.pos K.head < f.pos L.head ∧
    (f.pos K.last < f.pos L.head ∨ f.pos L.last ≤ f.pos K.last)) &&
  decide (f.entry.toNat % 4 = 0) && decide (4 * f.size < 2 ^ 64) &&
  -- a function that may not exit calls none that may
  (f.callees.all fun p => p.2.exits == .returns || f.sig.exits == .mayExit)

/-- The whole function. -/
def check (c : Code) : Bool :=
  f.structOk && f.edge none f.initTy 0 && (List.range f.size).all (f.instr c)

/-- `check` from its parts, each its own (smaller) kernel computation: the structure and the
    entry edge, and every point (the certificate path, as RISC-V's `Fn.check_of_parts`). -/
theorem check_of_parts {c : Code} (hs : (f.structOk && f.edge none f.initTy 0) = true)
    (hi : (List.range f.size).all (f.instr c) = true) : f.check c = true := by
  unfold check; simp only [Bool.and_eq_true] at hs ⊢; exact ⟨hs, hi⟩

/-- `check_of_parts` with the size given as a literal (`hn := rfl` unfolds only `size`). -/
theorem check_of_parts_n {c : Code} {n : Nat} (hn : f.size = n)
    (hs : (f.structOk && f.edge none f.initTy 0) = true)
    (hi : (List.range n).all (f.instr c) = true) : f.check c = true :=
  f.check_of_parts hs (hn ▸ hi)

end Fn

/-! ### Programs -/

/-- The functions a call may go to: entry, signature, domain. Verified ones, and external ones
    the program's theorem assumes. -/
abbrev Lib := List (Word × Sig × Dom)

namespace Fn
variable (f : Fn)

/-- `f`'s code (and the return address after it, `span`) lies outside `Dg`: each range of `Dg` ends before `f`'s code starts, counting
    around the address space from the range's base. -/
def apartFrom (Dg : Dom) : Bool :=
  Dg.all fun r => decide (r.2 ≤ (f.entry - r.1).toNat ∧ (f.entry - r.1).toNat + 4 * f.span ≤ 2 ^ 64)

/-- `f`'s domain: its code and its callees' domains. -/
def domIn (L : Lib) : Dom :=
  Generic.Typed.programDomain (f.entry, 4 * f.size) f.callees (fun pc => L.lookup pc)

/-- Every callee is in the library with the signature `f` uses, its domain apart from `f`. -/
def callsOk (L : Lib) : Bool :=
  f.callees.all fun p =>
    match L.lookup p.1 with
    | some (σ, Dg) => decide (σ = p.2) && f.apartFrom Dg
    | none => false

end Fn

namespace Prog

/-- Check the functions in order, callees first; each joins the library of the next. -/
def check (c : Code) : Lib → List Fn → Bool :=
  Generic.Typed.checkProgram (fun L f => f.check c && f.callsOk L)
    (fun L f => (f.entry, f.sig, f.domIn L) :: L)

/-- The library after the functions. -/
def lib : Lib → List Fn → Lib
  | L, [] => L
  | L, f :: fs => lib ((f.entry, f.sig, f.domIn L) :: L) fs

end Prog

end NoCompiler.A64
