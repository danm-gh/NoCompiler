import NoCompiler.ISA.AArch64.Rel.VecDefs

/-
Symbolic execution of the integer AdvSIMD instructions (docs/specification/equivalence.md, "AArch64",
"Vector registers"): lanes as word terms (VecDefs.lean), each instruction's lanes built as
upstream's evaluator builds them (`Arm64.execInstWithSvc`), the lanes at the instruction's
arrangement. A register held at another lane size is read through a change of layout: smaller
lanes put together (`or` of shifted lanes), or a larger lane cut (shift and mask).

What a class does not cover is `none` (the step is unsupported). Soundness: SoundVec*.lean.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-- The lane sizes. -/
def okE (e : Nat) : Bool := e == 8 || e == 16 || e == 32 || e == 64

/-- The mask of an `e`-bit lane in a word. -/
def lmaskW (e : Nat) : Word := BitVec.ofNat 64 (2 ^ e - 1)

/-- A factor's low 32 bits: a masked word's are the word's. -/
def low32X : Tm → LinW
  | .rop .and u (.lit 0xffffffff) => lin u
  | .rop .and (.lit 0xffffffff) u => lin u
  | t => .atom t

/-- The low 32 bits of an atom as a linear form: `low32F`'s, and a product's from its factors'
    with their 32-bit masks dropped, so a 32-bit multiply-add's factors (`ldrsh w` loads,
    masked) meet a lane product's (sign-extended loads). -/
def low32M : Nat → Tm → LinW
  | n + 1, .rop .mul a b =>
    let a' := (stripWith low32X (lin a)).toTm
    let b' := (stripWith low32X (lin b)).toTm
    .atom (.rop .mul (order a' b').1 (order a' b').2)
  | n, t => low32F n t

/-- A linear form with the same low 32 bits, its atoms' 32-bit extensions removed, also inside
    products. -/
def strip32M (l : LinW) : LinW := stripWith (low32M 2) l

/-- The low `e` bits of a word term; at 32 bits with the operands' own 32-bit extensions
    dropped, as a w register's value (`zx32T`), so a lane meets the scalar code's register. -/
def mskT (e : Nat) (t : Tm) : Tm :=
  if e = 32 then nf (.rop .and (strip32M (lin t)).toTm (.lit (lmaskW 32)))
  else if e < 64 then nf (.rop .and t (.lit (lmaskW e))) else t

/-- The width a word term is sign-extended from, if it is a sign extension. -/
def sxFrom : Tm → Option Nat
  | .ld .lb _ _ => some 8
  | .ld .lh _ _ => some 16
  | .ld .lw _ _ => some 32
  | .uop .sextb _ => some 8
  | .uop .sexth _ => some 16
  | .rwop .addw _ (.lit 0) => some 32
  | _ => none

/-- A sign extension from at most `e` bits. -/
def sxWithin (e : Nat) (t : Tm) : Bool :=
  match sxFrom t with
  | some k => decide (k ≤ e)
  | none => false

/-- The signed load of an unsigned one. -/
def sLd : LdOp → Option (LdOp × Nat)
  | .lbu => some (.lb, 8) | .lhu => some (.lh, 16) | .lwu => some (.lw, 32) | _ => none

/-- An `e`-bit lane sign-extended to a word: an unsigned load of the lane's bytes becomes the
    signed load, and a sign extension from at most `e` bits (masked or not) is itself. -/
def sxT (e : Nat) (t : Tm) : Tm :=
  let dflt := if e = 8 then nf (.uop .sextb t) else if e = 16 then nf (.uop .sexth t)
    else if e = 32 then nf (.rwop .addw t (.lit 0)) else t
  if sxWithin e t then t else
  match t with
  | .ld op M a =>
    match sLd op with
    | some (op', k) => if k = e then .ld op' M a else dflt
    | none => dflt
  | .rop .and (.lit m) x => if m = lmaskW e ∧ sxWithin e x then x else dflt
  | .rop .and x (.lit m) => if m = lmaskW e ∧ sxWithin e x then x else dflt
  | _ => dflt

/-- `r` lanes of size `e0` from lane `b` on, put together. -/
def joinT (σ : Side) (j e0 b : Nat) : Nat → Tm
  | 0 => .lit 0
  | k + 1 => nf (.rop .or (joinT σ j e0 b k) (nfSh .slli (σ.regs (vS j (b + k))) (e0 * k)))

/-- A load whose value is its bytes zero-extended. -/
def zxLd : LdOp → Bool
  | .ld | .lwu | .lhu | .lbu => true
  | _ => false

/-- Bits `e·k … e·k+e-1` of a word term: of an unsigned load, the load of those bytes (so a
    register loaded whole meets the same bytes loaded lane by lane), else a shift and a mask. -/
def cutT (e : Nat) (t : Tm) (k : Nat) : Tm :=
  match t with
  | .ld op M a =>
    if zxLd op && decide (e * (k + 1) ≤ 8 * op.width) then .ld (ldOfWidth (e / 8)) M (nf (.rop .add a (.lit (BitVec.ofNat 64 (k * (e / 8))))))
    else mskT e (nfSh .srli t (e * k))
  | _ => mskT e (nfSh .srli t (e * k))

/-- Lane `i` of size `e` of `vj` (`e` one of the lane sizes, `i < 128 / e`). -/
def rdL (σ : Side) (j e i : Nat) : Tm :=
  let e0 := esOf (σ.regs (vL j))
  if e0 = e then σ.regs (vS j i)
  else if e0 < e then joinT σ j e0 (i * (e / e0)) (e / e0)
  else cutT e (σ.regs (vS j (i / (e0 / e)))) (i % (e0 / e))

/-- `vj` set to the lanes `f` of size `e`. -/
def wrV (σ : Side) (j e : Nat) (f : Nat → Tm) : Side :=
  { σ with regs := fun x =>
      if x = vL j then .lit (BitVec.ofNat 64 e)
      else if vS j 0 ≤ x ∧ x < vS j 16 then f (x - vS j 0) else σ.regs x }

/-- A 64-bit operation's lanes: those past the low 64 bits are zero. -/
def lowQ (q : Bool) (e : Nat) (f : Nat → Tm) : Nat → Tm :=
  fun i => if q || i < 64 / e then f i else .lit 0

/-! ## Three registers of the same arrangement -/

/-- `and`, `bic`, `orr`, `orn`, `eor` (opcode `00011`), lane by lane at `vn`'s layout. -/
def vlogicT (u : Bool) (size : BitVec 2) (e : Nat) (a b : Tm) : Option Tm :=
  let nb := mskT e (nf (.rop .xor b (.lit (-1))))
  match u, size.toNat with
  | false, 0 => some (nf (.rop .and a b))
  | false, 1 => some (nf (.rop .and a nb))
  | false, 2 => some (nf (.rop .or a b))
  | false, 3 => some (nf (.rop .or a nb))
  | true, 0 => some (nf (.rop .xor a b))
  | _, _ => none

/-- An arithmetic three-same lane: `add`/`sub` (`10000`), `mla`/`mls` (`10010`), `mul`
    (`10011`, `u = 0`). -/
def varith3T (u : Bool) (opc : Nat) (e : Nat) (d a b : Tm) : Option Tm :=
  if opc = 0b10000 then some (mskT e (nf (.rop (if u then .sub else .add) a b)))
  else if opc = 0b10010 then
    some (mskT e (nf (.rop (if u then .sub else .add) d (nf (.rop .mul a b)))))
  else if opc = 0b10011 ∧ u = false then some (mskT e (nf (.rop .mul a b)))
  else none

def vThreeSame (σ : Side) (q u : Bool) (size : BitVec 2) (rm : VReg) (opc : BitVec 5)
    (rn rd : VReg) : Option Side :=
  if opc = 0b00011#5 then
    let e := esOf (σ.regs (vL rn.toNat))
    match vlogicT u size e (.lit 0) (.lit 0) with
    | none => none
    | some _ =>
      some (wrV σ rd.toNat e (lowQ q e fun i =>
        (vlogicT u size e (rdL σ rn.toNat e i) (rdL σ rm.toNat e i)).getD (.lit 0)))
  else if size = 3#2 ∧ (q = false ∨ opc ≠ 0b10000#5) then none
  else
    let e := 8 <<< size.toNat
    match varith3T u opc.toNat e (.lit 0) (.lit 0) (.lit 0) with
    | none => none
    | some _ =>
      some (wrV σ rd.toNat e (lowQ q e fun i =>
        (varith3T u opc.toNat e (rdL σ rd.toNat e i) (rdL σ rn.toNat e i)
          (rdL σ rm.toNat e i)).getD (.lit 0)))

/-! ## Three registers of different arrangements -/

/-- A widening lane: `saddl`/`uaddl` (`0000`), `saddw` (`0001`), `ssubl` (`0010`), `ssubw`
    (`0011`), `smlal` (`1000`), `smlsl` (`1010`), `smull` (`1100`), and their unsigned forms. -/
def diffT (opc : Nat) (d w n m : Tm) : Option Tm :=
  match opc with
  | 0 => some (nf (.rop .add n m))
  | 1 => some (nf (.rop .add w m))
  | 2 => some (nf (.rop .sub n m))
  | 3 => some (nf (.rop .sub w m))
  | 8 => some (nf (.rop .add d (nf (.rop .mul n m))))
  | 10 => some (nf (.rop .sub d (nf (.rop .mul n m))))
  | 12 => some (nf (.rop .mul n m))
  | _ => none

def vThreeDiff (σ : Side) (q u : Bool) (size : BitVec 2) (rm : VReg) (opc : BitVec 4)
    (rn rd : VReg) : Option Side :=
  if size = 3#2 then none else
  let e := 8 <<< size.toNat
  let w := 2 * e
  let off := if q then 64 / e else 0
  let ext := fun t => if u then t else sxT e t
  let wext := fun t => if u then t else sxT w t
  match diffT opc.toNat (.lit 0) (.lit 0) (.lit 0) (.lit 0) with
  | none => none
  | some _ =>
    some (wrV σ rd.toNat w fun i => mskT w ((diffT opc.toNat (wext (rdL σ rd.toNat w i))
      (wext (rdL σ rn.toNat w i)) (ext (rdL σ rn.toNat e (i + off)))
      (ext (rdL σ rm.toNat e (i + off)))).getD (.lit 0)))

/-! ## Across lanes -/

/-- The sum of lanes `0 … k-1`. -/
def lsumT (f : Nat → Tm) : Nat → Tm
  | 0 => .lit 0
  | k + 1 => nf (.rop .add (lsumT f k) (f k))

/-- `addv` (`u = 0`, opcode `11011`), `saddlv`/`uaddlv` (opcode `00011`): the sum in lane 0. -/
def vAcross (σ : Side) (q u : Bool) (size : BitVec 2) (opc : BitVec 5) (rn rd : VReg) : Option Side :=
  if size = 3#2 ∨ (size = 2#2 ∧ q = false) then none else
  let e := 8 <<< size.toNat
  let long := decide (opc = 0b00011#5)
  if long = false ∧ ¬ (u = false ∧ opc = 0b11011#5) then none else
  let o := if long then 2 * e else e
  let S := lsumT (fun i => if long && !u then sxT e (rdL σ rn.toNat e i) else rdL σ rn.toNat e i)
    ((if q then 128 else 64) / e)
  some (wrV σ rd.toNat o fun i => if i = 0 then mskT o S else .lit 0)

/-! ## Shifts by an immediate -/

/-- The lane size of a shift by an immediate, as upstream computes it. -/
def shE (immh : BitVec 4) (immb : BitVec 3) : Nat :=
  if (immh ++ immb).toNat >= 64 then 64 else if (immh ++ immb).toNat >= 32 then 32
  else if (immh ++ immb).toNat >= 16 then 16 else 8

/-- `movi`'s 64-bit value for cmode 1110, as upstream computes it: the byte repeated (`op = 0`),
    or each bit of the byte as a byte of ones or zeros (`op = 1`). -/
def movD (op : Bool) (imm8 : BitVec 8) : BitVec 64 :=
  if !op then imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8
  else
    let b (i : Nat) : BitVec 8 := if imm8.getLsbD i then 0xff#8 else 0x00#8
    b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0

/-- `shl` (`0` `01010`), `ushr`/`sshr` (`1`/`0` `00000`), `ushll`/`sshll` (`1`/`0` `10100`, the
    widening `uxtl`/`sxtl` with a zero shift). -/
def vImmShift (σ : Side) (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    (rn rd : VReg) : Option Side :=
  if immh = 0#4 then
    -- `movi` with cmode 1110: a byte repeated, or bytes of all ones or zeros (`movi v.2d, #0`)
    if opc.getLsbD 0 = false ∧ opc.extractLsb' 1 4 = 0b1110#4 then
      let D := movD op (immb ++ rn)
      some (wrV σ rd.toNat 64 fun i => if i = 0 then .lit D else if i = 1 ∧ q = true then .lit D else .lit 0)
    else none
  else
  let e := shE immh immb
  let shl := (immh ++ immb).toNat - e
  let shr := 2 * e - (immh ++ immb).toNat
  let off := if q then 64 / e else 0
  if op = false ∧ opc = 0b01010#5 ∧ ¬ (immh.getLsbD 3 = true ∧ q = false) then
    some (wrV σ rd.toNat e (lowQ q e fun i => mskT e (nf (.rop .mul (rdL σ rn.toNat e i)
      (.lit (BitVec.ofNat 64 (2 ^ shl)))))))
  else if op = true ∧ opc = 0b10100#5 ∧ immh.getLsbD 3 = false then
    some (wrV σ rd.toNat (2 * e) fun i => if shl = 0 then rdL σ rn.toNat e (i + off) else
      mskT (2 * e) (nf (.rop .mul (rdL σ rn.toNat e (i + off))
      (.lit (BitVec.ofNat 64 (2 ^ shl))))))
  else if op = true ∧ opc = 0#5 ∧ ¬ (immh.getLsbD 3 = true ∧ q = false) then
    some (wrV σ rd.toNat e (lowQ q e fun i => nfSh .srli (rdL σ rn.toNat e i) shr))
  else if op = false ∧ opc = 0#5 ∧ ¬ (immh.getLsbD 3 = true ∧ q = false) then
    some (wrV σ rd.toNat e (lowQ q e fun i => mskT e (nfSh .srai (sxT e (rdL σ rn.toNat e i)) shr)))
  else if op = false ∧ opc = 0b10100#5 ∧ immh.getLsbD 3 = false then
    some (wrV σ rd.toNat (2 * e) fun i => mskT (2 * e) (nf (.rop .mul (sxT e (rdL σ rn.toNat e (i + off)))
      (.lit (BitVec.ofNat 64 (2 ^ shl))))))
  else none

/-! ## Dot product (the extension layer's `SDOT`/`UDOT`, `Ext/Dot.lean`) -/

/-- A byte lane as the dot product's integer: zero- or sign-extended. -/
def dotX (unsigned : Bool) (t : Tm) : Tm := if unsigned then t else sxT 8 t

/-- Result lane `e`: the old lane plus four byte products, modulo 2^32. -/
def dotLane (σ : Side) (d : Ext.Dot.Instr) (e : Nat) : Tm :=
  let j := match d.index with
    | none => 4 * e
    | some x => 4 * x.val
  let p := fun k => nf (.rop .mul (dotX d.unsigned (rdL σ d.rn.toNat 8 (4 * e + k)))
    (dotX d.unsigned (rdL σ d.rm.toNat 8 (j + k))))
  mskT 32 (nf (.rop .add (rdL σ d.rd.toNat 32 e)
    (nf (.rop .add (nf (.rop .add (nf (.rop .add (p 0) (p 1))) (p 2))) (p 3)))))

/-- `SDOT`/`UDOT`: `Vd`'s 32-bit lanes, the upper two zero for the 64-bit form. -/
def vDot (σ : Side) (d : Ext.Dot.Instr) : Side :=
  wrV σ d.rd.toNat 32 fun e => if e < (if d.q then 4 else 2) then dotLane σ d e else .lit 0

end NoCompiler.A64.Rel
