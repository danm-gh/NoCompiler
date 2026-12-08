import NoCompiler.Typed.Checker.ArithDefs

/-
Arithmetic rules beyond the ones in Check.lean (`Fn.arith`): what `Fn.arith` does for every
register-writing instruction it has no rule of its own for. Proved in
NoCompiler/Typed/Sound/ArithExt.lean (`Fn.arithExt_sound`), which `Fn.arith_sound` uses.

The arithmetic rules the Rust checker has beyond `arith`.
The default is the note's last row: a fresh word `x` with `0 ≤ x < 2^64`.
-/
namespace NoCompiler.Typed

namespace Fn
variable (f : Fn)

/-- The immediate forms: `xori −1`, `ori`/`xori` with a disjoint constant, `andi` masks, `sltiu`, `slti`. -/
def arith2I (S : STy) (i : Instr) : Option STy :=
  let x := f.freshAt S
  match i with
  | .iop .xori rd rs imm =>
    if imm.toInt = -1 then (S.reg rs).map fun e => S.setReg rd (some ((IExpr.lit (-1)).sub e))
    else (S.reg rs).bind fun e => disjConst S rd e (imm.signExtend 64).toNat
  | .iop .ori rd rs imm =>
    (S.reg rs).bind fun e => disjConst S rd e (imm.signExtend 64).toNat
  -- andi with a mask −2^k: the unsigned representative rounded down to a multiple of 2^k
  | .iop .andi rd rs imm =>
    match (List.range 12).find? (fun k => imm.signExtend 64 == BitVec.allOnes 64 <<< k) with
    | some k =>
      (S.reg rs).map fun e =>
        let u := Fn.urep S (x + 1) e
        (S.setReg rd (some ((IExpr.var x).smul (2 ^ k)))).addFacts (u.2 ++ quotFacts x u.1 (2 ^ k))
    | none =>
      -- a single bit 2^k (k ≥ 1; reached once `arith` routes it here): 2^k·b, q = ⌊e / 2^k⌋,
      -- b = q mod 2, for `e` of known range (the Rust checker's and_const)
      match (List.range 12).find? (fun k => 1 ≤ k && imm.signExtend 64 == BitVec.twoPow 64 k) with
      | some k =>
        (S.reg rs).bind fun e =>
          if S.ent (.and (.le (.lit 0) e) (.lt e (.lit (2 ^ 64)))) then
            some ((S.setReg rd (some ((IExpr.var x).smul (2 ^ k)))).addFacts
              (quotFacts (x + 1) e (2 ^ k) ++ remFacts x (.var (x + 1)) 2))
          else none
      | none => none
  | .iop .sltiu rd rs imm =>
    (S.reg rs).map fun e =>
      (S.setReg rd (some (.var x))).addFacts
        ((Fn.urep S (x + 1) e).2 ++ [lessFact x (Fn.urep S (x + 1) e).1 (.lit (imm.signExtend 64).toNat)])
  | .iop .slti rd rs imm =>
    (S.reg rs).map fun e =>
      (S.setReg rd (some (.var x))).addFacts
        ((Fn.srep S (x + 1) e).2 ++ [lessFact x (Fn.srep S (x + 1) e).1 (.lit imm.toInt)])
  | _ => none

/-- Comparisons and min/max of two registers. -/
def arith2Cmp (S : STy) (i : Instr) : Option STy :=
  let x := f.freshAt S
  match i with
  | .rop .sltu rd a b =>
    match S.reg a, S.reg b with
    | some e1, some e2 =>
      some ((S.setReg rd (some (.var x))).addFacts
        ((Fn.urep S (x + 1) e1).2 ++ (Fn.urep S (x + 2) e2).2 ++
          [lessFact x (Fn.urep S (x + 1) e1).1 (Fn.urep S (x + 2) e2).1]))
    | _, _ => none
  | .rop .slt rd a b =>
    match S.reg a, S.reg b with
    | some e1, some e2 =>
      some ((S.setReg rd (some (.var x))).addFacts
        ((Fn.srep S (x + 1) e1).2 ++ (Fn.srep S (x + 2) e2).2 ++
          [lessFact x (Fn.srep S (x + 1) e1).1 (Fn.srep S (x + 2) e2).1]))
    | _, _ => none
  | .rop .max rd a b | .rop .min rd a b | .rop .maxu rd a b | .rop .minu rd a b =>
    let uns := match i with | .rop .maxu .. | .rop .minu .. => true | _ => false
    let isMax := match i with | .rop .max .. | .rop .maxu .. => true | _ => false
    match S.reg a, S.reg b with
    | some e1, some e2 =>
      let r1 := if uns then Fn.urep S (x + 1) e1 else Fn.srep S (x + 1) e1
      let r2 := if uns then Fn.urep S (x + 2) e2 else Fn.srep S (x + 2) e2
      some ((S.setReg rd (some (.var x))).addFacts (r1.2 ++ r2.2 ++ [minMaxFact isMax x r1.1 r2.1]))
    | _, _ => none
  | _ => none

/-- The xor rule's type: a fresh word that is 0 exactly when the operands are equal mod 2^64,
    with the low-bit facts. -/
def xorTy (S : STy) (rd : Reg) (x : Var) (e1 e2 : IExpr) : STy :=
  (S.setReg rd (some (.var x))).addFacts
    ([.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64)),
      .or (.and (.eq (.var x) (.lit 0)) (Constr.eqMod e1 e2))
          (.and (.not (.eq (.var x) (.lit 0))) (.not (Constr.eqMod e1 e2)))] ++
      ((f.xorBits.filter (· ≤ 64)).map fun k => xorBitFact k x e1 e2))

/-- Division and remainder (by constants, by positive divisors), the `xor` zero test, and
    `and`/`or` of 0/1 values. -/
def arith2Div (S : STy) (i : Instr) : Option STy :=
  let x := f.freshAt S
  match i with
  -- xori with a constant that is not disjoint (arith2I takes the others): as xor
  | .iop .xori rd rs imm => (S.reg rs).map fun e1 => f.xorTy S rd x e1 (.lit imm.toInt)
  -- unsigned division and remainder by a constant `c` (mod 2^64) > 0
  | .rop .divu rd a b | .rop .remu rd a b =>
    let isDiv := match i with | .rop .divu .. => true | _ => false
    match S.reg a, S.reg b with
    | some e1, some ⟨c, []⟩ =>
      let cu := c % 2 ^ 64
      if 0 < cu then
        let u := Fn.urep S (x + 1) e1
        if isDiv then
          some ((S.setReg rd (some (.var x))).addFacts (u.2 ++ quotFacts x u.1 cu))
        else
          some ((S.setReg rd (some (.var x))).addFacts (u.2 ++ remFacts x u.1 cu))
      else none
    -- any divisor provably > 0 (its range known): bounds only, as the Rust checker
    | some e1, some e2 =>
      let u1 := Fn.urep S (x + 1) e1
      let u2 := Fn.urep S (x + 2) e2
      if u2.2 = [] ∧ S.ent (.lt (.lit 0) u2.1) = true then
        some ((S.setReg rd (some (.var x))).addFacts (u1.2 ++ divBound isDiv x u1.1 u2.1))
      else none
    | _, _ => none
  -- xor: a fresh word that is 0 exactly when the operands are equal mod 2^64
  | .rop .xor rd a b =>
    match S.reg a, S.reg b with
    | some e1, some e2 =>
      some ((S.setReg rd (some (.var x))).addFacts
        ([.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64)),
          .or (.and (.eq (.var x) (.lit 0)) (Constr.eqMod e1 e2))
              (.and (.not (.eq (.var x) (.lit 0))) (.not (Constr.eqMod e1 e2)))] ++
          ((f.xorBits.filter (· ≤ 64)).map fun k => xorBitFact k x e1 e2)))
    | _, _ => none
  -- and/or/xor of two values provably in {0, 1}: exact
  | .rop .and rd a b =>
    match S.reg a, S.reg b with
    | some e1, some e2 =>
      if isBitE S e1 && isBitE S e2 then
        some ((S.setReg rd (some (.var x))).addFacts [bitTable (· &&& ·) x e1 e2])
      -- and with a 0/−1 mask: a branchless select
      else if S.ent (isMask e1) then
        some ((S.setReg rd (some (.var x))).addFacts
          [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64)), selFact x e1 e2])
      else if S.ent (isMask e2) then
        some ((S.setReg rd (some (.var x))).addFacts
          [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64)), selFact x e2 e1])
      else none
    | _, _ => none
  -- or: exact for {0, 1} operands; otherwise a fresh word whose low bits are zero exactly
  -- when both operands' are, for the widths of the function's masks
  | .rop .or rd a b =>
    match S.reg a, S.reg b with
    | some e1, some e2 =>
      if isBitE S e1 && isBitE S e2 then
        some ((S.setReg rd (some (.var x))).addFacts [bitTable (· ||| ·) x e1 e2])
      -- operands with disjoint bits, `2^k ∣ a` and `0 ≤ b < 2^k`: the or is the sum
      else if (f.orAddBits.filter (· ≤ 64)).any (fun k =>
          S.ent (disjLow k e1 e2) || S.ent (disjLow k e2 e1)) then
        some (S.setReg rd (some (e1.add e2)))
      else
        some ((S.setReg rd (some (.var x))).addFacts
          ([.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64))] ++
            ((f.xorBits.filter (· ≤ 64)).map fun k => orBitFact k x e1 e2)))
    | _, _ => none
  | _ => none

/-- The `.uw` forms, `slli.uw`, bit counts, `slliw`, `mulw` by a constant, `zext.h`, `srai`, `srliw`. -/
def arith2Sh (S : STy) (i : Instr) : Option STy :=
  let x := f.freshAt S
  match i with
  -- zero-extension of the low word: `z` with `2^32 ∣ e − z`, `0 ≤ z < 2^32`
  | .rwop .adduw rd a b | .rwop .sh1adduw rd a b | .rwop .sh2adduw rd a b | .rwop .sh3adduw rd a b =>
    let n : Nat := match i with | .rwop .sh1adduw .. => 1 | .rwop .sh2adduw .. => 2 | .rwop .sh3adduw .. => 3 | _ => 0
    match S.reg a, S.reg b with
    | some e1, some e2 =>
      some ((S.setReg rd (some (((IExpr.var x).smul (2 ^ n)).add e2))).addFacts (lowFacts x e1 32))
    | _, _ => none
  | .shift .slliuw rd rs sh =>
    (S.reg rs).map fun e =>
      (S.setReg rd (some ((IExpr.var x).smul (2 ^ sh.toNat)))).addFacts (lowFacts x e 32)
  -- bit counts: at most the width
  | .uop .clz rd _ | .uop .ctz rd _ | .uop .cpop rd _ =>
    some ((S.setReg rd (some (.var x))).addFacts (boundFacts x 64))
  | .uop .clzw rd _ | .uop .ctzw rd _ | .uop .cpopw rd _ =>
    some ((S.setReg rd (some (.var x))).addFacts (boundFacts x 32))
  -- slliw and mulw by a constant: the sign-extended low word of the product
  | .shiftw .slliw rd rs sh =>
    (S.reg rs).map fun e => Fn.word32 S rd x (e.smul (2 ^ sh.toNat))
  | .rwop .mulw rd a b =>
    match S.reg a, S.reg b with
    | some e1, some ⟨c, []⟩ => some (Fn.word32 S rd x (e1.smul c))
    | some ⟨c, []⟩, some e2 => some (Fn.word32 S rd x (e2.smul c))
    | _, _ => none
  | .uop .zexth rd rs =>
    (S.reg rs).map fun e => (S.setReg rd (some (.var x))).addFacts (lowFacts x e 16)
  -- arithmetic right shift: the signed representative divided by 2^sh, rounded down; by 63,
  -- its sign mask
  | .shift .srai rd rs sh =>
    (S.reg rs).map fun e =>
      let r := Fn.srep S (x + 1) e
      (S.setReg rd (some (.var x))).addFacts (r.2 ++
        if sh.toNat = 63 then [signFact x r.1] else quotFacts x r.1 (2 ^ sh.toNat))
  -- srliw by sh ≥ 1: the low word (zero-extended) divided by 2^sh; below 2^31, so the sign
  -- extension keeps it
  | .shiftw .srliw rd rs sh =>
    if 1 ≤ sh.toNat then
      (S.reg rs).map fun e =>
        (S.setReg rd (some (.var x))).addFacts
          (lowFacts (x + 1) e 32 ++ quotFacts x (.var (x + 1)) (2 ^ sh.toNat))
    else none
  -- sraiw: the low word's signed value `w` (`2^32 ∣ e − w`, `−2^31 ≤ w < 2^31`) divided by
  -- 2^sh, rounded down
  | .shiftw .sraiw rd rs sh =>
    (S.reg rs).map fun e =>
      (S.setReg rd (some (.var x))).addFacts
        ([.dvd (2 ^ 32) (e.sub (.var (x + 1))), .le (.lit (-2 ^ 31)) (.var (x + 1)),
          .lt (.var (x + 1)) (.lit (2 ^ 31))] ++ quotFacts x (.var (x + 1)) (2 ^ sh.toNat))
  -- srlw by a constant register: as srliw with the amount c mod 32 (the Rust checker)
  | .rwop .srlw rd a b =>
    match S.reg a, S.reg b with
    | some e, some ⟨c, []⟩ =>
      if 1 ≤ (c % 32).toNat then
        some ((S.setReg rd (some (.var x))).addFacts
          (lowFacts (x + 1) e 32 ++ quotFacts x (.var (x + 1)) (2 ^ (c % 32).toNat)))
      else none
    | _, _ => none
  | _ => none

/-- A bound on `v` read off one fact `a ≤ b` whose linear form `b − a` is `c + k·v`: `v ≥ ⌈−c/k⌉`
    (`lower`, `k > 0`) or `v ≤ ⌊c/(−k)⌋` (`k < 0`). A hint only: the rule re-checks the bound. -/
def varBoundOf (lower : Bool) (v : Var) : Constr → Option Int
  | .le a b =>
    let l := (b.sub a).toLin
    match l.t with
    | [(v', k)] =>
      if v' = v then
        if lower && 0 < k then some (-(l.c / k))
        else if !lower && k < 0 then some (l.c / (-k))
        else none
      else none
    | _ => none
  | _ => none

/-- The tightest bound on `v` among the facts' conjuncts (a hint). -/
def varBound (S : STy) (lower : Bool) (v : Var) : Option Int :=
  (S.facts.flatMap Constr.conjuncts).foldl (fun acc p =>
    match varBoundOf lower v p, acc with
    | some b, some a => some (if lower then max a b else min a b)
    | some b, none => some b
    | none, a => a) none

/-- A lower (`lower`) or upper bound on `e` from its variables' bounds (a hint). -/
def exprBound (S : STy) (lower : Bool) (e : IExpr) : Option Int :=
  e.terms.foldl (fun acc t => acc.bind fun a =>
    (varBound S (if 0 ≤ t.1 then lower else !lower) t.2).map fun b => a + t.1 * b) (some e.const)

/-- `mul` of two operands with entailed ranges `[l1, u1]`, `[l2, u2]` (read off the facts, then
    checked): a fresh `x`, the integer product (congruent to the word mod 2^64), between the
    corner products, and `x ≥ 0` for a square. -/
def mulBound (S : STy) (rd : Reg) (x : Var) (e1 e2 : IExpr) : Option STy :=
  match exprBound S true e1, exprBound S false e1, exprBound S true e2, exprBound S false e2 with
  | some l1, some u1, some l2, some u2 =>
    if S.ent (.le (.lit l1) e1) && S.ent (.le e1 (.lit u1)) && S.ent (.le (.lit l2) e2) &&
        S.ent (.le e2 (.lit u2)) then
      some ((S.setReg rd (some (.var x))).addFacts
        ([.le (.lit (min (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2)))) (.var x),
          .le (.var x) (.lit (max (max (l1 * l2) (l1 * u2)) (max (u1 * l2) (u1 * u2))))] ++
          (if e1 = e2 then [.le (.lit 0) (.var x)] else [])))
    else none
  | _, _, _, _ => none

/-- `mulw` of bounded operands: the product `p = x` (bounded as in `mulBound`) and the
    result `w = x + 1`, its sign-extended low word: `2^32 ∣ p − w`, `−2^31 ≤ w < 2^31`. -/
def mulwBound (S : STy) (rd : Reg) (x : Var) (e1 e2 : IExpr) : Option STy :=
  match exprBound S true e1, exprBound S false e1, exprBound S true e2, exprBound S false e2 with
  | some l1, some u1, some l2, some u2 =>
    if S.ent (.le (.lit l1) e1) && S.ent (.le e1 (.lit u1)) && S.ent (.le (.lit l2) e2) &&
        S.ent (.le e2 (.lit u2)) then
      some ((S.setReg rd (some (.var (x + 1)))).addFacts
        ([.le (.lit (min (min (l1 * l2) (l1 * u2)) (min (u1 * l2) (u1 * u2)))) (.var x),
          .le (.var x) (.lit (max (max (l1 * l2) (l1 * u2)) (max (u1 * l2) (u1 * u2))))] ++
          (if e1 = e2 then [.le (.lit 0) (.var x)] else []) ++
          [.dvd (2 ^ 32) ((IExpr.var x).sub (.var (x + 1))), .le (.lit (-2 ^ 31)) (.var (x + 1)),
            .lt (.var (x + 1)) (.lit (2 ^ 31))]))
    else none
  | _, _, _, _ => none

/-- `or` with a constant `cu = 2^64 − 2^k` (all bits from `k` up): the low `k` bits, minus
    `2^k`. -/
def orHigh (S : STy) (rd : Reg) (x : Var) (e : IExpr) (cu : Nat) : Option STy :=
  match (List.range 64).find? (fun k => 1 ≤ k && cu + 2 ^ k == 2 ^ 64) with
  | some k => some ((S.setReg rd (some ((IExpr.var x).add (.lit (-2 ^ k))))).addFacts (lowFacts x e k))
  | none => none

/-- Products of bounded operands, and `or`/`ori` with a high mask. -/
def arith2Mul (S : STy) (i : Instr) : Option STy :=
  let x := f.freshAt S
  match i with
  | .rop .mul rd a b =>
    match S.reg a, S.reg b with
    | some e1, some e2 => mulBound S rd x e1 e2
    | _, _ => none
  -- `mulw` of two non-literal operands (a literal operand: `arith2Sh`'s exact rule)
  | .rwop .mulw rd a b =>
    match S.reg a, S.reg b with
    | some ⟨_, []⟩, _ => none
    | _, some ⟨_, []⟩ => none
    | some e1, some e2 => mulwBound S rd x e1 e2
    | _, _ => none
  | .rop .or rd a b =>
    match S.reg a, S.reg b with
    | some e1, some ⟨c, []⟩ => orHigh S rd x e1 (c % 2 ^ 64).toNat
    | some ⟨c, []⟩, some e2 => orHigh S rd x e2 (c % 2 ^ 64).toNat
    | _, _ => none
  | .iop .ori rd rs imm =>
    (S.reg rs).bind fun e => orHigh S rd x e (imm.signExtend 64).toNat
  | _ => none

/-- The rules not in `arith`, by class. `x = f.freshAt S` is the result,
    `x+1`, `x+2` the representatives' variables. -/
def arith2 (S : STy) (i : Instr) : Option STy :=
  match f.arith2Mul S i with
  | some S' => some S'
  | none =>
  match f.arith2I S i with
  | some S' => some S'
  | none =>
    match f.arith2Cmp S i with
    | some S' => some S'
    | none =>
      match f.arith2Div S i with
      | some S' => some S'
      | none => f.arith2Sh S i

/-- `and`/`or`/`xor rd, a, b` with one operand a known constant. -/
def andConst (S : STy) (i : Instr) : Option STy :=
  match i with
  | .rop .and rd a b =>
    match S.reg a, S.reg b with
    | some e1, some ⟨c, []⟩ => andConstOf S rd (f.freshAt S) e1 c
    | some ⟨c, []⟩, some e2 => andConstOf S rd (f.freshAt S) e2 c
    | _, _ => none
  | .rop .or rd a b | .rop .xor rd a b =>
    match S.reg a, S.reg b with
    | some e1, some ⟨c, []⟩ => disjConst S rd e1 (c % 2 ^ 64).toNat
    | some ⟨c, []⟩, some e2 => disjConst S rd e2 (c % 2 ^ 64).toNat
    | _, _ => none
  | _ => none

/-- In order: constant folding, the rules above, the fresh-word default. -/
def arithExt (S : STy) (i : Instr) : Option STy :=
  match Fn.fold S i with
  | some S' => some S'
  | none =>
    match f.andConst S i with
    | some S' => some S'
    | none =>
    match f.arith2 S i with
    | some S' => some S'
    | none =>
      match writesReg i with
      | some rd => some (anyWord S rd (f.freshAt S))
      | none => none

end Fn

end NoCompiler.Typed
