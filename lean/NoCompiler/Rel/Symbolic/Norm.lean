import NoCompiler.Rel.Symbolic.Term
import NoCompiler.ISA.RV64.Mem
import NoCompiler.Typed.Checker.Bytes

/-
The normaliser: rewrites a term to a canonical form with the same value.

* Words built from `+`, `−`, multiplication by a constant, `sh1add`–`sh3add` and `slli` are
  linear forms `c + Σ k·a` over the ring of 64-bit words (`LinW`), with the atoms `a` sorted
  and equal atoms merged: two expressions with the same value as polynomials of degree one
  modulo 2^64 have the same form, whatever instructions computed them.
* Everything else is an atom whose operands are canonical (congruence): commutative
  operations sort their operands, constant operands fold, the identities of `and`, `or`,
  `xor` and of shifts by zero apply, `sll`/`srl`/`sra` by a constant are the immediate shifts.
* `slt`/`sltu` are `1`/`0` of a condition; conditions are `x = 0` (sign-normalised linear
  form), `<` and `<ᵤ`, with `≠`, `≥`, `≥ᵤ` as negations.
* A load from a memory with stores reads through them: a store at a constant distance
  either contains the loaded bytes (the value is the stored word, shifted and extended) or
  misses them (the load reads the memory below the store).

Each step preserves the value of the term (`nf_eval`, `norm_eval`), so the checker may compare
normal forms syntactically: equal forms are equal values. Different forms are not a proof of
anything (the checker then rejects).
-/
namespace NoCompiler.Rel
open NoCompiler.Typed.Bytes

/-- `c + Σ k·a`, the atoms sorted by `Tm.cmp`, no zero coefficient. -/
structure LinW where
  c : Word
  ts : List (Word × Tm)
  deriving DecidableEq, Repr

namespace LinW

def evalT (ρ : Env) : List (Word × Tm) → Word
  | [] => 0
  | (k, a) :: r => k * a.W ρ + evalT ρ r

def eval (ρ : Env) (l : LinW) : Word := l.c + evalT ρ l.ts

/-- Add `k·a` to a sorted sum. -/
def ins (k : Word) (a : Tm) : List (Word × Tm) → List (Word × Tm)
  | [] => if k = 0 then [] else [(k, a)]
  | (k', a') :: r =>
    if a = a' then (if k + k' = 0 then r else (k + k', a') :: r)
    else if Tm.cmp a a' == .lt then (if k = 0 then (k', a') :: r else (k, a) :: (k', a') :: r)
    else (k', a') :: ins k a r

def lit (c : Word) : LinW := ⟨c, []⟩
def atom (a : Tm) : LinW := ⟨0, ins 1 a []⟩
def add (x y : LinW) : LinW := ⟨x.c + y.c, y.ts.foldr (fun t acc => ins t.1 t.2 acc) x.ts⟩
def smul (k : Word) (x : LinW) : LinW := ⟨k * x.c, x.ts.foldr (fun t acc => ins (k * t.1) t.2 acc) []⟩
def neg (x : LinW) : LinW := smul (-1) x
def sub (x y : LinW) : LinW := add x (neg y)

/-- The constant, if the form has no atoms. -/
def const? (x : LinW) : Option Word := if x.ts = [] then some x.c else none

/-- One summand as a term. -/
def term (k : Word) (a : Tm) : Tm := if k = 1 ∧ a.isW = true then a else .rop .mul (.lit k) a

/-- The form as a term (the canonical term of the value). -/
def toTm (x : LinW) : Tm :=
  match x.ts with
  | [] => .lit x.c
  | (k, a) :: r =>
    let s := r.foldl (fun acc t => .rop .add acc (term t.1 t.2)) (term k a)
    if x.c = 0 then s else .rop .add s (.lit x.c)

end LinW

/-- `2^n` as a word. -/
def pow2 (n : Nat) : Word := BitVec.ofNat 64 (2 ^ n)

open Tm in
/-- The linear form of a term whose operands are canonical (shallow: atoms are not entered). -/
def lin : Tm → LinW
  | .lit c => .lit c
  | .rop .add a b => (lin a).add (lin b)
  | .rop .sub a b => (lin a).sub (lin b)
  | .rop .mul a b =>
    match (lin a).const?, (lin b).const? with
    | some k, _ => (lin b).smul k
    | _, some k => (lin a).smul k
    | _, _ => .atom (.rop .mul a b)
  | .rop .sh1add a b => ((lin a).smul 2).add (lin b)
  | .rop .sh2add a b => ((lin a).smul 4).add (lin b)
  | .rop .sh3add a b => ((lin a).smul 8).add (lin b)
  | .sh .slli a n => (lin a).smul (pow2 n)
  | t => .atom t

/-- The canonical term of a linear combination. -/
def nfLin (t : Tm) : Tm := (lin t).toTm

/-- Sort two operands. -/
def order (a b : Tm) : Tm × Tm := if Tm.cmp b a == .lt then (b, a) else (a, b)

/-- The product of two atoms, its operands in order. -/
def pmul (a b : Tm) : Tm := .rop .mul (order a b).1 (order a b).2

namespace LinW

/-- `k·a · y`: each summand of `y` times the atom `a` is a product atom. -/
def mulT (k : Word) (a : Tm) (y : LinW) : LinW :=
  ⟨0, y.ts.foldr (fun u acc => ins (k * u.1) (pmul a u.2) acc) (ins (k * y.c) a [])⟩

/-- `x · y`, distributed: a polynomial of degree two whose monomials are product atoms. -/
def mulL (x y : LinW) : LinW :=
  (y.smul x.c).add (x.ts.foldr (fun t acc => (mulT t.1 t.2 y).add acc) (lit 0))

end LinW

/-- The negation of a condition. -/
def nfNot : Tm → Tm
  | .blit b => .blit (!b)
  | .bnot c => if c.isB then c else .bnot (.bnot c)
  | c => .bnot c

/-- A condition `x = 0` on a linear form `d`. -/
def eqz (d : LinW) : Tm :=
  match d.ts with
  | [] => .blit (d.c = 0)
  | [(k, .b2w c)] =>
    if c.isB then
      -- `b2w c` is 0 or 1: the form is `d.c` or `d.c + k`
      match decide (d.c = 0), decide (d.c + k = 0) with
      | true, true => .blit true
      | true, false => nfNot c
      | false, true => c
      | false, false => .blit false
    else .br .beq (d.toTm) (.lit 0)
  | (k, _) :: _ =>
    let d' := if 2 ^ 63 ≤ k.toNat then d.neg else d
    .br .beq d'.toTm (.lit 0)

/-- Conditions of a branch. -/
def nfBr (op : BrOp) (a b : Tm) : Tm :=
  match a, b with
  | .lit x, .lit y => .blit (evalBr op x y)
  | a, b =>
    match op with
    | .beq => eqz ((lin a).sub (lin b))
    | .bne => nfNot (eqz ((lin a).sub (lin b)))
    | .blt => .br .blt a b
    | .bge => nfNot (.br .blt a b)
    | .bltu =>
      match a, b with
      | _, .lit 0 => .blit false
      | a, .lit 1 => eqz (lin a)
      | .lit 0, b => nfNot (eqz (lin b))
      | a, b => .br .bltu a b
    | .bgeu =>
      match a, b with
      | _, .lit 0 => .blit true
      | a, .lit 1 => nfNot (eqz (lin a))
      | .lit 0, b => eqz (lin b)
      | a, b => nfNot (.br .bltu a b)

/-- Shifts by an immediate. -/
def nfSh (op : ShOp) (a : Tm) (n : Nat) : Tm :=
  match a with
  | .lit x => .lit (evalSh op x n)
  | a =>
    match op with
    | .slli => nfLin (.sh .slli a n)
    | .srli =>
      if n = 0 ∧ a.isW then a else
      match a with
      | .sh .srli x m => .sh .srli x (m + n)
      | a => .sh .srli a n
    | .srai => if n = 0 ∧ a.isW then a else .sh .srai a n
    | .rori => if n = 0 ∧ a.isW then a else .sh .rori a n
    | .slliuw => .sh .slliuw a n

/-- A conditional whose condition is constant, or whose branches are equal, is a branch. -/
def nfIte (c a b : Tm) : Tm :=
  match c with
  | .blit true => a
  | .blit false => b
  | c =>
    if a = b then a
    -- two words a constant apart: `b + k·[c]`, a linear form (a branch that adds different
    -- constants meets the branchless code that adds a flag)
    else if a.isW ∧ b.isW then
      match ((lin a).sub (lin b)).const? with
      | some k => nfLin (.rop .add b (.rop .mul (.lit k) (.b2w c)))
      | none => .ite c a b
    else .ite c a b

/-- `k & u` or `u & k` with a constant `k`. -/
def andLitView : Tm → Option (Word × Tm)
  | .rop .and (.lit k) u => some (k, u)
  | .rop .and u (.lit k) => some (k, u)
  | _ => none
def b2wView : Tm → Option Tm
  | .b2w c => some c
  | _ => none
def addw0View : Tm → Option Tm
  | .rwop .addw u (.lit 0) => some u
  | _ => none
def srliView : Tm → Option (Tm × Nat)
  | .sh .srli z n => some (z, n)
  | _ => none

def litView : Tm → Option Word
  | .lit k => some k
  | _ => none

/-- `m & y` for a constant mask `m` (`d` is that term as written): two masks are one, a mask
    that keeps the bits a mask under it keeps is dropped, a 0/1 word under an odd mask is
    itself, and a mask under a right shift that keeps every bit the outer mask reads is dropped
    (`m & ((k & u) >> n) = m & (u >> n)` when `m << n` is within `k`). -/
def maskT (m : Word) (y d : Tm) : Tm :=
  match andLitView y with
  | some (k, u) => if m &&& k = k then y else if u.isW then .rop .and (.lit (m &&& k)) u else d
  | none =>
    match b2wView y with
    | some c => if m &&& 1 = 1 then .b2w c else d
    | none =>
      match addw0View y with
      -- a mask within the low word reads the low word of a sign extension
      | some u => if m &&& ~~~0xffffffff = 0 ∧ u.isW then .rop .and (.lit m) u else d
      | none =>
        match srliView y with
        | some (z, n) =>
          match andLitView z with
          | some (k, u) =>
            if (m <<< n) &&& ~~~k = 0 then .rop .and (.lit m) (.sh .srli u n) else d
          | none => d
        | none => d

/-- `and` of sorted operands: idempotence, zero, all ones, constant masks (`maskT`). -/
def andOrd (x y : Tm) : Tm :=
  if x = y ∧ x.isW then x
  else if x = .lit 0 ∨ y = .lit 0 then .lit 0
  else if x = .lit (-1) ∧ y.isW then y
  else if y = .lit (-1) ∧ x.isW then x
  else match litView x with
    | some m => maskT m y (.rop .and x y)
    | none =>
      match litView y with
      | some m => maskT m x (.rop .and x y)
      | none => .rop .and x y

def orOrd (x y : Tm) : Tm :=
  if x = y ∧ x.isW then x
  else if x = .lit 0 ∧ y.isW then y
  else if y = .lit 0 ∧ x.isW then x
  else .rop .or x y

/-- `xor`: self-cancellation, zero, and the negation of a 0/1 condition. -/
def xorOrd (x y : Tm) : Tm :=
  if x = y then .lit 0
  else if x = .lit 0 ∧ y.isW then y
  else if y = .lit 0 ∧ x.isW then x
  else match x, y with
    | .b2w c, .lit 1 => .b2w (nfNot c)
    | .lit 1, .b2w c => .b2w (nfNot c)
    -- `~y` is `−1 − y`, a linear form (it meets `(1 << k) − 1` written as `~(−1 << k)`)
    | .lit m, y => if m = -1 ∧ y.isW then nfLin (.rop .sub (.lit (-1)) y) else .rop .xor x y
    | x, .lit m => if m = -1 ∧ x.isW then nfLin (.rop .sub (.lit (-1)) x) else .rop .xor x y
    | x, y => .rop .xor x y

/-- A linear form with the same low 32 bits, given the low 32 bits `f` of each atom. -/
def stripWith (f : Tm → LinW) (l : LinW) : LinW :=
  l.ts.foldr (fun t acc => acc.add ((f t.2).smul t.1)) (.lit l.c)

/-- The low 32 bits of an atom as a linear form: `sext32 u` and `u & 0xffffffff` have `u`'s;
    an `and` has the `and` of its operands' (`n` levels down). -/
def low32F : Nat → Tm → LinW
  | _, .rwop .addw u (.lit 0) => lin u
  | _, .rop .and u (.lit 0xffffffff) => lin u
  | _, .rop .and (.lit 0xffffffff) u => lin u
  | n + 1, .rop .and a b =>
    let a' := (stripWith (low32F n) (lin a)).toTm
    let b' := (stripWith (low32F n) (lin b)).toTm
    .atom (andOrd (order a' b').1 (order a' b').2)
  | _, t => .atom t

/-- A linear form with the same low 32 bits, its atoms' own extensions removed. -/
def strip32F (n : Nat) (l : LinW) : LinW := stripWith (low32F n) l

def low32 : Tm → LinW := low32F 2
def strip32 (l : LinW) : LinW := strip32F 2 l

/-- The operands of an `and` with a mask within the low word: the other operand only matters in
    its low 32 bits, so its atoms' own 32-bit masks and extensions go (`((a & 0xffffffff) + b) &
    0xffffffff` is `(a + b) & 0xffffffff`, the 32-bit pointer arithmetic of Thumb). -/
def maskLow (a b : Tm) : Tm × Tm :=
  match a, b with
  | .lit m, y => if m &&& ~~~0xffffffff = 0 ∧ y.isW then (.lit m, (strip32 (lin y)).toTm) else (a, b)
  | y, .lit m => if m &&& ~~~0xffffffff = 0 ∧ y.isW then ((strip32 (lin y)).toTm, .lit m) else (a, b)
  | _, _ => (a, b)

/-- Register-register operations. -/
def nfRop (op : ROp) (a b : Tm) : Tm :=
  match a, b with
  | .lit x, .lit y => .lit (evalR op x y)
  | a, b =>
    match op with
    | .add | .sub | .sh1add | .sh2add | .sh3add => nfLin (.rop op a b)
    | .mul =>
      match a, b with
      | .lit _, _ | _, .lit _ => nfLin (.rop .mul a b)
      | a, b =>
        -- a product of sums is the sum of the products (`(i + 1)·s` meets `i·s + s`), when small
        if (lin a).ts.length * (lin b).ts.length ≤ 16 then (LinW.mulL (lin a) (lin b)).toTm
        else pmul a b
    | .slt => .b2w (nfBr .blt a b)
    | .sltu => .b2w (nfBr .bltu a b)
    | .sll =>
      match b with
      | .lit y => nfSh .slli a (y.toNat % 64)
      | b =>
        -- the amount's low 32 bits are all it reads; a constant shifted is a multiple of `1 << b`
        let b' := (strip32 (lin b)).toTm
        match a with
        | .lit c => if c = 1 then .rop .sll a b' else nfLin (.rop .mul (.lit c) (.rop .sll (.lit 1) b'))
        | a => .rop .sll a b'
    | .srl =>
      match b with
      | .lit y => nfSh .srli a (y.toNat % 64)
      | b => .rop .srl a b
    | .sra =>
      match b with
      | .lit y => nfSh .srai a (y.toNat % 64)
      | b => .rop .sra a b
    | .and =>
      let p := maskLow a b
      andOrd (order p.1 p.2).1 (order p.1 p.2).2
    | .or => orOrd (order a b).1 (order a b).2
    | .xor => xorOrd (order a b).1 (order a b).2
    -- min/max are conditionals, so they meet the branches that compute them
    | .max => if a.isW ∧ b.isW then nfIte (nfBr .blt a b) b a else .rop .max a b
    | .min => if a.isW ∧ b.isW then nfIte (nfBr .blt a b) a b else .rop .min a b
    | .maxu => if a.isW ∧ b.isW then nfIte (nfBr .bltu a b) b a else .rop .maxu a b
    | .minu => if a.isW ∧ b.isW then nfIte (nfBr .bltu a b) a b else .rop .minu a b
    | op => .rop op a b


/-- The sign extension of the low 32 bits, written `addw t 0`. -/
def sext32T : Tm → Tm
  | .lit x => .lit (evalRW .addw x 0)
  | t => .rwop .addw t (.lit 0)

/-- 32-bit operations: `addw`/`subw` are the sign extension of the 64-bit result, written
    `addw t 0` with `t` canonical (its atoms' own 32-bit extensions removed). -/
def nfRw (op : RWOp) (a b : Tm) : Tm :=
  match a, b with
  | .lit x, .lit y => .lit (evalRW op x y)
  | a, b =>
    match op with
    | .addw => sext32T (strip32 (lin (.rop .add a b))).toTm
    | .subw => sext32T (strip32 (lin (.rop .sub a b))).toTm
    -- a 32-bit shift left by a constant is a multiplication
    | .sllw =>
      match b with
      | .lit k => sext32T (strip32 (lin (.rop .mul a (.lit (BitVec.twoPow 64 (k.toNat % 32)))))).toTm
      | b => .rwop op (strip32 (lin a)).toTm (strip32 (lin b)).toTm
    -- the other 32-bit operations read the low words of their operands only
    | .srlw | .sraw | .mulw | .divw | .divuw | .remw | .remuw | .rolw | .rorw =>
      .rwop op (strip32 (lin a)).toTm (strip32 (lin b)).toTm
    | op => .rwop op a b

def nfU (op : UOp) (a : Tm) : Tm :=
  match a with
  | .lit x => .lit (evalU op x)
  | a => .uop op a

def nfShW (op : ShWOp) (a : Tm) (n : Nat) : Tm :=
  match a with
  | .lit x => .lit (evalShW op x n)
  | a => .shw op a n

def nfB2w : Tm → Tm
  | .blit b => .lit (bool64 b)
  | c => .b2w c

/-- The value a load of `op` reads from the bytes of the stored word `v`, `k` bytes in. -/
def extract (op : LdOp) (k : Nat) (v : Tm) : Tm :=
  let vk := if k = 0 then v else nfSh .srli v (8 * k)
  match op with
  | .ld => vk
  | .lbu => nfRop .and vk (.lit 255)
  | .lhu => nfRop .and vk (.lit 65535)
  | .lwu => nfRop .and vk (.lit 0xffffffff)
  | .lb => nfU .sextb vk
  | .lh => nfU .sexth vk
  | .lw => nfRw .addw vk (.lit 0)

/-- A load through the stores of a memory term. -/
def resolve (op : LdOp) : Tm → Tm → Tm
  | .st w m b v, a =>
    match ((lin a).sub (lin b)).const? with
    | some k =>
      if k.toNat + op.width ≤ w ∧ w ≤ 8 ∧ v.isW then extract op k.toNat v
      else if w ≤ k.toNat ∧ k.toNat + op.width ≤ 2 ^ 64 then resolve op m a
      else .ld op (.st w m b v) a
    | none => .ld op (.st w m b v) a
  | m, a => .ld op m a

/-- One rewriting step at the root, for a term whose operands are canonical. -/
def nf : Tm → Tm
  | .rop op a b => nfRop op a b
  | .rwop op a b => nfRw op a b
  | .uop op a => nfU op a
  | .sh op a n => nfSh op a n
  | .shw op a n => nfShW op a n
  | .ld op m a => resolve op m a
  | .b2w c => nfB2w c
  | .br op a b => nfBr op a b
  | .bnot c => nfNot c
  | .ite c a b => nfIte c a b
  | t => t

/-- Normalise everywhere, bottom-up. -/
def norm : Tm → Tm
  | .rop op a b => nf (.rop op (norm a) (norm b))
  | .rwop op a b => nf (.rwop op (norm a) (norm b))
  | .uop op a => nf (.uop op (norm a))
  | .sh op a n => nf (.sh op (norm a) n)
  | .shw op a n => nf (.shw op (norm a) n)
  | .ld op m a => nf (.ld op (norm m) (norm a))
  | .b2w c => nf (.b2w (norm c))
  | .br op a b => nf (.br op (norm a) (norm b))
  | .bnot c => nf (.bnot (norm c))
  | .ite c a b => nf (.ite (norm c) (norm a) (norm b))
  | .st w m a v => .st w (norm m) (norm a) (norm v)
  | .uf k a b c => .uf k (norm a) (norm b) (norm c)
  | t => t

end NoCompiler.Rel
