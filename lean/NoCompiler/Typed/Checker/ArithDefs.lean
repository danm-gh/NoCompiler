import NoCompiler.Typed.Checker.Base

/-
The facts and helpers the ArithExt rules (NoCompiler/Typed/ArithExt.lean) use: the value an
instruction computes, constant folding, the fact shapes (comparisons, min/max, low bits,
quotients, remainders, bounds, 0/1 tables), disjoint constants and masks. Owned by agent U.
-/
namespace NoCompiler.Typed

namespace Fn
variable (f : Fn)

/-! ### More arithmetic (tried before `arith`) -/

/-- The value a register-writing instruction (other than `lui`, `auipc` and loads) computes
    from its operand values, exactly as `exec` does. -/
def pureVal : Instr → Word → Word → Option Word
  | .iop op _ _ imm, a, _ => some (evalI op a (imm.signExtend 64))
  | .addiw _ _ imm, a, _ => some (sext32 (a + imm.signExtend 64))
  | .shift op _ _ sh, a, _ => some (evalSh op a sh.toNat)
  | .shiftw op _ _ sh, a, _ => some (evalShW op a sh.toNat)
  | .rop op _ _ _, a, b => some (evalR op a b)
  | .rwop op _ _ _, a, b => some (evalRW op a b)
  | .uop op _ _, a, _ => some (evalU op a)
  | _, _, _ => none

/-- Its source registers (`x0` for an absent second one). -/
def srcRegs : Instr → Reg × Reg
  | .iop _ _ rs _ | .addiw _ rs _ | .shift _ _ rs _ | .shiftw _ _ rs _ | .uop _ _ rs => (rs, 0)
  | .rop _ _ a b | .rwop _ _ a b => (a, b)
  | _ => (0, 0)

/-- Constant folding: when every source is a known constant, the result is computed. -/
def fold (S : STy) (i : Instr) : Option STy :=
  match writesReg i, S.reg (srcRegs i).1, S.reg (srcRegs i).2 with
  | some rd, some ⟨c1, []⟩, some ⟨c2, []⟩ =>
    (pureVal i (BitVec.ofInt 64 c1) (BitVec.ofInt 64 c2)).map fun v =>
      S.setReg rd (some (.lit v.toNat))
  | _, _, _ => none

/-- `x ∈ {0, 1}` and `x = 1 ⇔ a < b`. -/
def lessFact (x : Var) (a b : IExpr) : Constr :=
  .or (.and (.eq (.var x) (.lit 1)) (.lt a b)) (.and (.eq (.var x) (.lit 0)) (.le b a))

/-- `x` is the larger (`isMax`) or the smaller of `a` and `b`, and one of them. -/
def minMaxFact (isMax : Bool) (x : Var) (a b : IExpr) : Constr :=
  let le (p q : IExpr) : Constr := .le p q
  .and (if isMax then le a (.var x) else le (.var x) a)
    (.and (if isMax then le b (.var x) else le (.var x) b)
      (.or (.eq (.var x) a) (.eq (.var x) b)))

/-- `x` is `e` modulo `2^n`: `2^n ∣ e − x`, `0 ≤ x < 2^n`. -/
def lowFacts (x : Var) (e : IExpr) (n : Nat) : List Constr :=
  [.dvd (2 ^ n) (e.sub (.var x)), .le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ n))]

/-- `x` is the sign mask of `e`: `x = −1 ∧ e < 0 ∨ x = 0 ∧ e ≥ 0`. -/
def signFact (x : Var) (e : IExpr) : Constr :=
  .or (.and (.eq (.var x) (.lit (-1))) (.lt e (.lit 0))) (.and (.eq (.var x) (.lit 0)) (.le (.lit 0) e))

/-- `x = ⌊u / c⌋`: `0 ≤ u − c·x < c` (no remainder variable). -/
def quotFacts (x : Var) (u : IExpr) (c : Int) : List Constr :=
  [.le (.lit 0) (u.sub ((IExpr.var x).smul c)), .lt (u.sub ((IExpr.var x).smul c)) (.lit c)]

/-- `x = u mod c`: `c ∣ u − x`, `0 ≤ x < c`. -/
def remFacts (x : Var) (u : IExpr) (c : Int) : List Constr :=
  [.dvd c.toNat (u.sub (.var x)), .le (.lit 0) (.var x), .lt (.var x) (.lit c)]

/-- The number of trailing zero bits of `n > 0` (below 64; untrusted: the rule re-checks). -/
def tz (n : Nat) : Nat := ((List.range 64).find? (fun j => n / 2 ^ j % 2 == 1)).getD 0

/-- `or`/`xor` with a constant `cu` whose bits miss those of `e`: `e + cu`. Needs
    `0 ≤ e < 2^64` and either `e < 2^j` with `2^j ∣ cu`, or `2^t ∣ e` with `cu < 2^t`. -/
def disjConst (S : STy) (rd : Reg) (e : IExpr) (cu : Nat) : Option STy :=
  if cu = 0 then some (S.setReg rd (some e))
  else if S.ent (.and (.le (.lit 0) e) (.lt e (.lit (2 ^ 64)))) then
    let j := tz cu
    let t := cu.log2 + 1
    if (cu % 2 ^ j == 0 && S.ent (.lt e (.lit (2 ^ j)))) ||
       (decide (cu < 2 ^ t) && S.ent (.dvd (2 ^ t) e)) then
      some (S.setReg rd (some (e.add (.lit cu))))
    else none
  else none

/-- `divu`/`remu` by a positive divisor: `0 ≤ x < 2^64`, `x ≤ u(a)`, and `x < u(b)` for `remu`. -/
def divBound (isDiv : Bool) (x : Var) (ua ub : IExpr) : List Constr :=
  [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64)), .le (.var x) ua] ++
    (if isDiv then [] else [.lt (.var x) ub])

/-- `2^k ∣ x ⇔ 2^k ∣ a − b`, for `x = a xor b` (the xor-then-mask idiom). -/
def xorBitFact (k : Nat) (x : Var) (a b : IExpr) : Constr :=
  .or (.and (.dvd (2 ^ k) (.var x)) (.dvd (2 ^ k) (a.sub b)))
    (.and (.not (.dvd (2 ^ k) (.var x))) (.not (.dvd (2 ^ k) (a.sub b))))

/-- `2^k ∣ x ⇔ 2^k ∣ a ∧ 2^k ∣ b`, for `x = a or b`: the low bits of an or are zero
    exactly when both operands' are (the or-then-mask alignment test). -/
def orBitFact (k : Nat) (x : Var) (a b : IExpr) : Constr :=
  .or (.and (.dvd (2 ^ k) (.var x)) (.and (.dvd (2 ^ k) a) (.dvd (2 ^ k) b)))
    (.and (.not (.dvd (2 ^ k) (.var x))) (.not (.and (.dvd (2 ^ k) a) (.dvd (2 ^ k) b))))

/-- `2^k ∣ a` and `0 ≤ b < 2^k`: the bits of `a` and `b` are disjoint, so `a or b = a + b`.
-/
def disjLow (k : Nat) (a b : IExpr) : Constr :=
  .and (.dvd (2 ^ k) a) (.and (.le (.lit 0) b) (.lt b (.lit (2 ^ k))))

/-- `xorBitFact` with the difference given: `2^k ∣ y ⇔ 2^k ∣ d`. -/
def xorBitFactD (k : Nat) (y : Var) (d : IExpr) : Constr :=
  .or (.and (.dvd (2 ^ k) (.var y)) (.dvd (2 ^ k) d))
    (.and (.not (.dvd (2 ^ k) (.var y))) (.not (.dvd (2 ^ k) d)))

/-- The difference `d` of a fact `2^k ∣ y ⇔ 2^k ∣ d` (as the xor rule writes it, or the Rust
    checker's record), if `p` is one. -/
def xorBitOf (k : Nat) (y : Var) (p : Constr) : Option IExpr :=
  match p with
  | .or (.and _ (.dvd _ d)) _ => if p == xorBitFactD k y d then some d else none
  | _ => none

/-- `x = 0 ⇔ 2^k ∣ d`: the zero test of a mask `x = y mod 2^k` when `2^k ∣ y ⇔ 2^k ∣ d`
    (xor then mask; the Rust checker's fact). -/
def xorZeroFact (x : Var) (k : Nat) (d : IExpr) : Constr :=
  .or (.and (.eq (.var x) (.lit 0)) (.dvd (2 ^ k) d))
    (.and (.not (.eq (.var x) (.lit 0))) (.not (.dvd (2 ^ k) d)))

/-- `0 ≤ x ≤ b`. -/
def boundFacts (x : Var) (b : Int) : List Constr := [.le (.lit 0) (.var x), .le (.var x) (.lit b)]

/-- `0 ≤ e ≤ 1`. -/
def isBit (e : IExpr) : Constr := .and (.le (.lit 0) e) (.le e (.lit 1))

/-- `e` is a mask, `−1` or `0` (as `seqz` then `addi −1` gives it). -/
def isMask (e : IExpr) : Constr := .and (.le (.lit (-1)) e) (.le e (.lit 0))

/-- `x = m and e` for a mask `m`: `0` when `m = 0`, `e` (mod 2^64) when `m = −1`. -/
def selFact (x : Var) (m e : IExpr) : Constr :=
  .or (.and (.eq m (.lit 0)) (.eq (.var x) (.lit 0)))
    (.and (.eq m (.lit (-1))) (Constr.eqMod (.var x) e))

/-- `a = b` says `x = c` for a constant `c ∈ {0, 1}`: `a − b` is `±(x − c)` in normal form. -/
def eqPinsBit (x : Var) (a b : IExpr) : Bool :=
  let l := (a.sub b).toLin
  (l.t == [(x, 1)] && (l.c == 0 || l.c == -1)) || (l.t == [(x, -1)] && (l.c == 0 || l.c == 1))

/-- `p` forces `x ∈ {0, 1}`: every disjunct has a conjunct pinning `x` to 0 or 1 (a bit table,
    a comparison's `lessFact`, and the Rust record's forms of them). -/
def pinsBit (x : Var) : Constr → Bool
  | .eq a b => eqPinsBit x a b
  | .and p q => pinsBit x p || pinsBit x q
  | .or p q => pinsBit x p && pinsBit x q
  | _ => false

/-- `e ∈ {0, 1}` under the type: a fact pins it (no search), or the decision procedure. -/
def isBitE (S : STy) (e : IExpr) : Bool :=
  (match e.asVar with
   | some x => S.facts.any (pinsBit x)
   | none => false) || S.ent (isBit e)

/-- The table of a bitwise operation on 0/1 operands `a`, `b`, result `x`. -/
def bitTable (g : Nat → Nat → Nat) (x : Var) (a b : IExpr) : Constr :=
  -- `e − v = 0`, the Rust checker's normal form, so its table is literally this fact after
  -- the instantiation (no search; STy.ent checks facts first)
  let is (e : IExpr) (v : Nat) : Constr := .eq (e.sub (.lit v)) (.lit 0)
  let row (p q : Nat) : Constr := .and (is a p) (.and (is b q) (is (.var x) (g p q)))
  .or (row 0 0) (.or (row 0 1) (.or (row 1 0) (row 1 1)))

/-- `and` of `e` with the constant `c` (mod 2^64): a mask `2^k − 1` gives `x = e mod 2^k`; a
    mask `−2^k` gives `2^k·q` with `q` the representative's quotient (as `andi`). -/
def andConstOf (S : STy) (rd : Reg) (x : Var) (e : IExpr) (c : Int) : Option STy :=
  let cu := (c % 2 ^ 64).toNat
  match (List.range 64).find? (fun k => cu == 2 ^ k - 1) with
  | some k =>
    -- on an xor result: its zero test, from a fact `2^k ∣ y ⇔ 2^k ∣ a − b` of the type
    let zs : List Constr := match e.asVar with
      | some y => ((S.facts.filterMap (xorBitOf k y)).take 1).map (xorZeroFact x k)
      | none => []
    some ((S.setReg rd (some (.var x))).addFacts (lowFacts x e k ++ zs))
  | none =>
    match (List.range 64).find? (fun k => cu + 2 ^ k == 2 ^ 64) with
    | some k =>
      let u := Fn.urep S (x + 1) e
      some ((S.setReg rd (some ((IExpr.var x).smul (2 ^ k)))).addFacts (u.2 ++ quotFacts x u.1 (2 ^ k)))
    | none => none

end Fn

end NoCompiler.Typed
