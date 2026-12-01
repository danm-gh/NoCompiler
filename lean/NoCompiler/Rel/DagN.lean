import NoCompiler.Rel.DagSound

/-!
# The shared-graph checker with normal forms for bit-split arithmetic

`Rel/Dag.lean` compares linear forms over a table of operations. Hand-optimized field
arithmetic computes the same values through different splits of 128-bit column sums
(`(hi << 13) | (lo >> 51)` against per-product high words, a carry chain split early, operands
pre-shifted so that the high word of a product already is `p >> 51`), which share no syntax.
This checker normalizes them while it builds the table, as `crates/nocompiler-rel` does:

* **Overflow atoms.** `ovf es cs` is `⌊(Σ (k·xᵢ mod 2^64) + Σ c)/2^64⌋` over a multiset of words
  (sorted). The carry of `q + d` is `ovf(q ⊎ d) − ovf(q) − ovf(d)`, with each side split into its
  words. This holds for any split, so the carries of a chain of additions telescope in any order.
* **Column split.** `(Σ t) >> k = Σ (t >> k) + (Σ (t mod 2^k)) >> k − 2^(64−k)·ovf{t}`, and
  `(Σ t) mod 2^k = (Σ (t mod 2^k)) mod 2^k` (from `Nat` lemmas `split_div`, `split_mod`).
* **Folding a low part back.** `(c·(S mod 2^k) + R) >> k = (c·S + R) >> k − c·(S >> k)` (no wrap),
  and `(c·(S mod 2^k) + R) mod 2^k = (c·S + R) mod 2^k`.
* **Disjoint `or`** is `+`; **bound folds**: `x >> k = 0` when `x < 2^k`, `x & m = x` when `x ≤ m`, and an
  overflow of words that cannot carry is `0`.
* **Rules** (`Rule`): rewrite lemmas from the certificate, applied when an operation is built
  and its operands match. Their validity (`Rule.Valid`) is a hypothesis of the soundness theorem,
  discharged by a proof per rule.

Bounds: each table entry carries a claimed upper bound of its atom. The final table is checked
(`wfTabN`) to have each claim at least what the atom's operands' claims give (`atomBound`), and
the entry bounds of input words come from the precondition (`InputsOk`). A value that is a split
shift is recognized through an untrusted cache, re-checked by recomputing the split.

Sound by `dagN_sound` (Rel/DagNSound.lean).
-/
namespace NoCompiler.Rel.DagN
open NoCompiler NoCompiler.Rel
open NoCompiler.Rel.Dag (sumT insT Region DSide inRegion RegionsOk isRet regionOf)

def TOP : Nat := 2 ^ 64 - 1

/-! ## Atoms -/

inductive Atom where
  | entry (r : Nat)
  | init (op : LdOp) (a : NoCompiler.Rel.Dag.Lin)
  /-- `⌊(Σ (k·xᵢ mod 2^64) + Σ c) / 2^64⌋`. -/
  | ovf (es : List (Nat × Word)) (cs : List Word)
  | rop (op : ROp) (x y : NoCompiler.Rel.Dag.Lin)
  | rwop (op : RWOp) (x y : NoCompiler.Rel.Dag.Lin)
  | uop (op : UOp) (x : NoCompiler.Rel.Dag.Lin)
  | sh (op : ShOp) (x : NoCompiler.Rel.Dag.Lin) (n : Nat)
  | shw (op : ShWOp) (x : NoCompiler.Rel.Dag.Lin) (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The sum of the words `k·xᵢ` as natural numbers. -/
def sumN (v : Nat → Word) (es : List (Nat × Word)) : Nat := (es.map fun p => (p.2 * v p.1).toNat).sum

def sumC (cs : List Word) : Nat := (cs.map BitVec.toNat).sum

def ovfW (v : Nat → Word) (es : List (Nat × Word)) (cs : List Word) : Word :=
  BitVec.ofNat 64 ((sumN v es + sumC cs) / 2 ^ 64)

def Atom.eval (s0 : State) (v : Nat → Word) : Atom → Word
  | .entry r => regN s0 r
  | .init op a => loadVal op s0.mem (a.eval v)
  | .ovf es cs => ovfW v es cs
  | .rop op x y => evalR op (x.eval v) (y.eval v)
  | .rwop op x y => evalRW op (x.eval v) (y.eval v)
  | .uop op x => evalU op (x.eval v)
  | .sh op x n => evalSh op (x.eval v) n
  | .shw op x n => evalShW op (x.eval v) n

def Atom.refs : Atom → List Nat
  | .entry _ => []
  | .init _ a => a.refs
  | .ovf es _ => es.map (·.1)
  | .rop _ x y | .rwop _ x y => x.refs ++ y.refs
  | .uop _ x | .sh _ x _ | .shw _ x _ => x.refs

/-- A table: atoms with claimed bounds. -/
abbrev Tab := Array (Atom × Nat)

def vals (s0 : State) (T : Tab) (i : Nat) : Word :=
  if h : i < T.size then T[i].1.eval s0 (fun j => if j < i then vals s0 T j else 0) else 0
termination_by i

/-! ## Bounds -/

/-- The claimed bound of atom `i` (`TOP` if there is none). -/
def bndAt (T : Tab) (i : Nat) : Nat := (T[i]?.map (·.2)).getD TOP

/-- A bound of a linear form from its atoms' bounds: the sum, if it does not wrap. -/
def linBound (T : Tab) (l : NoCompiler.Rel.Dag.Lin) : Nat :=
  let s := l.c.toNat + (l.t.map fun p => p.2.toNat * bndAt T p.1).sum
  if s < 2 ^ 64 then s else TOP

/-- The address `a` as `entry r + k`: the register and `k`. -/
def baseOf (T : Tab) (a : NoCompiler.Rel.Dag.Lin) : Option (Nat × Word) :=
  match a.t with
  | [(i, k)] =>
    if k = 1 then
      match T[i]? with
      | some (.entry r, _) => some (r, a.c)
      | _ => none
    else none
  | _ => none

/-- Input bounds: the 8-byte word at `entry r + k` is at most `m`. -/
abbrev Inputs := List (Nat × Word × Nat)

def inputBound (B : Inputs) (r : Nat) (k : Word) : Nat :=
  ((B.find? fun e => e.1 == r && e.2.1 == k).map (·.2.2)).getD TOP

/-- The bound of an atom from its operands' bounds. -/
def atomBound (T : Tab) (B : Inputs) : Atom → Nat
  | .init .ld a =>
    match baseOf T a with
    | some (r, k) => min (inputBound B r k) TOP
    | none => TOP
  | .ovf es cs => ((es.map fun p => min (p.2.toNat * bndAt T p.1) TOP).sum + sumC cs) / 2 ^ 64
  | .rop .mul x y => min (linBound T x * linBound T y) TOP
  | .rop .mulhu x y => linBound T x * linBound T y / 2 ^ 64
  | .rop .and x y => min (linBound T x) (linBound T y)
  | .sh .srli x n => linBound T x / 2 ^ n
  | _ => TOP

/-- Each atom refers to earlier ones only, and its claimed bound is at least `atomBound`. -/
def wfTabN (T : Tab) (B : Inputs) : Bool :=
  (List.range T.size).all fun i =>
    (T[i]?.map fun e => e.1.refs.all (· < i) && decide (atomBound T B e.1 ≤ e.2)).getD false

/-! ## Patterns and rules -/

inductive Pat where
  | var (i : Nat)
  | num (k : Word)
  | add (a b : Pat)
  | sub (a b : Pat)
  | scale (k : Word) (a : Pat)
  | op (op : ROp) (a b : Pat)
  | srl (a : Pat) (n : Nat)
  deriving DecidableEq, Repr, Inhabited

def Pat.eval (env : Nat → Word) : Pat → Word
  | .var i => env i
  | .num k => k
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .scale k a => k * a.eval env
  | .op o a b => evalR o (a.eval env) (b.eval env)
  | .srl a n => a.eval env >>> n

/-- A rewrite lemma: under `vᵢ < Nᵢ` for each hypothesis `(i, Nᵢ)`, `lhs = rhs`. -/
structure Rule where
  name : String
  nvars : Nat
  hyps : List (Nat × Nat)
  lhs : Pat
  rhs : Pat
  deriving Repr

def Rule.Valid (r : Rule) : Prop :=
  ∀ env : Nat → Word, (∀ h ∈ r.hyps, (env h.1).toNat < h.2) → r.lhs.eval env = r.rhs.eval env

/-! ## The table with its (untrusted) caches -/

structure DS where
  tab : Tab := #[]
  ix : Std.HashMap String Nat := {}
  /-- A linear form (by its text) that is `x >> n`: re-checked by recomputing the split. -/
  splits : Std.HashMap String (NoCompiler.Rel.Dag.Lin × Nat) := {}

def key (a : Atom) : String := reprStr a

def intern (B : Inputs) (ds : DS) (a : Atom) : DS × Nat :=
  let push := ({ ds with tab := ds.tab.push (a, atomBound ds.tab B a), ix := ds.ix.insert (key a) ds.tab.size },
    ds.tab.size)
  match ds.ix[key a]? with
  | some i => if (ds.tab[i]?.map (·.1)) = some a then (ds, i) else push
  | none => push

def mkAtom (B : Inputs) (ds : DS) (a : Atom) : DS × NoCompiler.Rel.Dag.Lin :=
  ((intern B ds a).1, NoCompiler.Rel.Dag.Lin.atom (intern B ds a).2)

/-- The words a linear form is the sum of. -/
def cwords (l : NoCompiler.Rel.Dag.Lin) : List Word := if l.c = 0 then [] else [l.c]

def sortEs (es : List (Nat × Word)) : List (Nat × Word) :=
  es.mergeSort fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.toNat ≤ b.2.toNat))

def sortCs (cs : List Word) : List Word := cs.mergeSort fun a b => decide (a.toNat ≤ b.toNat)

/-- `⌊Σ/2^64⌋` of a multiset of words: `0` when the bounds show it cannot carry. -/
def mkOvf (B : Inputs) (ds : DS) (es : List (Nat × Word)) (cs : List Word) : DS × NoCompiler.Rel.Dag.Lin :=
  if ((es.map fun p => min (p.2.toNat * bndAt ds.tab p.1) TOP).sum + sumC cs) < 2 ^ 64 then (ds, .const 0)
  else mkAtom B ds (.ovf (sortEs es) (sortCs cs))

/-- The carry out of `q + d`. -/
def mkCarry (B : Inputs) (ds : DS) (q d : NoCompiler.Rel.Dag.Lin) : DS × NoCompiler.Rel.Dag.Lin :=
  let (ds1, a) := mkOvf B ds (q.t ++ d.t) (cwords q ++ cwords d)
  let (ds2, b) := mkOvf B ds1 q.t (cwords q)
  let (ds3, c) := mkOvf B ds2 d.t (cwords d)
  (ds3, (a.sub b).sub c)

def ordered (op : ROp) (x y : NoCompiler.Rel.Dag.Lin) : Atom := if x.le y then .rop op x y else .rop op y x

def commutes (op : ROp) : Bool :=
  match op with
  | .mul | .mulhu | .and | .or | .xor => true
  | _ => false

/-- A low mask `2^n − 1` (`0 < n < 64`): its `n`. -/
def lowMask (m : Word) : Option Nat :=
  let n := (m.toNat + 1).log2
  if 0 < n ∧ n < 64 ∧ m.toNat + 1 = 2 ^ n then some n else none

/-- The candidate `y` with `x = k·y` (the odd part of `k` inverted modulo 2^64). -/
def divCand (x : NoCompiler.Rel.Dag.Lin) (k : Word) : NoCompiler.Rel.Dag.Lin :=
  let s := k.toNat.log2
  let s : Nat := (List.range (s + 1)).foldl (fun acc j => if k.toNat % 2 ^ j = 0 then j else acc) 0
  let odd : Word := k >>> s
  let inv := (List.range 6).foldl (fun (i : Word) _ => i * (2 - odd * i)) odd
  ⟨(x.c >>> s) * inv, x.t.map fun (p : Nat × Word) => (p.1, (p.2 >>> s : Word) * inv)⟩

/-- `x = k·y`: `y` (when the division is exact, checked by multiplying back). -/
def divide (x : NoCompiler.Rel.Dag.Lin) (k : Word) : Option NoCompiler.Rel.Dag.Lin :=
  if k = 0 then none else if (divCand x k).scale k == x then some (divCand x k) else none

/-- The single atom a linear form is. -/
def single (T : Tab) (l : NoCompiler.Rel.Dag.Lin) : Option Atom :=
  match l.c == 0, l.t with
  | true, [(i, k)] => if k = 1 then (T[i]?.map (·.1)) else none
  | _, _ => none

/-- Match a pattern against a value: the bindings of the variables. -/
def pmatch (T : Tab) : Pat → NoCompiler.Rel.Dag.Lin → List (Nat × NoCompiler.Rel.Dag.Lin) → Option (List (Nat × NoCompiler.Rel.Dag.Lin))
  | .var i, v, env =>
    match env.lookup i with
    | some w => if w == v then some env else none
    | none => some ((i, v) :: env)
  | .num k, v, env => if v.isConst && v.c == k then some env else none
  | .scale k p, v, env =>
    match divide v k with
    | some y => pmatch T p y env
    | none => none
  | .op o a b, v, env =>
    match single T v with
    | some (.rop o' x y) =>
      if o' = o then
        match pmatch T a x env >>= pmatch T b y with
        | some e => some e
        | none => if commutes o then pmatch T a y env >>= pmatch T b x else none
      else none
    | _ => none
  | .srl p n, v, env =>
    match single T v with
    | some (.sh .srli x n') => if n' = n then pmatch T p x env else none
    | _ => none
  | _, _, _ => none

/-! ## Normalization (with fuel) -/

/-- The splits of `x` at bit `n`: elements `t` with `t ≥ 2^n` possible. -/
def bigElem (T : Tab) (n : Nat) (p : Nat × Word) : Bool := decide (2 ^ n ≤ p.2.toNat * bndAt T p.1)

/-- The terms `c·and(S, 2^n − 1)` (S with at least two words) of `x`: `x` with each replaced
    by `c·S`, and the `(S, c)`. -/
def unfoldLow (T : Tab) (x : NoCompiler.Rel.Dag.Lin) (n : Nat) : Option (NoCompiler.Rel.Dag.Lin × List (NoCompiler.Rel.Dag.Lin × Word)) :=
  let hits := x.t.filterMap fun p =>
    match ((T[p.1]?.map (·.1)) : Option Atom) with
    | some (.rop .and s m) =>
      if m.isConst ∧ m.c.toNat + 1 = 2 ^ n ∧ 2 ≤ s.t.length + (cwords s).length then some (p.1, s, p.2) else none
    | _ => none
  if hits.isEmpty then none else
  some (hits.foldl (fun acc h => (acc.sub ((NoCompiler.Rel.Dag.Lin.atom h.1).scale h.2.2)).add (h.2.1.scale h.2.2)) x,
    hits.map fun h => (h.2.1, h.2.2))

/-- `y` has only multiples of `2^b` (all coefficients and the constant), `b` the bit length of
    `bx + 1`: then `x ≤ bx` misses all of `y`'s bits. -/
def disjoint (bx : Nat) (y : NoCompiler.Rel.Dag.Lin) : Bool :=
  let b := (bx + 1).log2 + (if bx + 1 = 2 ^ (bx + 1).log2 then 0 else 1)
  decide (b < 64) && decide (y.c.toNat % 2 ^ b = 0) && y.t.all fun p => decide (p.2.toNat % 2 ^ b = 0)

/-- A rule's left side against an operation about to be built (`head` with operands `args`). -/
def matchHead (T : Tab) (lhs head : Pat) (args : List NoCompiler.Rel.Dag.Lin) : Option (List (Nat × NoCompiler.Rel.Dag.Lin)) :=
  match lhs, head, args with
  | .op o a b, .op o' _ _, [x, y] =>
    if o = o' then
      match pmatch T a x [] >>= pmatch T b y with
      | some e => some e
      | none => if commutes o then pmatch T a y [] >>= pmatch T b x else none
    else none
  | .srl a n, .srl _ n', [x] => if n = n' then pmatch T a x [] else none
  | _, _, _ => none

/-- The first rule whose left side matches and whose hypotheses the bounds show. -/
def pickRule (T : Tab) (rules : List Rule) (head : Pat) (args : List NoCompiler.Rel.Dag.Lin) : Option (Rule × List (Nat × NoCompiler.Rel.Dag.Lin)) :=
  rules.findSome? fun r =>
    match matchHead T r.lhs head args with
    | some env =>
      if r.hyps.all (fun h => match env.lookup h.1 with
          | some v => decide (linBound T v < h.2)
          | none => false) then some (r, env) else none
    | none => none

/-- A pattern's value without normal forms (each operation an atom). -/
def buildRaw (B : Inputs) : DS → Pat → List (Nat × NoCompiler.Rel.Dag.Lin) → DS × NoCompiler.Rel.Dag.Lin
  | ds, .var i, env => (ds, (env.lookup i).getD (.const 0))
  | ds, .num k, _ => (ds, .const k)
  | ds, .add a b, env =>
    let (d1, x) := buildRaw B ds a env
    let (d2, y) := buildRaw B d1 b env
    (d2, x.add y)
  | ds, .sub a b, env =>
    let (d1, x) := buildRaw B ds a env
    let (d2, y) := buildRaw B d1 b env
    (d2, x.sub y)
  | ds, .scale k a, env =>
    let (d1, x) := buildRaw B ds a env
    (d1, x.scale k)
  | ds, .op o a b, env =>
    let (d1, x) := buildRaw B ds a env
    let (d2, y) := buildRaw B d1 b env
    mkAtom B d2 (.rop o x y)
  | ds, .srl a n, env =>
    let (d1, x) := buildRaw B ds a env
    mkAtom B d1 (.sh .srli x n)

-- The value of an operation, normalized. Every function takes fuel; out of fuel, the
-- operation is an atom.
mutual

/-- `x >> n`. -/
def nSrl (B : Inputs) (rules : List Rule) : Nat → DS → NoCompiler.Rel.Dag.Lin → Nat → DS × NoCompiler.Rel.Dag.Lin
  | 0, ds, x, n => mkAtom B ds (.sh .srli x n)
  | fu + 1, ds, x, n =>
    if x.isConst then (ds, .const (x.c >>> n)) else
    if n = 0 then (ds, x) else
    if 64 ≤ n then (ds, .const 0) else
    if bound B rules fu ds x < 2 ^ n then (ds, .const 0) else
    match unfoldLow ds.tab x n with
    | some (x2, folded) =>
      if linBound ds.tab x + (folded.map fun sc => sc.2.toNat * linBound ds.tab sc.1).sum < 2 ^ 64 then
        let (ds1, r) := nSrl B rules fu ds x2 n
        folded.foldl (fun (acc : DS × NoCompiler.Rel.Dag.Lin) sc =>
          let (dsa, q) := nSrl B rules fu acc.1 sc.1 n
          (dsa, acc.2.sub (q.scale sc.2))) (ds1, r)
      else split B rules fu ds x n
    | none => split B rules fu ds x n

/-- The column split of `x >> n` (or the atom, or a rule's rewrite). -/
def split (B : Inputs) (rules : List Rule) : Nat → DS → NoCompiler.Rel.Dag.Lin → Nat → DS × NoCompiler.Rel.Dag.Lin
  | 0, ds, x, n => mkAtom B ds (.sh .srli x n)
  | fu + 1, ds, x, n =>
    let es := x.t
    let cs := cwords x
    if 2 ≤ es.length + cs.length ∧ (es.any (bigElem ds.tab n) ∨ cs.any fun c => decide (2 ^ n ≤ c.toNat)) ∧
        (es.length + cs.length) * 2 ^ n < 2 ^ 64 then
      let m : NoCompiler.Rel.Dag.Lin := .const (BitVec.ofNat 64 (2 ^ n - 1))
      -- Σ (t >> n) and Σ (t mod 2^n), over the terms then the constants
      let st := es.foldl (fun (acc : DS × NoCompiler.Rel.Dag.Lin × NoCompiler.Rel.Dag.Lin) p =>
        let t : NoCompiler.Rel.Dag.Lin := ⟨0, [p]⟩
        let (d1, hi) := nSrl B rules fu acc.1 t n
        let (d2, lo) := nAnd B rules fu d1 t m
        (d2, acc.2.1.add hi, acc.2.2.add lo)) (ds, .const 0, .const 0)
      let st := cs.foldl (fun (acc : DS × NoCompiler.Rel.Dag.Lin × NoCompiler.Rel.Dag.Lin) (c : Word) =>
        (acc.1, acc.2.1.add (.const (c >>> n)), acc.2.2.add (.const (c &&& BitVec.ofNat 64 (2 ^ n - 1)))))
        st
      let (d3, lh) := nSrl B rules fu st.1 st.2.2 n
      let (d4, o) := mkOvf B d3 es cs
      let r := (st.2.1.add lh).sub (o.scale (BitVec.twoPow 64 (64 - n)))
      ({ d4 with splits := d4.splits.insert (reprStr r) (x, n) }, r)
    else
      match applyRules B rules fu ds (.srl (.var 0) n) [x] with
      | some r => r
      | none => mkAtom B ds (.sh .srli x n)

/-- `x & m`, `m` a constant. -/
def nAnd (B : Inputs) (rules : List Rule) : Nat → DS → NoCompiler.Rel.Dag.Lin → NoCompiler.Rel.Dag.Lin → DS × NoCompiler.Rel.Dag.Lin
  | 0, ds, x, m => mkAtom B ds (ordered .and x m)
  | fu + 1, ds, x, m =>
    if x.isConst && m.isConst then (ds, .const (x.c &&& m.c)) else
    match (if m.isConst then lowMask m.c else none) with
    | none => nOp B rules fu ds .and x m
    | some n =>
      if bound B rules fu ds x ≤ m.c.toNat then (ds, x) else
      match unfoldLow ds.tab x n with
      | some (x2, _) => nAnd B rules fu ds x2 m
      | none =>
        let es := x.t
        let cs := cwords x
        if 2 ≤ es.length + cs.length ∧ (es.any (bigElem ds.tab n) ∨ cs.any fun c => decide (m.c.toNat < c.toNat)) ∧
            (es.length + cs.length) * 2 ^ n < 2 ^ 64 then
          let st := es.foldl (fun (acc : DS × NoCompiler.Rel.Dag.Lin) p =>
            let (d1, lo) := nAnd B rules fu acc.1 ⟨0, [p]⟩ m
            (d1, acc.2.add lo)) (ds, .const 0)
          let low := cs.foldl (fun (acc : NoCompiler.Rel.Dag.Lin) (c : Word) => acc.add (.const (c &&& m.c))) st.2
          mkAtom B st.1 (ordered .and low m)
        else nOp B rules fu ds .and x m

/-- `x | y`: `x + y` when the bits are disjoint. -/
def nOr (B : Inputs) (rules : List Rule) : Nat → DS → NoCompiler.Rel.Dag.Lin → NoCompiler.Rel.Dag.Lin → DS × NoCompiler.Rel.Dag.Lin
  | 0, ds, x, y => mkAtom B ds (ordered .or x y)
  | fu + 1, ds, x, y =>
    if x.isConst && y.isConst then (ds, .const (x.c ||| y.c)) else
    if disjoint (bound B rules fu ds x) y || disjoint (bound B rules fu ds y) x then (ds, x.add y)
    else nOp B rules fu ds .or x y

/-- Another two-operand operation: a rule's rewrite, or the atom. -/
def nOp (B : Inputs) (rules : List Rule) : Nat → DS → ROp → NoCompiler.Rel.Dag.Lin → NoCompiler.Rel.Dag.Lin → DS × NoCompiler.Rel.Dag.Lin
  | 0, ds, op, x, y => mkAtom B ds (if commutes op then ordered op x y else .rop op x y)
  | fu + 1, ds, op, x, y =>
    match applyRules B rules fu ds (.op op (.var 0) (.var 1)) [x, y] with
    | some r => r
    | none => mkAtom B ds (if commutes op then ordered op x y else .rop op x y)

/-- A bound of a value: of its linear form, or (a split shift, re-checked) `bx >> n`. -/
def bound (B : Inputs) (rules : List Rule) : Nat → DS → NoCompiler.Rel.Dag.Lin → Nat
  | 0, ds, x => linBound ds.tab x
  | fu + 1, ds, x =>
    match ds.splits[reprStr x]? with
    | some (y, n) =>
      let r := nSrl B rules fu ds y n
      if r.2 == x && r.1.tab.size == ds.tab.size && n < 64 then
        min (linBound ds.tab x) (min (bound B rules fu ds y / 2 ^ n) (2 ^ (64 - n) - 1))
      else linBound ds.tab x
    | none => linBound ds.tab x

/-- The first rule that applies to `head` with operands `args`, rewritten. -/
def applyRules (B : Inputs) (rules : List Rule) : Nat → DS → Pat → List NoCompiler.Rel.Dag.Lin → Option (DS × NoCompiler.Rel.Dag.Lin)
  | 0, _, _, _ => none
  | fu + 1, ds, head, args =>
    match pickRule ds.tab rules head args with
    | some (r, env) => some (build B rules fu ds r.rhs env)
    | none => none

/-- Build a pattern's value, normalized. -/
def build (B : Inputs) (rules : List Rule) : Nat → DS → Pat → List (Nat × NoCompiler.Rel.Dag.Lin) → DS × NoCompiler.Rel.Dag.Lin
  | 0, ds, p, env => buildRaw B ds p env
  | fu + 1, ds, p, env =>
    match p with
    | .var i => (ds, (env.lookup i).getD (.const 0))
    | .num k => (ds, .const k)
    | .add a b =>
      let (d1, x) := build B rules fu ds a env
      let (d2, y) := build B rules fu d1 b env
      (d2, x.add y)
    | .sub a b =>
      let (d1, x) := build B rules fu ds a env
      let (d2, y) := build B rules fu d1 b env
      (d2, x.sub y)
    | .scale k a =>
      let (d1, x) := build B rules fu ds a env
      (d1, x.scale k)
    | .op o a b =>
      let (d1, x) := build B rules fu ds a env
      let (d2, y) := build B rules fu d1 b env
      nRop B rules fu d2 o x y
    | .srl a n =>
      let (d1, x) := build B rules fu ds a env
      nSrl B rules fu d1 x n

/-- A register-register operation. -/
def nRop (B : Inputs) (rules : List Rule) : Nat → DS → ROp → NoCompiler.Rel.Dag.Lin → NoCompiler.Rel.Dag.Lin → DS × NoCompiler.Rel.Dag.Lin
  | 0, ds, op, x, y => mkAtom B ds (.rop op x y)
  | fu + 1, ds, op, x, y =>
    if x.isConst && y.isConst then (ds, .const (evalR op x.c y.c)) else
    match op with
    | .add => (ds, x.add y)
    | .sub => (ds, x.sub y)
    | .sh1add => (ds, (x.scale 2).add y)
    | .sh2add => (ds, (x.scale 4).add y)
    | .sh3add => (ds, (x.scale 8).add y)
    | .mul =>
      if y.isConst then (ds, x.scale y.c) else if x.isConst then (ds, y.scale x.c)
      else nOp B rules fu ds .mul x y
    | .sltu =>
      -- x <u y is the carry out of y + (x − y)
      mkCarry B ds y (x.sub y)
    | .and => if y.isConst then nAnd B rules fu ds x y else if x.isConst then nAnd B rules fu ds y x
      else nOp B rules fu ds .and x y
    | .or => nOr B rules fu ds x y
    | .srl => if y.isConst then nSrl B rules fu ds x (y.c.toNat % 64) else nOp B rules fu ds .srl x y
    | op => nOp B rules fu ds op x y

end

/-! ## Memory -/

def misses (T : Tab) (R : List NoCompiler.Rel.Dag.Region) (a : NoCompiler.Rel.Dag.Lin) (n : Nat) (b : NoCompiler.Rel.Dag.Lin) (w : Nat) : Bool :=
  (a.t == b.t && (List.range n).all fun i => decide (w ≤ ((a.c - b.c).toNat + i) % 2 ^ 64)) ||
    match baseOf T a, baseOf T b with
    | some (ra, ka), some (rb, kb) =>
      match regionOf R ra ka n, regionOf R rb kb w with
      | some i, some j => i != j && (NoCompiler.Rel.Dag.wrOf R i || NoCompiler.Rel.Dag.wrOf R j)
      | _, _ => false
    | _, _ => false

def dLoad (B : Inputs) (ds : DS) (R : List NoCompiler.Rel.Dag.Region) (op : LdOp) (a : NoCompiler.Rel.Dag.Lin) : List (NoCompiler.Rel.Dag.Lin × Nat × NoCompiler.Rel.Dag.Lin) → Option (DS × NoCompiler.Rel.Dag.Lin)
  | [] => some (mkAtom B ds (.init op a))
  | (b, w, x) :: rest =>
    if a == b && w == 8 && op == .ld then some (ds, x)
    else if misses ds.tab R a op.width b w then dLoad B ds R op a rest
    else none

/-! ## Running one side -/

structure Ctx where
  B : Inputs
  rules : List Rule
  R : List NoCompiler.Rel.Dag.Region
  fuel : Nat

def dSh (C : Ctx) (ds : DS) (op : ShOp) (x : NoCompiler.Rel.Dag.Lin) (n : Nat) : DS × NoCompiler.Rel.Dag.Lin :=
  if x.isConst then (ds, .const (evalSh op x.c n)) else
  match op with
  | .slli => (ds, x.scale (BitVec.twoPow 64 n))
  | .srli => nSrl C.B C.rules C.fuel ds x n
  | op => mkAtom C.B ds (.sh op x n)

/-- A 32-bit operation: folded on constants. -/
def rwopN (B : Inputs) (ds : DS) (op : RWOp) (x y : NoCompiler.Rel.Dag.Lin) : DS × NoCompiler.Rel.Dag.Lin :=
  if x.isConst && y.isConst then (ds, .const (evalRW op x.c y.c)) else mkAtom B ds (.rwop op x y)

def dStep (C : Ctx) (ds : DS) (pc : Word) (σ : DSide) : Instr → Option (DS × DSide)
  | .lui rd imm => some (ds, σ.set rd (.const ((imm.setWidth 32 <<< 12).signExtend 64)))
  | .auipc rd imm => some (ds, σ.set rd (.const (pc + (imm.setWidth 32 <<< 12).signExtend 64)))
  | .iop op rd rs1 imm =>
    let r := nRop C.B C.rules C.fuel ds (iopR op) (σ.get rs1) (.const (imm.signExtend 64))
    some (r.1, σ.set rd r.2)
  | .rop op rd rs1 rs2 =>
    let r := nRop C.B C.rules C.fuel ds op (σ.get rs1) (σ.get rs2)
    some (r.1, σ.set rd r.2)
  | .rwop op rd rs1 rs2 =>
    let r := rwopN C.B ds op (σ.get rs1) (σ.get rs2)
    some (r.1, σ.set rd r.2)
  | .addiw rd rs1 imm =>
    let r := rwopN C.B ds .addw (σ.get rs1) (.const (imm.signExtend 64))
    some (r.1, σ.set rd r.2)
  | .uop op rd rs1 =>
    let r := if (σ.get rs1).isConst then (ds, .const (evalU op (σ.get rs1).c)) else mkAtom C.B ds (.uop op (σ.get rs1))
    some (r.1, σ.set rd r.2)
  | .shift op rd rs1 sh =>
    let r := dSh C ds op (σ.get rs1) sh.toNat
    some (r.1, σ.set rd r.2)
  | .shiftw op rd rs1 sh =>
    let r := if (σ.get rs1).isConst then (ds, .const (evalShW op (σ.get rs1).c sh.toNat))
      else mkAtom C.B ds (.shw op (σ.get rs1) sh.toNat)
    some (r.1, σ.set rd r.2)
  | .load op rd rs1 off =>
    match dLoad C.B ds C.R op ((σ.get rs1).add (.const (off.signExtend 64))) σ.stores with
    | some r => some (r.1, σ.set rd r.2)
    | none => none
  | .store op rs1 rs2 off =>
    some (ds, { σ with stores := ((σ.get rs1).add (.const (off.signExtend 64)), op.width, σ.get rs2) :: σ.stores })
  | _ => none

def dRun (c : Code) (D : Dom) (C : Ctx) (ira : Nat) : Nat → DS → DSide → Word → Option (DS × DSide)
  | 0, _, _, _ => none
  | n + 1, ds, σ, pc =>
    if D.mem pc then
      match c.instr pc with
      | none => none
      | some i =>
        if isRet σ ira i then some (ds, σ) else
        match dStep C ds pc σ i with
        | some (ds', σ') => dRun c D C ira n ds' σ' (pc + 4)
        | none => none
    else none

/-! ## The check -/

structure DagCertN where
  outs : List Reg
  zone : Nat
  /-- Regions the precondition declares pairwise disjoint (buffers, the stack). -/
  regions : List NoCompiler.Rel.Dag.Region
  /-- Input bounds the precondition states. -/
  inputs : Inputs := []
  rules : List Rule := []
  fuel : Nat := 4096
  /-- The normalizers' fuel (nesting depth). -/
  depth : Nat := 24

def DagCertN.ctx (C : DagCertN) : Ctx := ⟨C.inputs, C.rules, C.regions, C.depth⟩

def outside (T : Tab) (zone : Nat) (st : List (NoCompiler.Rel.Dag.Lin × Nat × NoCompiler.Rel.Dag.Lin)) : List (NoCompiler.Rel.Dag.Lin × Nat × NoCompiler.Rel.Dag.Lin) :=
  st.filter fun (a, w, _) =>
    match baseOf T a with
    | some (2, k) => !decide ((k + BitVec.ofNat 64 zone).toNat + w ≤ zone)
    | _ => true

def entryDS : DS × (Nat → NoCompiler.Rel.Dag.Lin) :=
  (List.range 32).foldl (fun (acc : DS × (Nat → NoCompiler.Rel.Dag.Lin)) r =>
    let (ds', i) := intern [] acc.1 (.entry r)
    (ds', fun q => if q = r then NoCompiler.Rel.Dag.Lin.atom i else acc.2 q)) ({}, fun _ => .const 0)

def entryRa : Nat := (intern [] entryDS.1 (.entry 1)).2

def entryOk (T : Tab) (regs : Nat → NoCompiler.Rel.Dag.Lin) (ira : Nat) : Bool :=
  (T[ira]?.map (·.1)) == some (.entry 1) && (List.range 32).all fun r => r == 0 ||
    match (regs r).t with
    | [(i, k)] => ((regs r).c == 0 && k == 1) && (T[i]?.map (·.1)) == some (.entry r)
    | _ => false

def dagCheckN (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (C : DagCertN) : Bool :=
  match dRun cL DL C.ctx entryRa C.fuel entryDS.1 { regs := entryDS.2 } eL with
  | none => false
  | some (ds1, σL) =>
    match dRun cR DR C.ctx entryRa C.fuel ds1 { regs := entryDS.2 } eR with
    | none => false
    | some (ds, σR) =>
      ((wfTabN ds.tab C.inputs && entryOk ds.tab entryDS.2 entryRa) &&
        C.outs.all (fun r => σL.get r == σR.get r)) &&
        outside ds.tab C.zone σL.stores == outside ds.tab C.zone σR.stores

/-! ## The precondition -/

/-- The input words are within their bounds on the entry state. -/
def InputsOk (B : Inputs) (s : State) : Prop :=
  ∀ e ∈ B, (loadVal .ld s.mem (regN s e.1 + e.2.1)).toNat ≤ e.2.2

def PreN (C : DagCertN) (s : State) : Prop := RegionsOk C.regions s ∧ InputsOk C.inputs s

end NoCompiler.Rel.DagN
