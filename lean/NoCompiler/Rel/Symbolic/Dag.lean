import NoCompiler.Rel.Checker.Soundness
import Std.Data.HashMap

/-!
# A relational checker for straight-line code over a shared term graph

The tree terms of `Rel/Term.lean` copy a value into every use; in the long straight-line
computations of field arithmetic (each partial sum feeds several later ones) they grow
exponentially. Here a value is a linear form `c + Σ kᵢ·xᵢ` modulo 2^64 over *atoms*, and an
atom is an entry of a table built during the run (an operation over linear forms of earlier
atoms). Atoms are shared through a cache keyed by their description; the cache is not trusted:
an index it returns is used only after the table entry is checked to be that atom. Equal
computations then get equal linear forms, compared syntactically.

`sltu p q` is the carry out of `q + (p − q)`, written with its two operands in a fixed order,
so the two ways of testing the carry of an addition meet. Memory: each side's stores, latest
first; a load reads the latest store at the same address and width 8, goes past a store it
provably misses (constant distance, or two declared regions, which the theorem's
precondition says are disjoint), and otherwise reads the entry memory (an atom both sides
share).

`dagCheck` is sound by `dag_sound` (Rel/DagSound.lean). Straight-line code only: a branch,
a jump other than the return, or an unsupported instruction fails the check.
-/
namespace NoCompiler.Rel.Dag
open NoCompiler NoCompiler.Rel

/-! ## Linear forms over atoms -/

structure Lin where
  c : Word
  t : List (Nat × Word)
  deriving DecidableEq, Repr, Inhabited

def sumT (v : Nat → Word) : List (Nat × Word) → Word
  | [] => 0
  | p :: r => p.2 * v p.1 + sumT v r

def Lin.eval (v : Nat → Word) (l : Lin) : Word := l.c + sumT v l.t

/-- Bound a linear form using bounds for its atoms. Use the largest word if the
    natural-number bound cannot fit in a word. -/
def Lin.upperBound (x : Lin) (boundAt : Nat → Nat) : Nat :=
  let s := x.c.toNat + (x.t.map fun p => p.2.toNat * boundAt p.1).sum
  if s < 2 ^ 64 then s else 2 ^ 64 - 1

/-- Add `k·xᵢ` to a sorted list of terms (coefficients merged, zeros dropped). -/
def insT (i : Nat) (k : Word) : List (Nat × Word) → List (Nat × Word)
  | [] => if k = 0 then [] else [(i, k)]
  | (j, m) :: r =>
    if i < j then (if k = 0 then (j, m) :: r else (i, k) :: (j, m) :: r)
    else if i = j then (if k + m = 0 then r else (j, k + m) :: r)
    else (j, m) :: insT i k r

def Lin.const (k : Word) : Lin := ⟨k, []⟩
def Lin.atom (i : Nat) : Lin := ⟨0, [(i, 1)]⟩
def Lin.add (x y : Lin) : Lin := ⟨x.c + y.c, y.t.foldr (fun p acc => insT p.1 p.2 acc) x.t⟩
def Lin.scale (k : Word) (x : Lin) : Lin := ⟨k * x.c, x.t.foldr (fun p acc => insT p.1 (k * p.2) acc) []⟩
def Lin.sub (x y : Lin) : Lin := x.add (y.scale (-1))
def Lin.isConst (x : Lin) : Bool := x.t.isEmpty
def Lin.refs (l : Lin) : List Nat := l.t.map (·.1)

/-- A fixed order on linear forms (to write commutative operations one way). -/
def Lin.le (x y : Lin) : Bool := reprStr x ≤ reprStr y

/-! ## Atoms -/

inductive Atom where
  | entry (r : Nat)
  | init (op : LdOp) (a : Lin)
  | carry (x y : Lin)
  | rop (op : ROp) (x y : Lin)
  | rwop (op : RWOp) (x y : Lin)
  | uop (op : UOp) (x : Lin)
  | sh (op : ShOp) (x : Lin) (n : Nat)
  | shw (op : ShWOp) (x : Lin) (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The carry out of `x + y`. -/
def carryW (x y : Word) : Word := bool64 (decide (2 ^ 64 ≤ x.toNat + y.toNat))

def Atom.eval (s0 : State) (v : Nat → Word) : Atom → Word
  | .entry r => regN s0 r
  | .init op a => loadVal op s0.mem (a.eval v)
  | .carry x y => carryW (x.eval v) (y.eval v)
  | .rop op x y => evalR op (x.eval v) (y.eval v)
  | .rwop op x y => evalRW op (x.eval v) (y.eval v)
  | .uop op x => evalU op (x.eval v)
  | .sh op x n => evalSh op (x.eval v) n
  | .shw op x n => evalShW op (x.eval v) n

def Atom.refs : Atom → List Nat
  | .entry _ => []
  | .init _ a => a.refs
  | .carry x y | .rop _ x y | .rwop _ x y => x.refs ++ y.refs
  | .uop _ x | .sh _ x _ | .shw _ x _ => x.refs

/-- The values of the atoms of a table, on the entry state `s0`. -/
def vals (s0 : State) (T : Array Atom) (i : Nat) : Word :=
  if h : i < T.size then T[i].eval s0 (fun j => if j < i then vals s0 T j else 0) else 0
termination_by i

/-- Each atom refers to earlier ones only. -/
def wfTab (T : Array Atom) : Bool :=
  (List.range T.size).all fun i => (T[i]?.map fun a => a.refs.all (· < i)).getD false

/-! ## The table, with its (untrusted) cache -/

structure DS where
  tab : Array Atom := #[]
  ix : Std.HashMap String Nat := {}

def key (a : Atom) : String := reprStr a

def intern (ds : DS) (a : Atom) : DS × Nat :=
  let push := ({ tab := ds.tab.push a, ix := ds.ix.insert (key a) ds.tab.size }, ds.tab.size)
  match ds.ix[key a]? with
  | some i => if ds.tab[i]? = some a then (ds, i) else push
  | none => push

def mkAtom (ds : DS) (a : Atom) : DS × Lin :=
  let (ds', i) := intern ds a
  (ds', Lin.atom i)

/-- `x op y` with `x`, `y` in a fixed order (for commutative operations). -/
def ordered (op : ROp) (x y : Lin) : Atom := if x.le y then .rop op x y else .rop op y x

def commutes (op : ROp) : Bool :=
  match op with
  | .mul | .mulhu | .and | .or | .xor => true
  | _ => false

/-- The value of a register-register operation. -/
def dRop (ds : DS) (op : ROp) (x y : Lin) : DS × Lin :=
  if x.isConst && y.isConst then (ds, .const (evalR op x.c y.c)) else
  match op with
  | .add => (ds, x.add y)
  | .sub => (ds, x.sub y)
  | .mul =>
    if y.isConst then (ds, x.scale y.c) else if x.isConst then (ds, y.scale x.c)
    else mkAtom ds (ordered .mul x y)
  | .sltu =>
    -- x <u y is the carry out of y + (x − y)
    let d := x.sub y
    mkAtom ds (if y.le d then .carry y d else .carry d y)
  | op => mkAtom ds (if commutes op then ordered op x y else .rop op x y)

/-- A shift by a constant: `slli` is a multiplication. -/
def dSh (ds : DS) (op : ShOp) (x : Lin) (n : Nat) : DS × Lin :=
  if x.isConst then (ds, .const (evalSh op x.c n)) else
  match op with
  | .slli => (ds, x.scale (BitVec.twoPow 64 n))
  | op => mkAtom ds (.sh op x n)

/-! ## Memory -/

/-- A region: the `len` bytes from register `r` (at the entry) plus `off`, and whether it may
    be written. Only pairs with a writable member must be disjoint (`RegionsOk`): two read-only
    regions may alias, as two read-only capabilities of a signature may. -/
abbrev Region := Nat × Word × Nat × Bool

/-- Whether region `i` is writable (false when there is none). -/
def wrOf (R : List Region) (i : Nat) : Bool := (R[i]?.map (·.2.2.2)).getD false

/-- The address `a` as `entry r + k`: the register and `k`. -/
def baseOfWith (entryAt : Nat → Option Nat) (a : Lin) : Option (Nat × Word) :=
  match a.t with
  | [(i, k)] =>
    if k = 1 then
      match entryAt i with
      | some r => some (r, a.c)
      | _ => none
    else none
  | _ => none

/-- The region (by index) the `n` bytes at `entry r + k` lie in. -/
def regionOf (R : List Region) (r : Nat) (k : Word) (n : Nat) : Option Nat :=
  R.findIdx? fun (r', off, len, _) => r' == r && decide ((k - off).toNat + n ≤ len)

/-- The `n` bytes at `a` miss the `w` bytes at `b`. -/
def missesWith (entryAt : Nat → Option Nat) (R : List Region) (a : Lin) (n : Nat) (b : Lin) (w : Nat) : Bool :=
  (a.t == b.t && (List.range n).all fun i => decide (w ≤ ((a.c - b.c).toNat + i) % 2 ^ 64)) ||
    match baseOfWith entryAt a, baseOfWith entryAt b with
    | some (ra, ka), some (rb, kb) =>
      match regionOf R ra ka n, regionOf R rb kb w with
      | some i, some j => i != j && (wrOf R i || wrOf R j)
      | _, _ => false
    | _, _ => false

/-- Look up an entry-register atom without interpreting any other atom. -/
def entryAt (T : Array Atom) (i : Nat) : Option Nat :=
  match T[i]? with
  | some (.entry r) => some r
  | _ => none

def baseOf (T : Array Atom) (a : Lin) : Option (Nat × Word) := baseOfWith (entryAt T) a

/-- The `n` bytes at `a` miss the `w` bytes at `b`. -/
def misses (T : Array Atom) (R : List Region) (a : Lin) (n : Nat) (b : Lin) (w : Nat) : Bool :=
  missesWith (entryAt T) R a n b w

/-- A load of `op` at `a` through the stores (latest first). -/
def dLoad (ds : DS) (R : List Region) (op : LdOp) (a : Lin) : List (Lin × Nat × Lin) → Option (DS × Lin)
  | [] => some (mkAtom ds (.init op a))
  | (b, w, x) :: rest =>
    if a == b && w == 8 && op == .ld then some (ds, x)
    else if misses ds.tab R a op.width b w then dLoad ds R op a rest
    else none

/-! ## Running one side -/

structure DSide where
  regs : Nat → Lin
  stores : List (Lin × Nat × Lin) := []

def DSide.get (σ : DSide) (r : Reg) : Lin := if r.val = 0 then .const 0 else σ.regs r.val
def DSide.set (σ : DSide) (r : Reg) (x : Lin) : DSide :=
  if r.val = 0 then σ else { σ with regs := fun q => if q = r.val then x else σ.regs q }

/-- One instruction other than the return: the new table and side, or none. -/
def dStep (ds : DS) (R : List Region) (pc : Word) (σ : DSide) : Instr → Option (DS × DSide)
  | .lui rd imm => some (ds, σ.set rd (.const ((imm.setWidth 32 <<< 12).signExtend 64)))
  | .auipc rd imm => some (ds, σ.set rd (.const (pc + (imm.setWidth 32 <<< 12).signExtend 64)))
  | .iop op rd rs1 imm =>
    some ((dRop ds (iopR op) (σ.get rs1) (.const (imm.signExtend 64))).1,
      σ.set rd (dRop ds (iopR op) (σ.get rs1) (.const (imm.signExtend 64))).2)
  | .rop op rd rs1 rs2 =>
    some ((dRop ds op (σ.get rs1) (σ.get rs2)).1, σ.set rd (dRop ds op (σ.get rs1) (σ.get rs2)).2)
  | .rwop op rd rs1 rs2 =>
    some ((mkAtom ds (.rwop op (σ.get rs1) (σ.get rs2))).1,
      σ.set rd (mkAtom ds (.rwop op (σ.get rs1) (σ.get rs2))).2)
  | .addiw rd rs1 imm =>
    some ((mkAtom ds (.rwop .addw (σ.get rs1) (.const (imm.signExtend 64)))).1,
      σ.set rd (mkAtom ds (.rwop .addw (σ.get rs1) (.const (imm.signExtend 64)))).2)
  | .uop op rd rs1 =>
    some ((mkAtom ds (.uop op (σ.get rs1))).1, σ.set rd (mkAtom ds (.uop op (σ.get rs1))).2)
  | .shift op rd rs1 sh =>
    some ((dSh ds op (σ.get rs1) sh.toNat).1, σ.set rd (dSh ds op (σ.get rs1) sh.toNat).2)
  | .shiftw op rd rs1 sh =>
    some ((mkAtom ds (.shw op (σ.get rs1) sh.toNat)).1,
      σ.set rd (mkAtom ds (.shw op (σ.get rs1) sh.toNat)).2)
  | .load op rd rs1 off =>
    match dLoad ds R op ((σ.get rs1).add (.const (off.signExtend 64))) σ.stores with
    | some r => some (r.1, σ.set rd r.2)
    | none => none
  | .store op rs1 rs2 off =>
    some (ds, { σ with stores := ((σ.get rs1).add (.const (off.signExtend 64)), op.width, σ.get rs2) :: σ.stores })
  | _ => none

/-- `ret`: `jalr x0, rs1, off` to the entry `ra` (atom `ira`). -/
def isRet (σ : DSide) (ira : Nat) : Instr → Bool
  | .jalr rd rs1 off => rd.val == 0 && (σ.get rs1).add (.const (off.signExtend 64)) == Lin.atom ira
  | _ => false

def dRun (c : Code) (D : Dom) (R : List Region) (ira : Nat) :
    Nat → DS → DSide → Word → Option (DS × DSide)
  | 0, _, _, _ => none
  | n + 1, ds, σ, pc =>
    if D.mem pc then
      match c.instr pc with
      | none => none
      | some i =>
        if isRet σ ira i then some (ds, σ) else
        match dStep ds R pc σ i with
        | some (ds', σ') => dRun c D R ira n ds' σ' (pc + 4)
        | none => none
    else none

/-! ## The check -/

structure DagCert where
  outs : List Reg
  zone : Nat
  /-- Regions the precondition declares pairwise disjoint (buffers, the stack). -/
  regions : List Region
  fuel : Nat := 4096
  deriving Repr

/-- The stores that are not inside the stack zone (the `zone` bytes below the entry sp). -/
def outside (T : Array Atom) (zone : Nat) (st : List (Lin × Nat × Lin)) : List (Lin × Nat × Lin) :=
  st.filter fun (a, w, _) =>
    match baseOf T a with
    | some (2, k) => !decide ((k + BitVec.ofNat 64 zone).toNat + w ≤ zone)
    | _ => true

/-- The entry side: register `r` is the atom `entry r`. -/
def entryDS : DS × (Nat → Lin) :=
  (List.range 32).foldl (fun (acc : DS × (Nat → Lin)) r =>
    let (ds', i) := intern acc.1 (.entry r)
    (ds', fun q => if q = r then Lin.atom i else acc.2 q)) ({}, fun _ => .const 0)

/-- The index of the entry `ra`. -/
def entryRa : Nat := (intern entryDS.1 (.entry 1)).2

def dagRun (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (C : DagCert) :
    Option (DS × DSide × DSide) := do
  let σ0 : DSide := { regs := entryDS.2 }
  let (ds1, σL) ← dRun cL DL C.regions entryRa C.fuel entryDS.1 σ0 eL
  let (ds2, σR) ← dRun cR DR C.regions entryRa C.fuel ds1 σ0 eR
  pure (ds2, σL, σR)

/-- The entry registers are the `entry` atoms of the final table (checked rather than proved). -/
def entryOk (T : Array Atom) (regs : Nat → Lin) (ira : Nat) : Bool :=
  T[ira]? == some (.entry 1) && (List.range 32).all fun r => r == 0 ||
    match (regs r).t with
    | [(i, k)] => ((regs r).c == 0 && k == 1) && T[i]? == some (.entry r)
    | _ => false

def dagCheck (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (C : DagCert) : Bool :=
  match dRun cL DL C.regions entryRa C.fuel entryDS.1 { regs := entryDS.2 } eL with
  | none => false
  | some (ds1, σL) =>
    match dRun cR DR C.regions entryRa C.fuel ds1 { regs := entryDS.2 } eR with
    | none => false
    | some (ds, σR) =>
      ((wfTab ds.tab && entryOk ds.tab entryDS.2 entryRa) &&
        C.outs.all (fun r => σL.get r == σR.get r)) &&
        outside ds.tab C.zone σL.stores == outside ds.tab C.zone σR.stores

/-! ## The precondition -/

def inRegion (s : State) (g : Region) (x : Word) : Prop :=
  (x - (regN s g.1 + g.2.1)).toNat < g.2.2.1

/-- The declared regions are disjoint on the entry state, pairwise among the pairs with a
    writable member (two read-only regions may overlap). -/
def RegionsOk (R : List Region) (s : State) : Prop :=
  ∀ i j (hi : i < R.length) (hj : j < R.length), i ≠ j → (R[i].2.2.2 || R[j].2.2.2) = true →
    ∀ x, inRegion s R[i] x → ¬ inRegion s R[j] x

theorem wrOf_eq {R : List Region} {i : Nat} (hi : i < R.length) : wrOf R i = R[i].2.2.2 := by
  simp [wrOf, List.getElem?_eq_getElem hi]

end NoCompiler.Rel.Dag
