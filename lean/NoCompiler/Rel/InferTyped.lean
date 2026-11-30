import NoCompiler.Rel.Point
import NoCompiler.Rel.Refine

/-
Inference with the type checker's types (untrusted): the unary facts of each cut, read off the
types at its two points, and the separation of the signatures' capabilities.

At a cut point the type says, for the registers it types, `r` is `int(e)` (`e` over index
variables), the index variables' constraints, and the capabilities held. The candidates are
what the relational checker can use: the least power-of-two bound of each typed register, the
order between typed registers and the entry registers, and for the capabilities that their
bytes do not wrap and that a writable one misses each other one. A candidate is kept when the
type entails it (`styEntails`, the check the kernel repeats in `uniOkWith`). Unneeded ones are
dropped by `minimize`.
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

/-- An index expression as a term: each variable by a register that holds it (a typed register
    at the point, or the entry register of a register variable). -/
def iexprAt (side : Bool) (f : Fn) (S : STy) (e : IExpr) : Option Tm := do
  let ts ← e.terms.mapM fun (k, v) => do
    let a ← match S.regs.find? (fun q => q.2 == IExpr.var v && q.1.val != 0) with
      | some q => some (Tm.hv side q.1.val)
      | none => (f.regVar.find? (·.2 == v)).map fun q => Tm.var q.1.val
    pure (Tm.rop .mul (.lit (BitVec.ofInt 64 k)) a)
  pure (ts.foldl (fun acc t => .rop .add acc t) (.lit (BitVec.ofInt 64 e.const)))

/-- The bytes `[base, base + len)` do not wrap. -/
def nowrapT (base len : Tm) : Tm :=
  .ite (.br .beq len (.lit 0)) (.blit true)
    (.bnot (.br .bltu (.rop .add (.rop .add base len) (.lit (-1))) base))

/-- Two byte ranges are disjoint. -/
def disjRangeT (b l b' l' : Tm) : Tm :=
  .ite (.br .beq l (.lit 0)) (.blit true) (.ite (.br .beq l' (.lit 0)) (.blit true)
    (.ite (.br .bltu (.rop .add (.rop .add b l) (.lit (-1))) b') (.blit true)
      (.br .bltu (.rop .add (.rop .add b' l') (.lit (-1))) b)))

/-- Byte capabilities as terms. -/
def capTms (tm : IExpr → Option Tm) (cs : List Cap) : List (Bool × Tm × Tm) :=
  cs.filterMap fun c => match bytesOf c with
    | some b => match tm b.base, tm b.len with
      | some x, some y => some (c.exclusive, x, y)
      | _, _ => none
    | none => none

def capCands (tm : IExpr → Option Tm) (cs : List Cap) : List Tm :=
  let bs := capTms tm cs
  bs.map (fun (_, b, l) => nowrapT b l) ++
    bs.zipIdx.flatMap fun ((ex, b, l), i) => bs.zipIdx.filterMap fun ((_, b', l'), j) =>
      if i != j && ex then some (disjRangeT b l b' l') else none

/-- The candidate unary facts at a point of type `S`. -/
def uniCands (side : Bool) (f : Fn) (S : STy) (cap : Bool) : List Tm :=
  let cur := ((S.regs.map (·.1.val)).filter (· != 0)).eraseDups.map (Tm.hv side)
  let ent := (f.regVar.map (·.1.val)).eraseDups.map Tm.var
  let atoms := cur ++ ent
  let bounds := cur.flatMap fun x =>
    let le := fun (j : Nat) => Tm.bnot (.br .bltu (.lit (BitVec.ofNat 64 (2 ^ j))) x)
    (((List.range 64).find? fun j => styEntails side f S (le j)).map le).toList
  let rels := cur.flatMap fun x => atoms.flatMap fun y =>
    if x == y then [] else [Tm.br .bltu x y, .bnot (.br .bltu y x)]
  let caps := if cap then capCands (iexprAt side f S) (S.caps.map (·.cap)) else []
  -- alignment: the largest power of two up to 8 dividing each typed register
  let align := cur.filterMap fun x =>
    [3, 2, 1].findSome? fun j =>
      let t := Tm.br .beq (.rop .and x (.lit (BitVec.ofNat 64 (2 ^ j - 1)))) (.lit 0)
      if styEntails side f S t then some t else none
  bounds ++ align ++ (rels ++ caps).filter (styEntails side f S)

/-- The unary facts at the cut `(pL, pR)`. -/
def uniAt (side : Bool) (f : Fn) (pc : Word) (cap : Bool) : List Tm :=
  let k := ptOf f pc
  if k < f.size && f.pcOf k == pc then
    match f.tyAt k with
    | some S => uniCands side f S cap
    | none => []
  else []

def uniFor (fL fR : Fn) (cap : Bool) : Bool → Word → List Tm :=
  fun side pc => if side then uniAt true fR pc cap else uniAt false fL pc cap

/-- The separation of a signature's byte capabilities, over the entry registers. -/
def sigCapSeps (σ : Sig) : List Tm :=
  let tm := fun (e : IExpr) => iexprTm σ e
  let bs := capTms tm σ.entryCaps
  (bs.zipIdx.flatMap fun ((ex, b, l), i) => bs.zipIdx.filterMap fun ((_, b', l'), j) =>
    if i != j && ex then some (disjRangeT b l b' l') else none).filter (sigEntails σ)

end NoCompiler.Rel

namespace NoCompiler.Rel

/-- The conditional branches of a function's region. -/
def branchCount (c : Code) (D : Dom) : Nat :=
  (domPcs D).countP fun pc => match c.instr pc with
    | some (.branch ..) => true
    | _ => false

/-- From proposed certificates (`nocompiler-rel`, untrusted): each with the entry facts `A` added
    to `pre` and to every cut, the facts that are not inductive dropped (Houdini), the first the
    checker accepts; then again with the unary facts `U` at the cuts (when `useU`). A theorem may
    be stated about the result: it is a definite certificate, and its check is what is proved. -/
def pickCert (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (A : List Tm)
    (U : Bool → Word → List Tm) (useU : Bool) (cands : List Cert) (base : Cert) : Cert × Bool :=
  let prep := fun (u : Bool) (X0 : Cert) =>
    houdini { X0 with pre := X0.pre ++ A, cuts := X0.cuts.map fun (C : Cut) =>
      { C with facts := A ++ C.facts, uniL := if u then U false C.pcL else [],
               uniR := if u then U true C.pcR else [] } } cL DL eL cR DR eR 8
  -- with many branches a segment has exponentially many paths: the block-level split of the
  -- certificate (`refineCert`) is tried first, then the certificate as it is
  let many := branchCount cL DL + branchCount cR DR ≥ 6
  let first := fun (u : Bool) => cands.foldl (fun (acc : Cert × Bool) (Y0 : Cert) =>
    if acc.2 then acc else
      let Y := prep u Y0
      let blocks : Option Cert := if many then refineCert cL DL eL cR DR eR Y else none
      match blocks with
      | some Yb => if check cL DL eL cR DR eR Yb then (Yb, true) else (Y, check cL DL eL cR DR eR Y)
      | none => (Y, check cL DL eL cR DR eR Y)) (base, false)
  let r := first false
  if r.2 || !useU then r else first true

end NoCompiler.Rel
