import NoCompiler.A64.Rel.Infer
import NoCompiler.A64.Rel.TypedInv

/-!
Inference with the AArch64 typed checker's types (untrusted; `A64.Rel.checkU` decides and
`uniOkWith` checks the facts against the types). docs/rel/type-guided.md §3.1.

When `A64.Rel.infer` finds no certificate for a typed pair, the same cut choices are tried again
with the unary facts the types at the cut points entail (`TyView.cands`), assumed at the start of
each cut's segment. A fact that is not needed is dropped afterwards (one re-check per fact).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-- The candidate unary facts at `pc` of side `side`. -/
def uniForA (fL fR : Fn) (side : Bool) (pc : Word) : List Tm :=
  match viewAt (if side then fR else fL) pc with
  | some V => V.cands side
  | none => []

/-- The check inference runs with the unary facts (arithmetic by the SMT oracle). -/
def checkIU (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) :
    Bool :=
  Rel.Gen.checkWithU isa decInfer keep cL DL eL cR DR eR X

/-- Drop the unary facts the check does not need, one at a time. -/
def dropUnis (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) :
    Rel.Cert := Id.run do
  let mut Y := X
  for i in [0:X.cuts.length] do
    for side in [false, true] do
      let C := Y.cuts[i]!
      let fs := if side then C.uniR else C.uniL
      let mut keepFs := fs
      for f in fs do
        let fewer := keepFs.erase f
        let C' := if side then { C with uniR := fewer } else { C with uniL := fewer }
        let Y' := { Y with cuts := Y.cuts.set i C' }
        if checkIU cL DL eL cR DR eR Y' then
          keepFs := fewer
          Y := Y'
  return Y

/-- `infer`, then for a typed pair the cut choices again with the types' unary facts at the cuts.
    The result is to be checked with `checkU` (and `uniOkWith`). -/
def inferU (fL fR : Fn) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (outs : List Reg) (zone : Nat) (pre : List Tm) (table : Bool := true) : Rel.Cert × Bool := Id.run do
  let (X, ok) := infer cL DL eL cR DR eR outs zone pre table
  if ok then return (X, ok)
  let lL := loopCands cL DL
  let lR := loopCands cR DR
  if lL.isEmpty && lR.isEmpty then return (X, ok)
  let base : Rel.Cert := { outs := outs, zone := zone, pre := pre }
  let ratios : List (Nat × Nat) := [(1, 1), (2, 1), (1, 2)]
  let tries := (ratios.flatMap fun r => (cutChoices (lL.zip lR)).map fun c => (c, r)).take 24
  for (choice, (kL, kR)) in tries do
    let cuts0 : List Cut := choice.zipIdx.map fun ((pL, pR), i) =>
      { pcL := pL, pcR := pR, kL := kL, kR := kR, mem := i + 1 }
    let X2 := propose cL DL eL cR DR eR { base with cuts := cuts0 }
    let X3 := { X2 with cuts := X2.cuts.map fun C =>
      { C with uniL := uniForA fL fR false C.pcL, uniR := uniForA fL fR true C.pcR } }
    if checkIU cL DL eL cR DR eR X3 then
      let X4 := dropUnis cL DL eL cR DR eR X3
      if checkU cL DL eL cR DR eR X4 && uniOkWith fL fR X4 then return (X4, true)
      if checkU cL DL eL cR DR eR X3 && uniOkWith fL fR X3 then return (X3, true)
  return (X, false)

/-! ## The kernel's refutation table for `checkUV` -/

unsafe def refutationsUImpl (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Rel.Cert) : Bool × List (List (Tm × Bool)) := unsafeBaseIO do
  let r ← IO.mkRef ([] : List (List (Tm × Bool)))
  let ok := Rel.Gen.checkWithU isa (decArithWith (recordRefutation r)) keep cL DL eL cR DR eR X
  if ok then
    let ls ← r.get
    pure (true, ls)
  else
    let ls ← r.get
    pure (false, ls)

@[implemented_by refutationsUImpl]
opaque refutationsU (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (X : Rel.Cert) : Bool × List (List (Tm × Bool))

/-- `withTable` for `checkUV`: the refutations the check with the unary facts asks for. -/
def withTableU (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Rel.Cert) :
    Rel.Cert :=
  let ls := subsumeRefs ((refutationsU cL DL eL cR DR eR X).2.map shrinkRef)
  let tbl := ls.filterMap (fun L =>
    let q := refuteQuery L
    (Typed.Search.prove q).map fun cs => (L, Typed.STy.pruneCerts q cs))
  { X with table := orderByUse tbl
             (fun ref => Rel.Gen.checkWithU isa (decArithWith ref) keep cL DL eL cR DR eR X),
           search := false }

/-- The number of unary facts the certificate assumes at its cuts. -/
def uniCount (X : Rel.Cert) : Nat := X.cuts.foldl (fun n C => n + C.uniL.length + C.uniR.length) 0

/-- `pathCount` with the cuts' unary facts on the segments' paths (what `checkU` explores). -/
def pathCountU (X : Rel.Cert) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) :
    Nat × Nat :=
  let starts := (entrySide eL, X.rightEntry eR, factsPath X.pre, true, true) ::
    X.cuts.map fun C => (cutSide false C.pcLo C.regsL C.slotsL C.mem,
      cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory, factsPath (C.facts ++ C.uniFactsG),
      C.stepL, C.stepR)
  let ns := starts.map fun (σL, σR, P, sl, sr) => ((segEnds X cL DL cR DR σL σR P sl sr).getD []).length
  (ns.foldl max 0, ns.foldl (· + ·) 0)

/-- Inference for a typed pair: `inferU` when both functions are leaves (the unary facts are then
    discharged by `equiv_of_sigU`), else `infer`. With `table`, a certificate with unary facts
    gets `withTableU`'s table. -/
def inferT (fL fR : Fn) (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (outs : List Reg) (zone : Nat) (pre : List Tm) (table : Bool := true) : Rel.Cert × Bool :=
  if fL.leaf cL && fR.leaf cR then
    let (X, ok) := inferU fL fR cL DL eL cR DR eR outs zone pre table
    if ok && table && uniCount X > 0 then (withTableU cL DL eL cR DR eR X, ok) else (X, ok)
  else infer cL DL eL cR DR eR outs zone pre table

end NoCompiler.A64.Rel
