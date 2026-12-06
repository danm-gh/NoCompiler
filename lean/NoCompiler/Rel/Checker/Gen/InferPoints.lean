import NoCompiler.Rel.Checker.TypeGuided

namespace NoCompiler.Rel.Gen

/-- Get the candidate unary facts from the selected side's checked point view. -/
def pointCandidates (left right : Word → Option TyView) (side : Bool) (pc : Word) : List Tm :=
  match (if side then right else left) pc with
  | some view => view.cands side
  | none => []

/-- Drop the unary facts the check does not need, one at a time. -/
def dropUnis (check : Cert → Bool) (X : Cert) :
    Cert := Id.run do
  let mut Y := X
  for i in [0:X.cuts.length] do
    for side in [false, true] do
      let some C := Y.cuts[i]? | continue
      let fs := if side then C.uniR else C.uniL
      let mut keepFs := fs
      for f in fs do
        let fewer := keepFs.erase f
        let C' := if side then { C with uniR := fewer } else { C with uniL := fewer }
        let Y' := { Y with cuts := Y.cuts.set i C' }
        if check Y' then
          keepFs := fewer
          Y := Y'
  return Y

/-- Try candidate cuts with point facts and minimize an accepted result. -/
def inferPoints (base : Cert) (tries : List (List (Word × Word) × (Nat × Nat)))
    (propose : Cert → Cert) (candidates : Bool → Word → List Tm)
    (check accepts : Cert → Bool) (fallback : Cert × Bool) : Cert × Bool := Id.run do
  for (choice, (kL, kR)) in tries do
    let cuts : List Cut := choice.zipIdx.map fun ((pL, pR), i) =>
      { pcL := pL, pcR := pR, kL := kL, kR := kR, mem := i + 1 }
    let proposed := propose { base with cuts := cuts }
    let withFacts := { proposed with cuts := proposed.cuts.map fun cut =>
      { cut with uniL := candidates false cut.pcL, uniR := candidates true cut.pcR } }
    if check withFacts then
      let smaller := dropUnis check withFacts
      if accepts smaller then return (smaller, true)
      if accepts withFacts then return (withFacts, true)
  return fallback

end NoCompiler.Rel.Gen
