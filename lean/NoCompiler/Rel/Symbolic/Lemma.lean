import NoCompiler.Rel.Symbolic.Exec

/-
Nonlinear lemmas the relational checker may use (docs/implementation/relational-checker.md,
"Nonlinear lemma hints").

The arithmetic decision is linear: a product of two unknown words is an atom it knows nearly
nothing about. A certificate may name a lemma and its terms (a hint, `Cert.lemmas`); the checker
proves the lemma's premises with its own decision under the path, then adds the conclusions as
facts (Rel/Symbolic/LemmaSound.lean). Each lemma is proved once, for all instantiations.

All comparisons are unsigned. The products cannot overflow: two premises bound the factors by
constants whose product is below `2^64`, checked when the lemma is instantiated.
-/
namespace NoCompiler.Rel

/-- The lemmas. -/
inductive NLemma
  /-- `a ≤ b`, `c ≤ d` ⊢ `a·c ≤ b·d` (monotonicity). Terms `a b c d B D`, `b ≤ B`, `d ≤ D`. -/
  | mulLe
  /-- `a < b`, `c < d` ⊢ `a·d + c < b·d`, and the sum does not wrap (a row-major index is in
      bounds). Terms `a b c d B D`, `b ≤ B`, `d ≤ D`. -/
  | rowMajor
  /-- `a ≤ A`, `b ≤ B` ⊢ `a·b ≤ A·B` (a product bound). Terms `a b A B`. -/
  | mulBound
  deriving DecidableEq, Repr

/-- A hint: a lemma and its terms. -/
structure Hint where
  lem : NLemma
  args : List Tm
  deriving Repr

namespace NLemma

def leT (a b : Tm) : Tm := .br .bgeu b a
def ltT (a b : Tm) : Tm := .br .bltu a b
def mulT (a b : Tm) : Tm := .rop .mul a b
def addT (a b : Tm) : Tm := .rop .add a b

/-- The two constant bounds, if their product is below `2^64`. -/
def bounds : Tm → Tm → Option (Word × Word)
  | .lit x, .lit y => if x.toNat * y.toNat < 2 ^ 64 then some (x, y) else none
  | _, _ => none

/-- The premises and the conclusions of a lemma at the given terms; `none` if the terms do not
    fit (wrong number, bounds not constants or their product overflows). -/
def inst : NLemma → List Tm → Option (List Tm × List Tm)
  | .mulLe, [a, b, c, d, B, D] =>
    (bounds B D).map fun _ =>
      ([leT a b, leT c d, leT b B, leT d D], [leT (mulT a c) (mulT b d)])
  | .rowMajor, [a, b, c, d, B, D] =>
    (bounds B D).map fun _ =>
      ([ltT a b, ltT c d, leT b B, leT d D],
       [ltT (addT (mulT a d) c) (mulT b d), leT (mulT a d) (addT (mulT a d) c)])
  | .mulBound, [a, b, A, B] =>
    (bounds A B).map fun (x, y) => ([leT a A, leT b B], [leT (mulT a b) (.lit (x * y))])
  | _, _ => none

end NLemma

def Hint.inst (h : Hint) : Option (List Tm × List Tm) := h.lem.inst h.args

/-- The products of two non-constants in a term. -/
def mulAtoms : Tm → List Tm
  | .rop .mul a b =>
    (match a, b with | .lit _, _ | _, .lit _ => [] | _, _ => [.rop .mul a b]) ++
      mulAtoms a ++ mulAtoms b
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => mulAtoms a ++ mulAtoms b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => mulAtoms a
  | .ite c a b => mulAtoms c ++ mulAtoms a ++ mulAtoms b
  | .st _ m a v => mulAtoms m ++ mulAtoms a ++ mulAtoms v
  | .uf _ a b c => mulAtoms a ++ mulAtoms b ++ mulAtoms c
  | _ => []

/-- A hint can matter for `c` under `P`: a product its conclusions speak of occurs there (else
    the conclusions constrain only atoms nothing else mentions). Only a filter: which hints are
    tried does not affect soundness. -/
def Hint.relevant (P : Path) (c : Tm) (h : Hint) : Bool :=
  match h.inst with
  | some (_, cs) =>
    let here := (c :: P.map (·.1)).flatMap mulAtoms
    (cs.flatMap fun q => mulAtoms (norm q)).any (here.contains ·)
  | none => false

/-- The conclusions, as literals, of the hints whose premises `dec` proves under `P`. -/
def lemmaFacts (ls : List Hint) (dec : Path → Tm → Option Bool) (P : Path) : Path :=
  ls.flatMap fun h =>
    match h.inst with
    | some (ps, cs) =>
      if ps.all (fun p => dec P (norm p) == some true) then cs.map fun c => litOf (norm c) else []
    | none => []

/-- `dec`, and when it leaves a condition open, `dec` again with the hints' conclusions. -/
def decLem (ls : List Hint) (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  match dec P c with
  | some b => some b
  | none =>
    match ls with
    | [] => none
    | _ =>
      match lemmaFacts (ls.filter (Hint.relevant P c)) dec P with
      | [] => none
      | F => dec (P ++ F) c

end NoCompiler.Rel
