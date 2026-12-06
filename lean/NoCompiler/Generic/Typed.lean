import NoCompiler.Shared.BV

namespace NoCompiler.Generic.Typed
open NoCompiler.Typed NoCompiler.Shared

/-- Point register bindings use the target's register keys and architectural word width. -/
abbrev RegsHold {R : Type} {w : Nat} (bindings : List (R × IExpr))
    (read : R → BitVec w) (values : Val) : Prop :=
  ∀ p ∈ bindings, HasIntW w values (read p.1) p.2

/-- Point facts and register bindings are interpreted under the same valuation. -/
abbrev FactsHold (facts : List Constr) (values : Val) : Prop :=
  ∀ p ∈ facts, p.holds values

end NoCompiler.Generic.Typed
