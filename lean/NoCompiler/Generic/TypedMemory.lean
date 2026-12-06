import NoCompiler.Typed.Lang

namespace NoCompiler.Generic.Typed
open NoCompiler.Typed

/-- Stack values indexed by the target frame policy's offset type. -/
abbrev Slots (Offset : Type) := List (Offset × IExpr)

namespace Slots

/-- Keep exactly the slots disjoint from the half-open write interval. -/
def keep (slots : Slots Int) (slotBytes : Nat) (lo hi : Int) : Slots Int :=
  slots.filter fun p => decide (p.1 + slotBytes ≤ lo) || decide (hi ≤ p.1)

/-- Record a full-width store of a known value and forget overlapping slots.
    An unknown offset invalidates the entire slot table. -/
def after (slots : Slots Int) (slotBytes : Nat) (offset : Option Int)
    (bytes : Nat) (value : Option IExpr) : Slots Int :=
  match offset with
  | none => []
  | some address =>
    let kept := keep slots slotBytes address (address + bytes)
    match value with
    | some v => if bytes = slotBytes then (address, v) :: kept else kept
    | none => kept

end Slots

end NoCompiler.Generic.Typed
