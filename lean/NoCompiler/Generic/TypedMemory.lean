import NoCompiler.Typed.Lang

namespace NoCompiler.Generic.Typed
open NoCompiler.Typed

/-- Stack values indexed by the target frame policy's offset type. -/
abbrev Slots (Offset : Type) := List (Offset × IExpr)

namespace Slots

/-- Keep exactly the slots disjoint from the half-open write interval. -/
def keep (slots : Slots Int) (slotBytes : Nat) (lo hi : Int) : Slots Int :=
  slots.filter fun p => decide (p.1 + slotBytes ≤ lo) || decide (hi ≤ p.1)

/-- Membership in the surviving table is exactly membership with byte-range separation. -/
theorem mem_keep {slots : Slots Int} {slotBytes : Nat} {lo hi : Int} {slot : Int × IExpr} :
    slot ∈ keep slots slotBytes lo hi ↔
      slot ∈ slots ∧ (slot.1 + slotBytes ≤ lo ∨ hi ≤ slot.1) := by
  simp [keep]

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

/-- The common byte-capability range check. The caller chooses the capability and supplies
    its guard or write-mode check, retaining its own entitlement solver and ordering. -/
def byteAccessCheck (entails : Constr → Bool) (enabled : Bool) (cap : BytesCap)
    (address length : IExpr) : Bool :=
  enabled && entails (.le cap.base address) &&
    entails (.le (address.add length) (cap.base.add cap.len))

/-- Extract the policy check and the two entailments from an accepted byte access. -/
theorem byteAccessCheck_spec {entails : Constr → Bool} {enabled : Bool}
    {cap : BytesCap} {address length : IExpr} :
    byteAccessCheck entails enabled cap address length = true ↔
      (enabled = true ∧ entails (.le cap.base address) = true) ∧
        entails (.le (address.add length) (cap.base.add cap.len)) = true := by
  simp only [byteAccessCheck, Bool.and_eq_true]

end NoCompiler.Generic.Typed
