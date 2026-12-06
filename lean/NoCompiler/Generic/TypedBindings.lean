import NoCompiler.Generic.Typed

/-!
Register bindings of the shared point type (`Generic.Typed.Ty.regs`): the checkers' write and
forget operations, and what `RegsHold` gives after them.
-/
namespace NoCompiler.Generic.Typed
open NoCompiler.Typed NoCompiler.Shared

/-- Bind register `r` to `e`, replacing its old binding (the checkers' register write). -/
def setBinding {R : Type} [BEq R] (regs : List (R × IExpr)) (r : R) (e : IExpr) : List (R × IExpr) :=
  (r, e) :: regs.filter (·.1 != r)

/-- Forget the binding of register `r`. -/
def dropBinding {R : Type} [BEq R] (regs : List (R × IExpr)) (r : R) : List (R × IExpr) :=
  regs.filter (·.1 != r)

/-- Forgetting a binding keeps the others when the other registers keep their values. -/
theorem RegsHold.drop {R : Type} [BEq R] [LawfulBEq R] {w : Nat} {regs : List (R × IExpr)}
    {read read' : R → BitVec w} {ι : Val} {r : R} (h : RegsHold regs read ι)
    (hother : ∀ x, x ≠ r → read' x = read x) : RegsHold (dropBinding regs r) read' ι := by
  intro p hp
  simp only [dropBinding, List.mem_filter, bne_iff_ne, ne_eq] at hp
  rw [hother _ hp.2]; exact h p hp.1

/-- A register write: the new binding from the written value, the others unchanged. -/
theorem RegsHold.set {R : Type} [BEq R] [LawfulBEq R] {w : Nat} {regs : List (R × IExpr)}
    {read read' : R → BitVec w} {ι : Val} {r : R} {e : IExpr} (h : RegsHold regs read ι)
    (hother : ∀ x, x ≠ r → read' x = read x) (he : HasIntW w ι (read' r) e) :
    RegsHold (setBinding regs r e) read' ι := by
  intro p hp
  simp only [setBinding, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact he
  · exact RegsHold.drop h hother p hp

end NoCompiler.Generic.Typed
