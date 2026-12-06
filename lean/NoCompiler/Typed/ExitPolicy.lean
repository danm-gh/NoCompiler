/-!
# Exit policy: may a run end the process instead of returning?

A function's meaning says how a run of it ends. `ExitPolicy.returns`: it returns to its caller
(return address, callee-saved registers, the exit conditions). `ExitPolicy.mayExit`: it returns,
or it ended the process (an `exit` system call), after which nothing more is promised.

The policy has the same meaning on every ISA (`ISA.<X>.Typed.Ends`): `Ends pol` is "returned, or
`pol` allows exiting and the process exited". What the checkers establish today:

* RV64 and AArch64: `mayExit` (the checker accepts `exit`/`exit_group` and calls to functions
  that do not return; `Sig.spec`'s `onExit` is `True`, A64's `Spec.Done` has `∨ Exited`).
* ARMv7E-M: `returns` (bare metal: there is no process to end; `Spec.Done` requires a return),
  hence also `mayExit`.

So `mayExit` is the common statement on all three ISAs (`MeetsTotal.ends`), and Thumb also
gives `returns` (`MeetsTotal.returns`).
-/
namespace NoCompiler.Typed

/-- May a run end the process instead of returning? -/
inductive ExitPolicy where
  /-- Every run that stops has returned to the caller. -/
  | returns
  /-- A run may also stop by ending the process. -/
  | mayExit
  deriving DecidableEq, Repr

namespace ExitPolicy

/-- The policy allows a run to stop by ending the process. -/
def Allows : ExitPolicy → Prop
  | returns => False
  | mayExit => True

instance : DecidablePred Allows := fun p => by cases p <;> simp only [Allows] <;> infer_instance

/-- `p ≤ q`: whatever `p` allows, `q` allows (`returns ≤ mayExit`). -/
instance : LE ExitPolicy := ⟨fun p q => p.Allows → q.Allows⟩

@[simp] theorem allows_mayExit : mayExit.Allows := trivial
@[simp] theorem not_allows_returns : ¬ returns.Allows := id

theorem allows_iff {p : ExitPolicy} : p.Allows ↔ p = mayExit := by cases p <;> simp [Allows]

theorem returns_le (p : ExitPolicy) : returns ≤ p := False.elim
theorem le_mayExit (p : ExitPolicy) : p ≤ mayExit := fun _ => trivial
theorem le_refl (p : ExitPolicy) : p ≤ p := id

end ExitPolicy

end NoCompiler.Typed
