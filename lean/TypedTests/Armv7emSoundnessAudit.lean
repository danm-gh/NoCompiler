import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness
import NoCompiler.ISA.Armv7EM.Rel.Main
import NoCompiler.ISA.Armv7EM.CallProof
import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.Rel.Checker.Soundness

/-!
The ARMv7E-M (Thumb-2) soundness theorems, and the shared relational checker they are built on,
depend on no axiom beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`):
no `sorryAx`, no `Lean.ofReduceBool` (`native_decide`), no project axiom. The RV64 and AArch64
relational theorems are listed too: they share `Rel.Gen` with the Thumb-2 one.
-/

/-- info: 'NoCompiler.Armv7em.Fn.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Fn.check_sound

/-- info: 'NoCompiler.Armv7em.Fn.check_sound_hw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Fn.check_sound_hw

/-- info: 'NoCompiler.Armv7em.Prog.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Prog.check_sound

/-- info: 'NoCompiler.Armv7em.checkedCallReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.checkedCallReturn

/-- info: 'NoCompiler.Armv7em.Rel.sym_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Rel.sym_sound

/-- info: 'NoCompiler.Armv7em.Rel.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Rel.check_sound

/-- info: 'NoCompiler.Armv7em.Rel.checkV_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Rel.checkV_sound

/-- info: 'NoCompiler.Armv7em.Rel.equiv_of_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Rel.equiv_of_exec

/-- info: 'NoCompiler.Armv7em.Rel.equiv_of_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Rel.equiv_of_meets

/-- info: 'NoCompiler.Armv7em.Fn.reach_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Fn.reach_inv

/-- info: 'NoCompiler.Armv7em.Rel.points_of_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Rel.points_of_typed

/-- info: 'NoCompiler.Armv7em.Rel.uniFrom_of_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Rel.uniFrom_of_typed

/-- info: 'NoCompiler.Armv7em.Rel.equiv_of_sigU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Rel.equiv_of_sigU

/-- info: 'NoCompiler.Armv7em.Prog.closed_frameTable_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Prog.closed_frameTable_sound

/-- info: 'NoCompiler.Armv7em.checkedStackStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.checkedStackStep

/-- info: 'NoCompiler.Armv7em.reach_linked_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.reach_linked_points

/-- info: 'NoCompiler.Armv7em.reach_closed_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.reach_closed_program

/-- info: 'NoCompiler.Armv7em.Rel.points_of_closed_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Rel.points_of_closed_program

/-- info: 'NoCompiler.Armv7em.Rel.uniFrom_of_closed_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Armv7em.Rel.uniFrom_of_closed_program

/-- info: 'NoCompiler.Rel.Gen.checkWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Rel.Gen.checkWith_sound

/-- info: 'NoCompiler.Rel.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.Rel.check_sound

/-- info: 'NoCompiler.A64.Rel.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoCompiler.A64.Rel.check_sound
