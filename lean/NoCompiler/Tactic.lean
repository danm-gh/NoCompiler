import NoCompiler.Tactic.Safe
import NoCompiler.Tactic.Equiv
import NoCompiler.Tactic.Symbolic

/-!
# NoCompiler as a Lean library: tactics

* `nocompiler_safe f [assuming qs]`: typed safety (`Typed.Meets` / `MeetsP`) of an RV64 function
  record `f` (the certificate), point by point in the kernel (`Tactic/Safe.lean`).
* `nocompiler_check`: `Fn.check f c = true` the same way.
* `nocompiler_equiv X [assuming hs]`: `Rel.PartialEquiv` from a relational certificate `X`
  (`Tactic/Equiv.lean`).
* residual goals are named `residual_0`, `residual_1`, … (`Tactic/Symbolic.lean`).
* `set_option nocompiler.native true`: each part by `native_decide` instead of the kernel.
-/
