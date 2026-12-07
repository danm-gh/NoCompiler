import NoCompiler.Tactic.Safe
import NoCompiler.ISA.AArch64.Typed.Assuming

/-!
# `nocompiler_safe` on AArch64

`nocompiler_safe f [assuming qs]` for an AArch64 record `f : A64.Fn` (`nocompiler typed
--target aarch64 --lean`'s, or by hand), as on RV64 (`NoCompiler.Tactic.Safe`): the goal is one
of

* `A64.Meets c [(f.entry, 4 * f.size)] f.entry T f.sig` (a leaf; `Fn.check_sound`),
* `A64.MeetsF …` (= `ISA.AArch64.Typed.MeetsTotal`, a leaf; `Fn.check_soundF`),
* `A64.MeetsFP …` (= `MeetsPartial`, a leaf; `Fn.check_soundP0`),
* `A64.MeetsF c D …` / `A64.MeetsFP c D …` with callees (`Fn.check_soundIn` / `Fn.check_soundP`;
  the domain and the callees are left as goals `dom`, `callees`).

`f.check c = true` is proved by `nocompiler_check`: one kernel check for the structure and the
entry edge and one per point (`A64.Fn.check_of_parts_n`). With `assuming qs` the queries are lemmas
of the function (`A64.Fn.assuming`) and are left as goals `residual_i` (after `omega`, unless
`nocompiler.autoResidual` is false).
-/
namespace NoCompiler.Tactic

open Lean

macro_rules
  | `(tactic| nocompiler_safe $f) => do
    let dom := mkIdent `dom; let callees := mkIdent `callees
    `(tactic| (
      first
        | nocompiler_goal NoCompiler.A64.Meets
          refine NoCompiler.A64.Fn.check_sound $f _ _ ?chk (by rfl) (by decide)
        | nocompiler_goal NoCompiler.A64.MeetsF
          first
            | refine NoCompiler.A64.Fn.check_soundF $f _ _ ?chk (by rfl) (by decide)
            | refine NoCompiler.A64.Fn.check_soundIn $f _ _ (by decide) ?$dom ?$callees ?chk
        | nocompiler_goal NoCompiler.A64.MeetsFP
          first
            | refine NoCompiler.A64.Fn.check_soundP0 $f _ _ ?chk (by rfl)
            | refine NoCompiler.A64.Fn.check_soundP $f _ _ ?$dom ?$callees ?chk
      nocompiler_check))
  | `(tactic| nocompiler_safe $f assuming $qs) => do
    let dom := mkIdent `dom; let callees := mkIdent `callees
    `(tactic| (
      first
        | nocompiler_goal NoCompiler.A64.Meets
          refine NoCompiler.A64.Fn.check_sound_assuming $f _ _ $qs ?chk ?obl (by rfl) (by decide)
        | nocompiler_goal NoCompiler.A64.MeetsF
          first
            | refine NoCompiler.A64.Fn.check_soundF_assuming $f _ _ $qs ?chk ?obl (by rfl) (by decide)
            | refine NoCompiler.A64.Fn.check_soundIn_assuming $f _ _ $qs ?chk ?obl (by decide) ?$dom ?$callees
        | nocompiler_goal NoCompiler.A64.MeetsFP
          first
            | refine NoCompiler.A64.Fn.check_soundP0_assuming $f _ _ $qs ?chk ?obl (by rfl)
            | refine NoCompiler.A64.Fn.check_soundP_assuming $f _ _ $qs ?chk ?obl ?$dom ?$callees
      nocompiler_check
      nocompiler_obligations))
  | `(tactic| nocompiler_safe $f assuming $qs using $h) => do
    let dom := mkIdent `dom; let callees := mkIdent `callees
    `(tactic| (
      first
        | nocompiler_goal NoCompiler.A64.Meets
          refine NoCompiler.A64.Fn.check_sound_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h (by rfl) (by decide)
        | nocompiler_goal NoCompiler.A64.MeetsF
          first
            | refine NoCompiler.A64.Fn.check_soundF_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h (by rfl) (by decide)
            | refine NoCompiler.A64.Fn.check_soundIn_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h (by decide) ?$dom ?$callees
        | nocompiler_goal NoCompiler.A64.MeetsFP
          first
            | refine NoCompiler.A64.Fn.check_soundP0_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h (by rfl)
            | refine NoCompiler.A64.Fn.check_soundP_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h ?$dom ?$callees
      nocompiler_check))

end NoCompiler.Tactic
