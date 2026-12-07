import NoCompiler.Tactic.Safe
import NoCompiler.Tactic.Equiv
import NoCompiler.ISA.Armv7EM.Rel.Hand
import NoCompiler.ISA.Armv7EM.Typed.Assuming

/-!
# `nocompiler_safe`, `nocompiler_equiv` on ARMv7E-M (Thumb-2)

`nocompiler_safe f [assuming qs]` for a Thumb-2 record `f : Armv7em.Fn` (`nocompiler safe check
--export-lean`'s, or by hand), as on RV64 (`NoCompiler.Tactic.Safe`): the goal is one of

* `Armv7em.Meets prof c [(f.entry, f.byteSize)] f.entry T f.sig` (a leaf; `Fn.check_sound`),
* `Armv7em.MeetsF …` (= `ISA.Armv7EM.Typed.MeetsTotal`, a leaf; `Fn.check_soundF`),
* `Armv7em.MeetsF prof c D …` with callees (`Fn.check_soundIn`; the domain and the callees are
  left as goals `dom`, `callees`).

`f.check prof c = true` is proved by `nocompiler_check`: one kernel check for the structure and the
entry and one per instruction (`Armv7em.Fn.check_of_parts_n`). With `assuming qs` the queries are
facts of every point (`Armv7em.Fn.assuming`, `Lemma.fact`, used by `byImp`) and are left as goals
`residual_i` (after `omega`, unless `nocompiler.autoResidual` is false). `assuming qs using h`
takes a proof `h : Query.AllValid qs` proved beforehand (with `nocompiler_obligations`) instead,
so the kernel checks every point with the closed proof (examples/lean `ThumbSafe`).

`nocompiler_equiv X [assuming hs]` closes
`Armv7em.Rel.PartialEquiv prof cL DL eL cR DR eR (Pre prof X) (obsOf X)` from a relational
certificate `X`, as on RV64 (`Tactic/Equiv.lean`): `Armv7em.Rel.checkV_sound`, or
`Armv7em.Rel.checkVH_sound` with the hand goals `hs` left as `residual_i`.
-/
namespace NoCompiler.Tactic

open Lean

macro_rules
  | `(tactic| nocompiler_safe $f) => do
    let dom := mkIdent `dom; let callees := mkIdent `callees
    `(tactic| (
      first
        | nocompiler_goal NoCompiler.Armv7em.Meets
          refine NoCompiler.Armv7em.Fn.check_sound $f _ _ ?chk (by rfl)
        | nocompiler_goal NoCompiler.Armv7em.MeetsF
          first
            | refine NoCompiler.Armv7em.Fn.check_soundF $f _ _ ?chk (by rfl)
            | refine NoCompiler.Armv7em.Fn.check_soundIn $f _ _ ?$dom ?$callees ?chk
      nocompiler_check))
  | `(tactic| nocompiler_safe $f assuming $qs) => do
    let dom := mkIdent `dom; let callees := mkIdent `callees
    `(tactic| (
      first
        | nocompiler_goal NoCompiler.Armv7em.Meets
          refine NoCompiler.Armv7em.Fn.check_sound_assuming $f _ _ $qs ?chk ?obl (by rfl)
        | nocompiler_goal NoCompiler.Armv7em.MeetsF
          first
            | refine NoCompiler.Armv7em.Fn.check_soundF_assuming $f _ _ $qs ?chk ?obl (by rfl)
            | refine NoCompiler.Armv7em.Fn.check_soundIn_assuming $f _ _ $qs ?chk ?obl ?$dom ?$callees
      nocompiler_check
      nocompiler_obligations))
  | `(tactic| nocompiler_safe $f assuming $qs using $h) => do
    let dom := mkIdent `dom; let callees := mkIdent `callees
    `(tactic| (
      first
        | nocompiler_goal NoCompiler.Armv7em.Meets
          refine NoCompiler.Armv7em.Fn.check_sound_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h (by rfl)
        | nocompiler_goal NoCompiler.Armv7em.MeetsF
          first
            | refine NoCompiler.Armv7em.Fn.check_soundF_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h (by rfl)
            | refine NoCompiler.Armv7em.Fn.check_soundIn_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h ?$dom ?$callees
      nocompiler_check))

macro_rules
  | `(tactic| nocompiler_equiv $X) => `(tactic| (
      nocompiler_goal NoCompiler.Armv7em.Rel.PartialEquiv
      refine NoCompiler.Armv7em.Rel.checkV_sound (X := $X) ?chk ?tab
      nocompiler_kernel
      nocompiler_table))
  | `(tactic| nocompiler_equiv $X assuming $hs) => `(tactic| (
      nocompiler_goal NoCompiler.Armv7em.Rel.PartialEquiv
      refine NoCompiler.Armv7em.Rel.checkVH_sound (X := $X) (hs := $hs) ?chk ?tab ?hand
      nocompiler_kernel
      nocompiler_table
      nocompiler_hand_goals))

end NoCompiler.Tactic
