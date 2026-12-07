import NoCompiler.Tactic.Safe
import NoCompiler.Rel.Checker.Soundness
import NoCompiler.Rel.Symbolic.HandGoal

/-!
# `nocompiler_equiv`: the RV64 relational checker as a tactic

`nocompiler_equiv X` closes `Rel.PartialEquiv cL DL eL cR DR eR (fun s => X.Pre s ∧ X.Uni …) X.obs`
for a relational certificate `X : Rel.Cert` (untrusted: `nocompiler-rel infer`'s, with its table
of refutation certificates), by `Rel.checkV_soundU`: the path check is one kernel check, and each
table entry (`TableOk`) its own (as `relcheck.py --prove` writes them).

`nocompiler_equiv X assuming hs` takes goals the path checker cannot decide (`hs : HandRefs`,
literal lists that no environment satisfies: `prove`'s hand goals) by `Rel.checkVH_soundU`: each
is left as a goal `residual_i` (`HandGoal`, in the order of `hs`), after trying `goal_unfold;
bv_omega` (kernel-only; `bv_decide` is native and is left to the user).

For total equivalence of two typed functions, combine with `nocompiler_check` on each side
(`Rel.equiv_of_typed`; see examples/lean).

Kernel-only by default; `set_option nocompiler.native true` checks each part by `native_decide`.
-/
namespace NoCompiler.Tactic

open Lean Meta Elab Tactic
open NoCompiler.Rel

/-- Close `TableOk tbl` (`tbl` a list literal) by one kernel check per entry. -/
partial def proveTableOk (ty : Expr) : TacticM Expr := do
  let ty ← whnfD ty
  match ty with
  | .const ``True _ => return mkConst ``True.intro
  | _ =>
    let_expr And a b := ty | throwError "nocompiler: unexpected table obligation{indentExpr ty}"
    return mkApp4 (mkConst ``And.intro) a b (← part #[] a) (← proveTableOk b)

/-- Close a goal `TableOk tbl` entry by entry. -/
elab "nocompiler_table" : tactic => do
  let g ← getMainGoal
  g.withContext do
    g.assign (← proveTableOk (← instantiateMVars (← g.getType)))
    replaceMainGoal []

/-- Close a closed goal `b = true` by one kernel check (or `native_decide` under
    `nocompiler.native`). -/
elab "nocompiler_kernel" : tactic => do
  let g ← getMainGoal
  g.withContext do
    g.assign (← part #[] (← instantiateMVars (← g.getType)))
    replaceMainGoal []

/-- Split `HandOk hs` into one goal `residual_i : HandGoal e` per literal list, each after
    `goal_unfold; bv_omega` was tried. -/
elab "nocompiler_hand_goals" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let_expr HandOk hs := ty | throwError "nocompiler_hand_goals: expected `HandOk hs`"
  let elemTy ← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Tm, mkConst ``Bool]]
  let rest ← splitResiduals g hs elemTy (mkApp (mkConst ``HandGoal)) ``HandOk.cons ``HandOk.nil do
    if nocompiler.autoResidual.get (← getOptions) then
      evalTactic (← `(tactic| try (goal_unfold; bv_omega)))
  replaceMainGoal rest

/-- `nocompiler_equiv X`: the goal `PartialEquiv …` of the relational certificate `X` (see the
    module doc). -/
syntax (name := nocompilerEquiv) "nocompiler_equiv " term (" assuming " term)? : tactic

macro_rules
  | `(tactic| nocompiler_equiv $X) => `(tactic| (
      nocompiler_goal NoCompiler.Rel.PartialEquiv
      refine NoCompiler.Rel.checkV_soundU (X := $X) ?chk ?tab
      nocompiler_kernel
      nocompiler_table))
  | `(tactic| nocompiler_equiv $X assuming $hs) => `(tactic| (
      nocompiler_goal NoCompiler.Rel.PartialEquiv
      refine NoCompiler.Rel.checkVH_soundU (X := $X) (hs := $hs) ?chk ?tab ?hand
      nocompiler_kernel
      nocompiler_table
      nocompiler_hand_goals))

end NoCompiler.Tactic
