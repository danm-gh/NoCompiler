import NoCompiler.Tactic.Safe
import NoCompiler.Rel.Checker.Soundness
import NoCompiler.Rel.Checker.Split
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

Kernel-only by default in Lean; `set_option nocompiler.native true` (what the CLI writes unless
`--kernel-only`) checks the whole check by one guarded `native_decide` (NativeGuard.lean).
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

register_option nocompiler.split : Bool := {
  defValue := false
  descr := "nocompiler_kernel: check `checkV`/`checkVH` part by part (segments, left paths, right \
    paths, compared registers, `eqUnder` at its `ite`; Rel/Checker/Split.lean) instead of as one \
    kernel check, for checks too large for one"
}

unsafe def evalBoolImpl (e : Expr) : MetaM Bool := evalExpr Bool (mkConst ``Bool) e
/-- Evaluate a closed `Bool` (compiled code; only to plan the parts, each still checked). -/
@[implemented_by evalBoolImpl] opaque evalBool (e : Expr) : MetaM Bool

unsafe def evalNatImpl (e : Expr) : MetaM Nat := evalExpr Nat (mkConst ``Nat) e
/-- Evaluate a closed `Nat` (as `evalBool`). -/
@[implemented_by evalNatImpl] opaque evalNat (e : Expr) : MetaM Nat

/-- `thm` applied with metavariables, its conclusion unified with `ty` (the explicit numeral
    arguments `nums` set first): the proof and its open hypotheses. -/
def applyLemma (thm : Name) (ty : Expr) (nums : List (Nat × Nat) := []) :
    MetaM (Expr × Array MVarId) := do
  let c ← mkConstWithFreshMVarLevels thm
  let (ms, _, concl) ← forallMetaTelescopeReducing (← inferType c)
  for (i, v) in nums do ms[i]!.mvarId!.assign (mkNatLit v)
  unless ← isDefEq concl ty do throwError "nocompiler_kernel: {thm} does not apply{indentExpr ty}"
  let mut open_ := #[]
  for m in ms do
    unless ← m.mvarId!.isAssigned do open_ := open_.push m.mvarId!
  return (mkAppN c ms, open_)

/-- Position of the binder named `n` in `thm`'s statement. -/
def argIdx (thm : Name) (n : Name) : MetaM Nat := do
  let info ← getConstInfo thm
  forallTelescopeReducing info.type fun xs _ => do
    for i in [0:xs.size] do
      if (← xs[i]!.fvarId!.getUserName) == n then return i
    throwError "nocompiler_kernel: {thm} has no argument {n}"

/-- `∀ i < n, p i` from a proof of each `p k` (`forall_lt_succ`). -/
partial def proveForallLt (p : Expr) (n : Nat) (pt : Expr → TacticM Expr) : TacticM Expr := do
  if n == 0 then return mkApp (mkConst ``NoCompiler.Rel.forall_lt_zero) p
  let h0 ← pt (← instantiateMVars (mkApp p (mkNatLit 0)).headBeta)
  let p' ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    mkLambdaFVars #[i] (mkApp p (← mkAppM ``HAdd.hAdd #[i, mkNatLit 1])).headBeta
  let h ← proveForallLt p' (n - 1) pt
  return mkApp4 (mkConst ``NoCompiler.Rel.forall_lt_succ) p (mkNatLit (n - 1)) h0 h

/-- The predicate `fun i => body` of a hypothesis `∀ i, i < n → body`. -/
def ltPred (ty : Expr) : MetaM Expr := do
  let .forallE nm d b bi := ty | throwError "nocompiler_kernel: expected ∀ i < n{indentExpr ty}"
  let .forallE _ _ body _ := b | throwError "nocompiler_kernel: expected ∀ i < n{indentExpr ty}"
  -- `body` lives under both binders; the `i < n` one is unused in it
  return .lam nm d (body.lowerLooseBVars 1 1) bi

mutual
/-- Prove the closed `b = true` part by part (see `nocompiler.split`); one kernel check for
    anything not split. -/
partial def proveSplit (ty : Expr) : TacticM Expr := do
  let ty ← instantiateMVars ty
  let some (_, lhs, rhs) := ty.eq? | part #[] ty
  -- only `b = true` is split; side facts (`σ.pc = none`, `… = some c`, lengths) are one check
  unless rhs.isConstOf ``Bool.true do return ← part #[] ty
  let lhs := lhs.headBeta
  let ty ← mkEq lhs (mkConst ``Bool.true)
  if ty.hasFVar || ty.hasMVar then return ← part #[] ty
  match lhs.getAppFn.constName? with
  | some ``NoCompiler.Rel.checkVH => hyps ``NoCompiler.Rel.checkVH_of_parts ty
  | some ``NoCompiler.Rel.checkV => hyps ``NoCompiler.Rel.checkV_of_parts ty
  | some ``NoCompiler.Rel.checkWith => hyps ``NoCompiler.Rel.checkWith_of_parts ty
  | some ``NoCompiler.Rel.Gen.checkSegWith => byPosition ``NoCompiler.Rel.Gen.checkSegWith_of_parts ty
  | some ``NoCompiler.Rel.Gen.segRight => byPosition ``NoCompiler.Rel.Gen.segRight_of_parts ty
  | some ``NoCompiler.Rel.Gen.checkPairUsing =>
    let args := lhs.getAppArgs
    -- `checkPairUsing I dec checks X cr σL σR P`: two returns under the default checks
    let σL := args[args.size - 3]!
    let σR := args[args.size - 2]!
    let ret ← try evalBool (← mkAppM ``and #[← mkAppM ``Option.isNone #[← mkAppM ``NoCompiler.Rel.Side.pc #[σL]],
      ← mkAppM ``Option.isNone #[← mkAppM ``NoCompiler.Rel.Side.pc #[σR]]]) catch _ => pure false
    if ret then
      try byPosition ``NoCompiler.Rel.Gen.checkPair_final_of_parts ty catch _ => part #[] ty
    else part #[] ty
  | some ``NoCompiler.Rel.eqUnder =>
    let args := lhs.getAppArgs
    -- `eqUnder dec n P a b`
    if args.size != 5 then return ← part #[] ty
    let (dec, P, a, b) := (args[0]!, args[2]!, args[3]!, args[4]!)
    let direct ← try evalBool (mkApp4 (mkConst ``NoCompiler.Rel.eqUnderDirect) dec P a b)
      catch _ => pure true
    if direct then return ← part #[] ty
    let cond := mkApp4 (mkConst ``NoCompiler.Rel.eqUnderCond) dec P a b
    let some_ ← try evalBool (← mkAppM ``Option.isSome #[cond]) catch _ => pure false
    unless some_ do return ← part #[] ty
    let c ← mkAppM ``Option.getD #[cond, mkApp (mkConst ``NoCompiler.Rel.Tm.lit) (← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 0])]
    let cm ← mkFreshExprMVar (mkConst ``NoCompiler.Rel.Tm)
    cm.mvarId!.assign c
    let (pf, gs) ← applyLemma ``NoCompiler.Rel.eqUnder_of_ite ty
    -- `c` is the lemma's only term argument left open by unification
    for g in gs do
      if (← instantiateMVars (← g.getType)) == mkConst ``NoCompiler.Rel.Tm then g.assign c
    closeAll gs
    instantiateMVars pf
  | _ => part #[] ty

/-- Apply `thm` and prove its hypotheses. -/
partial def hyps (thm : Name) (ty : Expr) : TacticM Expr := do
  let (pf, gs) ← applyLemma thm ty
  closeAll gs
  instantiateMVars pf

/-- Apply a `*_of_parts` lemma whose explicit `n` is a length: evaluate it, then the parts. -/
partial def byPosition (thm : Name) (ty : Expr) : TacticM Expr := do
  let i ← argIdx thm `n
  let c ← mkConstWithFreshMVarLevels thm
  let (ms, _, concl) ← forallMetaTelescopeReducing (← inferType c)
  unless ← isDefEq concl ty do throwError "nocompiler_kernel: {thm} does not apply{indentExpr ty}"
  -- the length: the left side of the hypothesis `… .length = n`
  let mut len : Option Nat := none
  for m in ms do
    let t ← instantiateMVars (← inferType m)
    if let some (_, l, r) := t.eq? then
      if r == ms[i]! && len.isNone then
        len ← some <$> evalNat l
  let some n := len | throwError "nocompiler_kernel: {thm}: no length"
  ms[i]!.mvarId!.assign (mkNatLit n)
  let mut gs := #[]
  for m in ms do
    unless ← m.mvarId!.isAssigned do gs := gs.push m.mvarId!
  closeAll gs
  instantiateMVars (mkAppN c ms)

/-- Close each goal: `∀ i < n, …` part by position, a `b = true` by `proveSplit`. -/
partial def closeAll (gs : Array MVarId) : TacticM Unit := do
  for g in gs do
    if ← g.isAssigned then continue
    let t ← instantiateMVars (← g.getType)
    match t with
    | .forallE _ (.const ``Nat []) (.forallE _ lt _ _) _ =>
      let n ← match lt.getAppArgs.back? with
        | some e => evalNat (← instantiateMVars e)
        | none => throwError "nocompiler_kernel: expected ∀ i < n{indentExpr t}"
      g.assign (← proveForallLt (← ltPred t) n proveSplit)
    | _ => g.assign (← proveSplit t)
end

/-- Close a closed goal `b = true` by one kernel check (or `native_decide` under
    `nocompiler.native`); with `nocompiler.split`, a `checkV`/`checkVH` check part by part
    (Rel/Checker/Split.lean). -/
elab "nocompiler_kernel" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if nocompiler.split.get (← getOptions) && !nocompiler.native.get (← getOptions) then
      g.assign (← proveSplit ty)
    else
      g.assign (← part #[] ty)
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
