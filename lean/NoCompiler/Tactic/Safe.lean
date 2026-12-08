import Lean
import NoCompiler.Tactic.NativeGuard
import NoCompiler.Typed.Checker.Assuming
import NoCompiler.ISA.RV64.Typed.Guarantees

/-!
# `nocompiler_safe`: the RV64 typed checker as a tactic

`nocompiler_safe f` closes `Typed.Meets c D entry T σ` (= `ISA.RV64.Typed.MeetsTotal`) or
`Typed.MeetsP …` (= `MeetsPartial`) for a function record `f : Typed.Fn` (the untrusted
certificate: the per-point types, as `nocompiler typed --lean` writes them, with recorded
certificate tables if any), by `Fn.check_sound_leaf` / `Fn.check_soundP_leaf` (a leaf, on
`D = [(f.entry, 4 * f.size)]`) or `Fn.check_sound` / `Fn.check_soundP` (with callees: the domain
and the callees' judgments are left as goals).

The check is never one kernel reduction of the whole checker run: as in the CLI's certificate
(`certgen`), it is split into one auxiliary theorem for the structure and the entry edge and
one per program point (`f.instr c k = true`), each its own small kernel check (`Eq.refl true`,
reduced by the kernel only), assembled by `Fn.check_of_parts_n` and `rangeAll_join` without
re-evaluating any check. `set_option nocompiler.native true` checks the whole `Fn.check` with one
guarded `native_decide` instead (trusts the compiler: `Lean.ofReduceBool`; NativeGuard.lean).

`nocompiler_safe f assuming qs` takes residual obligations `qs : List Query` (entailments the
checker cannot decide; `Fn.check_sound_assuming`): the check runs with `qs` as lemmas of every
point, and each query is left as a goal `∀ ι, hyps → goal` in integer arithmetic (after trying
`omega`), to be closed by any Lean proof.
-/
namespace NoCompiler.Tactic

open Lean Meta Elab Tactic
open NoCompiler.Typed

register_option nocompiler.native : Bool := {
  defValue := false
  descr := "nocompiler tactics: check each part with `native_decide` (trusts the compiler) \
    instead of kernel reduction"
}

register_option nocompiler.autoResidual : Bool := {
  defValue := true
  descr := "nocompiler tactics: try `omega` (typed) / `goal_unfold; bv_omega` (relational) on each \
    residual goal; false leaves every residual goal to the user (normalized only)"
}

/-- Prove `lhs = rhs` (closed but for the local variables in `xs`, proofs the check never
    inspects) by kernel reduction alone: an auxiliary theorem `∀ xs, lhs = rhs` with value
    `fun xs => Eq.refl rhs`, checked by the kernel (`addDecl`), not by the elaborator. -/
def kernelRfl (xs : Array Expr) (ty : Expr) : MetaM Expr := do
  let some (_, _, rhs) := ty.eq? | throwError "nocompiler: not an equation{indentExpr ty}"
  let ty' ← mkForallFVars xs ty
  let val ← mkLambdaFVars xs (← mkEqRefl rhs)
  if ty'.hasMVar then throwError "nocompiler: the check contains metavariables{indentExpr ty}"
  let name ← try mkAuxLemma [] ty' val
    catch _ => throwError "nocompiler: the checker rejects{indentExpr ty}"
  return mkAppN (mkConst name) xs

/-- `native_decide` on a closed `b = true`, after the native guard (`NativeGuard.lean`: no
    non-core `@[implemented_by]`/`@[extern]` reachable from the goal). -/
def nativeRfl (xs : Array Expr) (ty : Expr) : TacticM Expr := do
  unless xs.isEmpty do
    throwError "nocompiler.native: not with residual obligations (the check mentions their proofs)"
  nativeGuard ty
  let g ← mkFreshExprMVar ty
  let gs ← Tactic.run g.mvarId! (evalTactic (← `(tactic| native_decide)))
  unless gs.isEmpty do throwError "nocompiler.native: native_decide left goals"
  instantiateMVars g

/-- One part: by the kernel, or `native_decide` under `nocompiler.native` (a part that mentions
    residual obligations' proofs `xs` cannot be compiled: the kernel checks it). -/
def part (xs : Array Expr) (ty : Expr) : TacticM Expr := do
  if nocompiler.native.get (← getOptions) && xs.isEmpty then nativeRfl xs ty else kernelRfl xs ty

/-- `nocompiler_decide`: close a closed decidable goal by `decide +kernel`, or under
    `nocompiler.native` by the guarded `native_decide` (the generators' one switch between the
    two proof modes, docs/trust.md). -/
elab "nocompiler_decide" : tactic => do
  if nocompiler.native.get (← getOptions) then
    let g ← getMainGoal
    g.withContext do
      let ty ← instantiateMVars (← g.getType)
      nativeGuard ty
      evalTactic (← `(tactic| native_decide))
  else
    evalTactic (← `(tactic| decide +kernel))

/-- `(List.range' start len).all p = true` from one part per point, joined as a balanced tree
    (`rangeAll_join`). -/
partial def joinPoints (p : Expr) (pt : Nat → TacticM Expr) (start len : Nat) : TacticM Expr := do
  if len == 1 then
    mkAppOptM ``rangeAll_single #[some p, some (mkNatLit start), some (← pt start)]
  else
    let m := len / 2
    let l ← joinPoints p pt start m
    let r ← joinPoints p pt (start + m) (len - m)
    mkAppOptM ``rangeAll_join #[some p, some (mkNatLit start), some (mkNatLit m),
      some (mkNatLit (len - m)), some l, some r]

/-- The checker a goal `… = true` runs, by its head: the parts theorem (`check_of_parts_n`), its
    arguments before the size, the size, and the point check. RV64 (`Typed.Fn.check f c`),
    AArch64 (`A64.Fn.check f c`) and ARMv7E-M (`Armv7em.Fn.check prof f c`); the ISA modules
    (`NoCompiler.Tactic.AArch64`, `.Armv7EM`) need not be imported by this one. -/
def checkShape (lhs : Expr) : MetaM (Name × Array Expr × Expr × Expr) := do
  let args := lhs.getAppArgs
  match lhs.getAppFn.constName?, args.size with
  | some ``Fn.check, 2 =>
    return (``Fn.check_of_parts_n, args, mkApp (mkConst ``Fn.size) args[0]!,
      mkApp2 (mkConst ``Fn.instr) args[0]! args[1]!)
  | some `NoCompiler.A64.Fn.check, 2 =>
    return (`NoCompiler.A64.Fn.check_of_parts_n, args,
      mkApp (mkConst `NoCompiler.A64.Fn.size) args[0]!,
      mkApp2 (mkConst `NoCompiler.A64.Fn.instr) args[0]! args[1]!)
  | some `NoCompiler.Armv7em.Fn.check, 3 =>
    return (`NoCompiler.Armv7em.Fn.check_of_parts_n, args,
      mkApp (mkConst `NoCompiler.Armv7em.Fn.size) args[1]!,
      mkApp3 (mkConst `NoCompiler.Armv7em.Fn.instrOk) args[0]! args[1]! args[2]!)
  | _, _ => throwError "nocompiler: expected `Fn.check … = true` (RV64, AArch64 or ARMv7E-M){indentExpr lhs}"

/-- Prove `Fn.check f c = true` (`f`, `c` closed but for the proofs `xs`) part by part. -/
def proveCheck (xs : Array Expr) (goalTy : Expr) : TacticM Expr := do
  let goalTy ← whnfR goalTy
  let some (_, lhs, _) := goalTy.eq? | throwError "nocompiler: expected `Fn.check f c = true`"
  -- native mode: the whole check is one compiled evaluation (no per-point parts to plan)
  if nocompiler.native.get (← getOptions) && xs.isEmpty then
    return ← nativeRfl xs goalTy
  let (thm, args, size, p) ← checkShape lhs
  let sizeE ← whnf (← reduce size)
  let some n ← (match sizeE.rawNatLit? with | some n => pure (some n) | none => (evalNat sizeE).run : MetaM (Option Nat)) | throwError "nocompiler: size not a literal{indentExpr sizeE}"
  let nE := mkNatLit n
  -- the hypotheses of `check_of_parts_n` at its arguments and `n`
  let thmTy ← instantiateForall (← inferType (mkConst thm)) (args.push nE)
  let .forallE _ hnTy (.forallE _ hsTy _ _) _ := thmTy
    | throwError "nocompiler: unexpected type of {thm}"
  let hn ← kernelRfl xs hnTy
  let hs ← part xs hsTy
  let hi ← if n == 0 then pure (mkApp (mkConst ``rangeAll_zero) p) else do
    let pt : Nat → TacticM Expr := fun k => do
      part xs (← mkEq (mkApp p (mkNatLit k)) (mkConst ``Bool.true))
    let all ← joinPoints p pt 0 n
    mkAppOptM ``rangeAll_of_range' #[some p, some nE, some all]
  return mkAppN (mkConst thm) (args ++ #[nE, hn, hs, hi])

/-- Close a goal `Fn.check f c = true`, possibly under `∀` over proofs (`Fn.check_sound_assuming`'s
    check), point by point. -/
elab "nocompiler_check" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let pf ← forallTelescope ty fun xs body => do
      mkLambdaFVars xs (← proveCheck xs body)
    g.assign pf
    replaceMainGoal []

/-- Unfold the definitions of checker data in the goal (constants of type `IExpr`, `Constr`,
    `Query`, `Var` or lists of them, such as `def m : IExpr := .var 2`), so the residual reads as
    arithmetic on `ι`. -/
elab "nocompiler_unfold_data" : tactic => do
  let g ← getMainGoal
  let env ← getEnv
  let isData (t : Expr) : Bool := match t with
    | .const t _ => t == ``IExpr || t == ``Constr || t == ``Query || t == ``Var
    | .app (.const ``List _) (.const t _) => t == ``Constr || t == ``Query || t == ``IExpr
    | _ => false
  let ok (n : Name) : Bool := match env.find? n with
    | some ci => ci.hasValue && !n.isInternal && isData ci.type
    | none => false
  let ns := (← instantiateMVars (← g.getType)).getUsedConstants.filter ok
  if ns.isEmpty then return
  let lemmas ← ns.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  evalTactic (← `(tactic| simp only [$lemmas,*]))

/-- Normalize one residual goal `Query.Valid q` to integer arithmetic. -/
macro "nocompiler_residual_norm" : tactic => `(tactic| (
  try nocompiler_unfold_data
  try simp only [Query.Valid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, implies_true, Constr.holds, Constr.eval, Constr.lt, Constr.imp, Constr.all,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, IExpr.eval_var, IExpr.eval_lit, IExpr.eval_add, IExpr.eval_sub,
    IExpr.eval_smul, IExpr.eval_mk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.one_mul, Int.add_zero, Int.zero_add, Int.neg_one_mul, Int.reducePow, Nat.reducePow]))

/-- The elements of a list literal (or a definition unfolding to one), each unfolded to head
    normal form (a residual named by a definition shows its literals). -/
partial def listItems (e : Expr) : MetaM (Array Expr) := do
  let e ← whnfD e
  match_expr e with
  | List.cons _ hd tl => return #[← whnfD hd] ++ (← listItems tl)
  | List.nil _ => return #[]
  | _ => throwError "nocompiler: the residuals are not a list literal{indentExpr e}"

/-- Close `g : P xs` (`xs` a list literal of `elemTy`) by one new goal `goalOf x` per element,
    named `residual_0`, `residual_1`, … by its position (stable: the names do not depend on which
    goals are closed), assembled by `cons : {x} {xs} → goalOf x → P xs → P (x :: xs)` and
    `nil : P []`. Each new goal gets `norm` (errors ignored); the goals left are returned. -/
def splitResiduals (g : MVarId) (xs elemTy : Expr) (goalOf : Expr → Expr) (cons nil : Name)
    (norm : TacticM Unit) : TacticM (List MVarId) := g.withContext do
  let saved ← getGoals
  let items ← listItems xs
  let mut ms : Array Expr := #[]
  for h : i in [0:items.size] do
    ms := ms.push (← mkFreshExprSyntheticOpaqueMVar (goalOf items[i])
      (tag := Name.mkSimple s!"residual_{i}"))
  let mut pf := mkConst nil
  let mut tl := mkApp (mkConst ``List.nil [0]) elemTy
  for i in (List.range items.size).reverse do
    pf := mkAppN (mkConst cons) #[items[i]!, tl, ms[i]!, pf]
    tl := mkAppN (mkConst ``List.cons [0]) #[elemTy, items[i]!, tl]
  g.assign pf
  let mut rest : List MVarId := []
  for m in ms do
    setGoals [m.mvarId!]
    try norm catch _ => pure ()
    rest := rest ++ (← getGoals)
  setGoals saved
  return rest

/-- Split `Query.AllValid qs` into one goal `residual_i` per query, normalized to integer
    arithmetic (`∀ ι : Var → Int, hyps → goal`); the ones `omega` proves are closed. -/
elab "nocompiler_obligations" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let_expr Query.AllValid qs := ty | throwError "nocompiler_obligations: expected `Query.AllValid qs`"
  let rest ← splitResiduals g qs (mkConst ``Query) (mkApp (mkConst ``Query.Valid))
    ``Query.allValid_cons ``Query.allValid_nil do
      evalTactic (← `(tactic| nocompiler_residual_norm))
      if nocompiler.autoResidual.get (← getOptions) then
        evalTactic (← `(tactic| try (intros; omega)))
  replaceMainGoal rest

/-- `nocompiler_goal C`: fail unless the goal (up to reducible unfolding, so `MeetsTotal` is
    `Meets`) is an application of the constant `C`. The `nocompiler_safe` macros dispatch on it
    before any `refine`, so a soundness theorem is never unified with another ISA's (or another
    meaning's) goal, which would unfold both definitions. -/
syntax (name := nocompilerGoal) "nocompiler_goal " ident : tactic

elab_rules : tactic
  | `(tactic| nocompiler_goal $c:ident) => do
    let t ← whnfR (← instantiateMVars (← getMainTarget))
    unless t.getAppFn.constName? == some c.getId.eraseMacroScopes do
      throwError "nocompiler: the goal is not `{c.getId.eraseMacroScopes} …`{indentExpr t}"

/-- `nocompiler_safe f`: the goal `Meets …`/`MeetsP …` of the function record `f` by the checker
    (see the module doc). -/
syntax (name := nocompilerSafe) "nocompiler_safe " term (" assuming " term (" using " term)?)? : tactic

macro_rules
  | `(tactic| nocompiler_safe $f) => do
    let dom := mkIdent `dom; let callees := mkIdent `callees
    `(tactic| (
      first
        | nocompiler_goal NoCompiler.Typed.Meets
          first
            | refine NoCompiler.Typed.Fn.check_sound_leaf $f _ _ ?chk (by rfl) (by decide)
            | refine NoCompiler.Typed.Fn.check_sound $f _ _ ?chk (by decide) ?$dom ?$callees
        | nocompiler_goal NoCompiler.Typed.MeetsP
          first
            | refine NoCompiler.Typed.Fn.check_soundP_leaf $f _ _ ?chk (by rfl)
            | refine NoCompiler.Typed.Fn.check_soundP $f _ _ ?chk ?$dom ?$callees
      nocompiler_check))
  | `(tactic| nocompiler_safe $f assuming $qs) => do
    let dom := mkIdent `dom; let callees := mkIdent `callees
    `(tactic| (
      first
        | nocompiler_goal NoCompiler.Typed.Meets
          first
            | refine NoCompiler.Typed.Fn.check_sound_leaf_assuming $f _ _ $qs ?chk ?obl (by rfl) (by decide)
            | refine NoCompiler.Typed.Fn.check_sound_assuming $f _ _ $qs ?chk ?obl (by decide) ?$dom ?$callees
        | nocompiler_goal NoCompiler.Typed.MeetsP
          first
            | refine NoCompiler.Typed.Fn.check_soundP_leaf_assuming $f _ _ $qs ?chk ?obl (by rfl)
            | refine NoCompiler.Typed.Fn.check_soundP_assuming $f _ _ $qs ?chk ?obl ?$dom ?$callees
      nocompiler_check
      nocompiler_obligations))
  | `(tactic| nocompiler_safe $f assuming $qs using $h) => do
    let dom := mkIdent `dom; let callees := mkIdent `callees
    `(tactic| (
      first
        | nocompiler_goal NoCompiler.Typed.Meets
          first
            | refine NoCompiler.Typed.Fn.check_sound_leaf_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h (by rfl) (by decide)
            | refine NoCompiler.Typed.Fn.check_sound_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h (by decide) ?$dom ?$callees
        | nocompiler_goal NoCompiler.Typed.MeetsP
          first
            | refine NoCompiler.Typed.Fn.check_soundP_leaf_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h (by rfl)
            | refine NoCompiler.Typed.Fn.check_soundP_assuming $f _ _ $qs (NoCompiler.Typed.Query.forall_of_valid $h ?chk) $h ?$dom ?$callees
      nocompiler_check))

end NoCompiler.Tactic
