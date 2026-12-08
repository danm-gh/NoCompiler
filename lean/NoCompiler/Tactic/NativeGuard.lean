import Lean

/-!
# Guard for native evaluation

`native_decide` runs compiled code (trusts the compiler: `Lean.ofReduceBool`). That is the default
proof route of the checkers (docs/trust.md, "Proof modes"), on one condition: the compiled code is
the code of the definitions the kernel sees. `@[implemented_by g] f` and `@[extern] f` break that:
the compiled code runs `g` (or C), not `f`'s value. Lean core's uses are trusted with the
toolchain; anything else reachable from a natively evaluated check is refused.

`nativeOffenders env roots` walks the definitions reachable from `roots` (definition and opaque
values; theorems are erased in compiled code; core modules `Init`, `Std`, `Lean` are not entered)
and returns each reachable non-core constant with `@[implemented_by]` or `@[extern]`.
`#nocompiler_native_guard c₁ c₂ …` fails if any is found (the test suite runs it on every checker
the tools evaluate natively); the tactics run the same check on each goal before `native_decide`.
`@[csimp]` replacements are not followed: none exists outside core in this library.
-/
namespace NoCompiler.Tactic

open Lean Meta Elab

/-- A module of Lean core: `Init`, `Std` or `Lean`. -/
def coreModule (m : Name) : Bool :=
  m.getRoot == `Init || m.getRoot == `Std || m.getRoot == `Lean

/-- Whether constant `n` is defined in a core module. -/
def isCoreConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => coreModule (env.header.moduleNames[i.toNat]?.getD .anonymous)
  | none => false

/-- The non-core constants reachable from `roots` with `@[implemented_by]` or `@[extern]`. -/
def nativeOffenders (env : Environment) (roots : Array Name) : Array (Name × String) := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  let mut bad := #[]
  let mut fuel := 10000000
  while fuel > 0 do
    fuel := fuel - 1
    let some n := stack.back? | break
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if isCoreConst env n then continue
    if let some g := Compiler.getImplementedBy? env n then
      bad := bad.push (n, s!"@[implemented_by {g}]")
    if isExtern env n then
      bad := bad.push (n, "@[extern]")
    match env.find? n with
    | some (.defnInfo d) => stack := stack ++ d.value.getUsedConstants ++ d.type.getUsedConstants
    | some (.opaqueInfo d) => stack := stack ++ d.value.getUsedConstants
    | some (.ctorInfo c) => stack := stack.push c.induct
    | some (.recInfo r) => stack := stack ++ r.all.toArray
    | some (.quotInfo _) | some (.inductInfo _) | some (.axiomInfo _) | some (.thmInfo _) | none =>
      pure ()
  return bad

/-- Throw unless no constant of `e` reaches a non-core `@[implemented_by]`/`@[extern]`. -/
def nativeGuard (e : Expr) : MetaM Unit := do
  let bad := nativeOffenders (← getEnv) e.getUsedConstants
  unless bad.isEmpty do
    let lines := bad.toList.map fun (n, why) => m!"\n  {n}: {why}"
    throwError m!"nocompiler.native: the check reaches compiled code that is not its definition \
      (native_decide would not evaluate what the kernel sees); use kernel-only mode:{MessageData.joinSep lines ""}"

/-- `#nocompiler_native_guard c₁ c₂ …`: fail if a constant reachable from any `cᵢ` (outside Lean
    core) has `@[implemented_by]` or `@[extern]`; else log how many were walked. -/
elab "#nocompiler_native_guard " ids:ident+ : command => Command.liftTermElabM do
  let mut roots := #[]
  for id in ids do
    roots := roots.push (← realizeGlobalConstNoOverloadWithInfo id)
  let bad := nativeOffenders (← getEnv) roots
  if bad.isEmpty then
    logInfo m!"native guard: no non-core @[implemented_by]/@[extern] reachable from {roots}"
  else
    let lines := bad.toList.map fun (n, why) => m!"\n  {n}: {why}"
    throwError m!"native guard failed:{MessageData.joinSep lines ""}"

end NoCompiler.Tactic
