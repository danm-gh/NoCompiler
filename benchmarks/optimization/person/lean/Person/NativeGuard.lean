import Lean
import Person.RqFastL4Region
import NoCompiler.Rel.Checker.Smt

/-!
# person: the guard on `native_decide`

The region's checks (`checkVH`, the table, the typed checks, `Person.RqFastL4Region`) are decided by
`native_decide`. That trusts the compiled code. Where a definition has `@[implemented_by]` or
`@[extern]`, the code is the implementation, not the definition the theorem talks about (e.g.
`refutesSMT` in Rel/Checker/Smt.lean calls an SMT solver; Rel/Certificate/Infer.lean has several).
The same holds for a `partial` or `unsafe` definition and for an `opaque` one.

`#native_guard t₁ … tₙ` walks every constant the theorems `tᵢ` reach (their statements and
proofs, through definitions' bodies, transitively), and fails if one outside Lean's core
(`Init`, `Std`, `Lean`) is `implemented_by`, `extern`, `opaque`, `partial` or `unsafe`.
-/

namespace Person.NativeGuard
open Lean Elab Command

/-- In Lean's core: `Init`, `Std` or `Lean` (their implementations are the compiler's). -/
def inCore (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    (`Init).isPrefixOf m || (`Std).isPrefixOf m || (`Lean).isPrefixOf m
  | none => false

/-- Why compiled code for `n` may not be its definition, if it may not. -/
def flag (env : Environment) (ci : ConstantInfo) : Option String :=
  let n := ci.name
  if (Compiler.implementedByAttr.getParam? env n).isSome then some "implemented_by"
  else if isExtern env n then some "extern"
  else if ci.isUnsafe then some "unsafe"
  else if ci.isPartial then some "partial"
  else match ci with
    | .opaqueInfo _ => some "opaque"
    | _ => none

/-- The constants reached from `roots` outside the core, and those flagged. -/
def walk (env : Environment) (roots : Array Name) : Nat × Array (Name × String) := Id.run do
  let mut seen : NameHashSet := {}
  let mut stack := roots
  let mut bad := #[]
  let mut count := 0
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if inCore env n then continue
    let some ci := env.find? n | continue
    count := count + 1
    if let some why := flag env ci then bad := bad.push (n, why)
    let body := match ci with
      | .defnInfo v => some v.value
      | .thmInfo v => some v.value
      | .opaqueInfo v => some v.value
      | _ => none
    for c in ci.type.getUsedConstants do stack := stack.push c
    if let some b := body then
      for c in b.getUsedConstants do stack := stack.push c
    -- an inductive's constructors, a constructor's or recursor's inductive
    match ci with
    | .inductInfo v => for c in v.ctors do stack := stack.push c
    | .ctorInfo v => stack := stack.push v.induct
    | .recInfo v => for c in v.all do stack := stack.push c
    | _ => pure ()
  return (count, bad)

/-- `#native_guard t₁ … tₙ`: fails if the theorems reach a constant outside the core whose compiled
    code may differ from its definition (module doc). -/
elab "#native_guard " ids:ident* : command => do
  let env ← getEnv
  let roots ← ids.mapM fun id => liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let (count, bad) := walk env roots
  if bad.isEmpty then
    logInfo m!"native_guard: {count} constants outside the core, none implemented_by, extern, \
      opaque, partial or unsafe"
  else
    throwError m!"native_guard: {bad.size} constants whose compiled code may not be their \
      definition: {bad.toList.map fun (n, w) => s!"{n} ({w})"}"

end Person.NativeGuard

/-! The region's native checks. -/
#native_guard Person.RqFastL4.rel_ok Person.RqFastL4.tab_ok Person.RqFastL4.region_equiv

/-! Negative: `refutesSMT` is `implemented_by` (an SMT solver call). -/
/--
error: native_guard: 1 constants whose compiled code may not be their definition: [NoCompiler.Rel.refutesSMT (implemented_by)]
-/
#guard_msgs (error, drop info) in
#native_guard NoCompiler.Rel.refutesSMT
