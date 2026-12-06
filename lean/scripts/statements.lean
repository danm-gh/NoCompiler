import Lean
/-!
Prints the statement of Lean theorems for the statement audit (`nocompiler audit statements`,
docs/audit/statements.md). Usage, from `lean/`:

    lake env lean --run scripts/statements.lean MODULE... -- CONSTANT...

The modules are imported (their `.olean` files must be built), then one JSON object per constant
is printed on its own line: the leading binders of the statement (name, binder kind, whether it
is a proposition, whether it is a Boolean check `b = true`, the head constant of its type, its type pretty-printed with full names) and the
remaining conclusion. A constant that does not exist prints `{"name": …, "missing": true}`.
-/
open Lean Meta

def binderKind : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict-implicit"
  | .instImplicit => "instance"

def render (e : Expr) : MetaM String := do
  let f ← withOptions (fun o => o.setBool `pp.fullNames true) <| ppExpr e
  return f.pretty 100000

/-- The top-level conjuncts of the conclusion, rendered, for the restated-conclusion check. -/
partial def conjuncts (e : Expr) : MetaM (Array Json) := do
  match e.and? with
  | some (a, b) => return (← conjuncts a) ++ (← conjuncts b)
  | none => return #[toJson (← render e)]

/-- `b = true` with `b : Bool`: a Boolean check, decidable by evaluation. -/
def boolCheck (t : Expr) : Bool :=
  match t.eq? with
  | some (ty, _, rhs) => ty.isConstOf ``Bool && rhs.isConstOf ``Bool.true
  | none => false

def describe (n : Name) : MetaM Json := do
  let some ci := (← getEnv).find? n | return Json.mkObj [("name", toJson n.toString), ("missing", true)]
  forallTelescope ci.type fun xs body => do
    let mut binders := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let head := match d.type.getAppFn.constName? with
        | some c => toJson c.toString
        | none => Json.null
      binders := binders.push <| Json.mkObj [
        ("name", toJson d.userName.eraseMacroScopes.toString),
        ("binder", toJson (binderKind d.binderInfo)),
        ("prop", toJson (← isProp d.type)),
        ("bool_check", toJson (boolCheck d.type)),
        ("head", head),
        ("type", toJson (← render d.type))]
    let conj ← conjuncts body
    return Json.mkObj [("name", toJson n.toString), ("binders", Json.arr binders),
      ("conclusion", toJson (← render body)), ("conjuncts", Json.arr conj)]

unsafe def main (args : List String) : IO UInt32 := do
  let (mods, consts) := args.span (· != "--")
  let consts := consts.drop 1
  initSearchPath (← findSysroot)
  -- Notation (`∧`, `= true`) prints through unexpanders registered by imported attributes.
  enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := m.toName }).toArray {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<statements>", fileMap := default, maxHeartbeats := 0 }
  let act : MetaM Unit := do
    for c in consts do
      IO.println (← describe c.toName).compress
  discard <| (act.run' {} {}).toIO ctx { env }
  return 0
