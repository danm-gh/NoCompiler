import NoCompiler.Shared.MOp

namespace TypedTests.MOpHandoff

open NoCompiler.Shared

private abbrev St := MState 8 Unit Unit

private def sem : OpSem 8 Unit Empty Unit := { opSem := fun x => x.elim }

private def ops (taken : Bool) : List (MOp 8 Unit Empty) :=
  [.ite (if taken then .tt else .not .tt) [.setPc (.lit 23#8), .ite .tt [.sys] []] []]

private def transfer (taken : Bool) (s : St) : Option St :=
  if taken then some { s with pc := 23#8 } else none

private theorem run_ops (s : St) (taken : Bool) :
    MOp.run sem (ops taken) s =
      (if taken then .trap { s with pc := 23#8 } else .ok s, []) := by
  cases taken <;> simp [ops, MOp.run_cons, MOp.exec1, MOp.step, CExp.eval, VExp.eval, seqR]

private def isa : IsaLowering 8 where
  State := St
  Instr := Bool
  R := Unit
  X := Empty
  A := Unit
  I := sem
  view := id
  unview := id
  unview_view _ := rfl
  exec i s := if i then none else some s
  InstrOk P i _ := if i then P.canRead 23#8 1 else True
  handoff := transfer
  handoffOk P t := P.canRead t.pc 1
  lower i := some (ops i)
  lower_exact i _ s h := by
    cases h
    change (if i then none else some s).map id = (MOp.run sem (ops i) s).1.toOption
    rw [run_ops]
    cases i <;> rfl
  lower_access i _ s P h _ := by
    cases h
    change _ ↔ (∀ e ∈ (MOp.run sem (ops i) s).2, e.allowedBy P) ∧ _
    rw [run_ops]
    cases i <;> simp [transfer]
  lower_sys i _ s h := by
    cases h
    change (transfer i s).map id = (MOp.run sem (ops i) s).1.handoff
    rw [run_ops]
    cases i <;> rfl

-- A nested trap requires permission at the new handoff PC and emits no memory access.
example (s : St) (P : Perm 8) :
    isa.InstrOk P true s ↔ P.canRead 23#8 1 := by
  have ht : (isa.runAt true (ops true) s).1 = .trap { s with pc := 23#8 } := by
    exact congrArg Prod.fst (run_ops s true)
  have h := isa.lower_access_trap P rfl ht
  change _ ↔ (∀ e ∈ (MOp.run sem (ops true) s).2, e.allowedBy P) ∧ P.canRead 23#8 1 at h
  simpa [run_ops] using h

-- The untaken nested trap adds no permission requirement.
example (s : St) (P : Perm 8) : isa.InstrOk P false s := by
  have ht : (isa.runAt false (ops false) s).1 = .ok s := by
    exact congrArg Prod.fst (run_ops s false)
  apply (isa.lower_access_ok P rfl ht).mpr
  change ∀ e ∈ (MOp.run sem (ops false) s).2, e.allowedBy P
  simp [run_ops]

end TypedTests.MOpHandoff
