import RelTests.ReplaceTwo
import RelTests.ReplaceRV64Facts
import NoCompiler.Rel.Replacement.Context.RV64

/-!
Whole-program replacement of a function **called from several sites** (M4 (c), the shape of
person's requant with its 18 call sites): `examples/rel/replace_two_{l,r}.s`. `main` calls `f`
twice. At `f`'s entry `ra` is one of the two return addresses: the table's `ras` (the shared
`Cert.kvIn`, "register ∈ set"), proved by the rows from each call site's known `ra`. Every
return address is a valid point with no known `ra`. Every piece is a `decide +kernel` Bool check.
-/
namespace RelTests.ReplaceTwoCtx
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open RelTests.ReplaceTwo

abbrev cL : Code := F.codeL
abbrev cR : Code := F.codeR

def eF : Word := 0x1113c

/-- `main`'s seven points; at `f`'s entry `ra` is 0x1112c or 0x11130. -/
def C : CtxCert where
  pcs := (List.range 7).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun _ => none
  ras := fun q => if q == eF then [0x1112c, 0x11130] else []
  entry := fun q => q == eF
  domL := [(0x11120, 28), (0x1113c, 8)]
  domR := [(0x11120, 28), (0x1113c, 8)]

def rets : List Word := [0x11138]

def rs : List (Typed.Fn × Typed.Fn × Cert) := [(F.fnL, F.fnR, F.cert)]

theorem ctx_ok : ctxOk C rets cL cR = true := by decide +kernel

theorem main_ok : mainOk C cL cR rs [] [] 16 0 Left.fn_main rets = true := by decide +kernel

theorem tables : ∀ x ∈ rs, TableOk x.2.2.table := by
  intro x hx
  simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact F.tab_ok

theorem det_R : Core.Det (stepOf cR) (inDom C.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **Whole-program total refinement, the region called from two sites.** -/
theorem replace_two {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp} {s0 : State}
    (he : Entry C.domL Left.fn_main.entry s0) (hR0 : ¬ C.domR.mem (s0.reg 1))
    (hpre : (Left.fn_main.sig.spec T).pre a s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C rets (deadZ 16 0 s0) (JT C cL rs [] [] 16 Left.fn_main T a s0)) s0 s0 :=
  wholeRefine ctx_ok main_ok tables det_R he hR0 hpre

#print axioms replace_two

/-! Negatives -/

/-- One return address only (the first call site's): the second call does not establish it. -/
def C0 : CtxCert := { C with ras := fun q => if q == eF then [0x1112c] else [] }

example : ctxOk C0 rets cL cR = false := by
  decide +kernel

/-- A single known `ra` (the old form): two call sites cannot both give it. -/
def C1 : CtxCert :=
  { C with ra := fun q => if q == eF then some 0x1112c else none, ras := fun _ => [] }

example : ctxOk C1 rets cL cR = false := by
  decide +kernel

/-- No return address known at the entry: the region does not fit. -/
example : mainOk { C with ras := fun _ => [] } cL cR rs [] [] 16 0 Left.fn_main rets = false := by
  decide +kernel

/-- A return address inside the region: the region does not fit. -/
def C3 : CtxCert := { C with ras := fun q => if q == eF then [0x1112c, 0x11130, 0x1113c] else [] }

example : mainOk C3 cL cR rs [] [] 16 0 Left.fn_main rets = false := by
  decide +kernel

end RelTests.ReplaceTwoCtx
