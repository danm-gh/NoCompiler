import RelTests.ReplaceTwo
import RelTests.ReplaceRV64Facts
import NoCompiler.Rel.ReplaceUntypedRV64

/-!
Whole-program replacement with **untyped shared code** (M4 (c), the shape of person: a static
binary whose code outside the replaced region has no typed certificate):
`examples/rel/replace_two_{l,r}.s`, `main`'s typed certificate unused. The shared code (`main`) is
compared row by row; its `ret` is a dynamic jump with a declared target (`CtxCertU.jt`: the
caller's address `0x10000`, outside both programs). The region `f`, called from two sites, by
its typed and rel certificates. What `main`'s typed certificate gave before is now the
hypotheses of `wholeRefineU` on the original's reachable states: termination (H-total), `f`'s
precondition and `sp` alignment at its entry (H-entry), the `ret` landing on `0x10000` (H-jt).
Every check is a `decide +kernel` Bool check.
-/
namespace RelTests.ReplaceUntypedCtx
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceUntypedRV64
open RelTests.ReplaceTwo

abbrev cL : Code := F.codeL
abbrev cR : Code := F.codeR

def eF : Word := 0x1113c

/-- The caller's return address (outside both programs). -/
def back : Word := 0x10000

/-- `main`'s seven pcs; at `f`'s entry `ra` is 0x1112c or 0x11130; `main`'s `ret` (0x11138)
    goes back to `back`. -/
def C : CtxCertU where
  pcs := (List.range 7).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun _ => none
  ras := fun q => if q == eF then [0x1112c, 0x11130] else []
  entry := fun q => q == eF
  domL := [(0x11120, 28), (0x1113c, 8)]
  domR := [(0x11120, 28), (0x1113c, 8)]
  jt := fun q => if q == 0x11138 then [back] else []

def rs : List (Typed.Fn × Typed.Fn × Cert) := [(F.fnL, F.fnR, F.cert)]

theorem ctx_ok : ctxOkU C cL cR = true := by decide +kernel

theorem main_ok : mainOkU C cL cR rs [] [] 0x11120 = true := by decide +kernel

theorem tables : ∀ x ∈ rs, TableOk x.2.2.table := by
  intro x hx
  simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact F.tab_ok

theorem entries : ∀ q, C.entry q = true → ∃ x ∈ rs, x.1.entry = q := by
  intro q hq
  simp only [C, beq_iff_eq] at hq
  subst hq
  exact ⟨_, List.mem_cons_self, rfl⟩

theorem det_R : Core.Det (stepOf cR) (inDom C.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **Whole-program total refinement with untyped shared code**, under the hypotheses on the
    original's reachable states. -/
theorem replace_untyped (T : Typed.TokEnv) {s0 : State} (hs0 : s0.pc = 0x11120)
    (htot : Core.Exec (stepOf cL) (inDom C.domL) (fun _ => True) s0)
    (hentry : EntryHyp stepOf C cL rs T s0) (hjt : JtHyp stepOf C cL s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvU C (Reached stepOf C cL s0)) s0 s0 :=
  wholeRefineUM machOf ctx_ok main_ok tables entries det_R T hs0 htot hentry hjt

#print axioms replace_untyped

/-- The replaced code bytes (`f`'s 8 bytes), where the two in-place memories differ. -/
def codeZ (x : Word) : Prop := (⟨0x1113c, 8⟩ : Shared.Region 64).mem x

theorem no_fp : noFpB rs = true := by decide +kernel

/-- **In-place replacement with untyped shared code**: the two initial states differ in the
    replaced code bytes; the results agree outside them. The candidate's `f` reads no memory
    (`noFpB`, H-fp discharged); `main` makes no system call (H-sys discharged); H-miss remains a
    hypothesis (`main`'s `ld` from its frame). -/
theorem replace_inplace (T : Typed.TokEnv) {s0 r0 : State} (hs0 : s0.pc = 0x11120)
    (ag0 : ReplaceCongrRV64.AgZ codeZ s0 r0)
    (htot : Core.Exec (stepOf cL) (inDom C.domL) (fun _ => True) s0)
    (hentry : EntryHyp stepOf C cL rs T s0) (hjt : JtHyp stepOf C cL s0)
    (hmiss : MissHyp stepOf C cL codeZ s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvZ C codeZ (Reached stepOf C cL s0)) s0 r0 :=
  wholeRefineZM machOf ctx_ok main_ok tables entries det_R T hs0 ag0 htot hentry hjt hmiss
    (fpHyp_of_noFp no_fp) (sysHyp_of_noEcall (by decide +kernel))

#print axioms replace_inplace

/-! Negatives -/

/-- No target declared for `main`'s `ret`: a dynamic jump of the shared code is rejected. -/
example : ctxOkU { C with jt := fun _ => [] } cL cR = false := by
  decide +kernel

/-- A declared target inside the region (`f`'s `ret`, not a valid point): rejected. -/
example : ctxOkU { C with jt := fun q => if q == 0x11138 then [0x11140] else [] } cL cR = false := by
  decide +kernel

/-- One return address only at `f`'s entry: the second call site does not establish it. -/
example : ctxOkU { C with ras := fun q => if q == eF then [0x1112c] else [] } cL cR = false := by
  decide +kernel

/-- The start pc inside the region: not a valid point. -/
example : mainOkU C cL cR rs [] [] 0x11140 = false := by
  decide +kernel

end RelTests.ReplaceUntypedCtx
