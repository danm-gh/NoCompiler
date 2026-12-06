import RelTests.ReplaceMain
import RelTests.ReplaceRV64Facts
import NoCompiler.Rel.ReplaceCtxTypedRV64

/-!
Whole-program replacement with a typed original (P1-A item 3): `examples/rel/replace_main_{l,r}.s`,
a typed `main` (frame, `ra`/`s1` saved, a loop calling `f` and `g`, `ret`) with `f`, `g`
replaced. Every piece comes from a certificate checked by `decide +kernel`:
- the shared code (`main`): the context table `C` (`ctxOkT`, with `ret` at `main`'s last point);
- the regions: their typed and rel certificates (`RelTests.ReplaceMain.F`, `.G`), fit by `mainOk`;
- the original's invariant and totality: `main`'s typed certificate (`fn_main`, in `mainOk`).
No hand-written proof about the programs' runs.
-/
namespace RelTests.ReplaceMainCtx
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open RelTests.ReplaceMain

abbrev cL : Code := F.codeL
abbrev cR : Code := F.codeR

def eF : Word := 0x11150
def eG : Word := 0x11158

/-- `main`'s twelve points; `ra` after `jal f` (0x11130) and `jal g` (0x11134). -/
def C : CtxCert where
  pcs := (List.range 12).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun q => if q == eF then some 0x11134 else if q == eG then some 0x11138 else none
  entry := fun q => q == eF || q == eG
  domL := [(0x11120, 48), (0x11150, 8), (0x11158, 8)]
  domR := [(0x11120, 48), (0x11150, 8), (0x11158, 12)]

def rets : List Word := [0x1114c]

def rs : List (Typed.Fn × Typed.Fn × Cert) := [(F.fnL, F.fnR, F.cert), (G.fnL, G.fnR, G.cert)]

theorem ctx_ok : ctxOkT C (fun _ => true) rets cL cR = true := by decide +kernel

theorem main_ok : mainOk C cL cR rs [] 16 0 Left.fn_main rets = true := by decide +kernel

theorem eF_in : C.domL.mem eF := by decide +kernel
theorem eG_in : C.domL.mem eG := by decide +kernel

theorem hout : ∀ q, ¬ C.domL.mem q → AgreeRV64.sub (C.agr q) (fun _ => true) = true ∧ C.ra q = none := by
  intro q hq
  refine ⟨(by decide +kernel : AgreeRV64.sub (fun _ => true) (fun _ => true) = true), ?_⟩
  simp only [C, beq_iff_eq]
  have h1 : q ≠ eF := fun e => hq (e ▸ eF_in)
  have h2 : q ≠ eG := fun e => hq (e ▸ eG_in)
  simp [h1, h2]

theorem tables : ∀ x ∈ rs, TableOk x.2.2.table := by
  intro x hx
  simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact F.tab_ok
  · exact G.tab_ok

theorem det_R : Core.Det (stepOf cR) (inDom C.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **Whole-program total refinement of the typed `main`**: from every entry `main`'s signature
    accepts (returning outside both programs), the candidate refines the original (results related
    by `InvT`: agreeing registers, memory, trace, exit), and terminates since the original does. -/
theorem replace_main {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp} {s0 : State}
    (he : Entry C.domL Left.fn_main.entry s0) (hR0 : ¬ C.domR.mem (s0.reg 1))
    (hpre : (Left.fn_main.sig.spec T).pre a s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C (deadZ 16 0 s0) (JT C cL rs [] 16 Left.fn_main T a s0)) s0 s0 :=
  wholeRefine ctx_ok hout main_ok tables det_R he hR0 hpre

end RelTests.ReplaceMainCtx
