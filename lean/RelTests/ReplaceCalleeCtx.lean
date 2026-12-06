import RelTests.ReplaceCall3
import RelTests.ReplaceRV64Facts
import NoCompiler.Rel.ReplaceCtxTypedRV64

/-!
Whole-program replacement with an unchanged typed callee: `examples/rel/replace_call3_{l,r}.s`.
`main` (typed, frame, loop, `ret`) calls the replaced `f`, `g` and the unchanged `h` (two
arguments, a precondition `y ≤ 100`, its own frame: not a `leafSig` region). Every piece comes
from a certificate checked by `decide +kernel`:
- the shared code of `main`: the table `C` (`ctxOkT`);
- `f`, `g`: their typed and rel certificates (`RelTests.ReplaceCall3.F`, `.G`);
- `h`: its typed certificate and the same code in both images (`sameFits`, no rel certificate);
- the original's invariant and totality: `main`'s typed certificate (`mainOk`).
-/
namespace RelTests.ReplaceCalleeCtx
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open RelTests.ReplaceCall3

abbrev cL : Code := F.codeL
abbrev cR : Code := F.codeR

def eH : Word := 0x11158
def eF : Word := 0x11174
def eG : Word := 0x1117c

/-- `main`'s fourteen points; `ra` after `jal f` (0x11130), `jal g` (0x11134), `jal h` (0x1113c). -/
def C : CtxCert where
  pcs := (List.range 14).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun q => if q == eF then some 0x11134 else if q == eG then some 0x11138
    else if q == eH then some 0x11140 else none
  entry := fun q => q == eF || q == eG || q == eH
  domL := [(0x11120, 56), (0x11158, 28), (0x11174, 8), (0x1117c, 8)]
  domR := [(0x11120, 56), (0x11158, 28), (0x11174, 8), (0x1117c, 12)]

def rets : List Word := [0x11154]

def rs : List (Typed.Fn × Typed.Fn × Cert) := [(F.fnL, F.fnR, F.cert), (G.fnL, G.fnR, G.cert)]

def hs : List Typed.Fn := [Left.fn_h]

theorem ctx_ok : ctxOkT C (fun _ => true) rets cL cR = true := by decide +kernel

theorem main_ok : mainOk C cL cR rs hs 16 0 Left.fn_main rets = true := by decide +kernel

theorem hout : ∀ q, ¬ C.domL.mem q → AgreeRV64.sub (C.agr q) (fun _ => true) = true ∧ C.ra q = none := by
  intro q hq
  refine ⟨(by decide +kernel : AgreeRV64.sub (fun _ => true) (fun _ => true) = true), ?_⟩
  have h1 : q ≠ eF := fun e => hq (e ▸ by decide +kernel)
  have h2 : q ≠ eG := fun e => hq (e ▸ by decide +kernel)
  have h3 : q ≠ eH := fun e => hq (e ▸ by decide +kernel)
  simp [C, h1, h2, h3]

theorem tables : ∀ x ∈ rs, TableOk x.2.2.table := by
  intro x hx
  simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact F.tab_ok
  · exact G.tab_ok

theorem det_R : Core.Det (stepOf cR) (inDom C.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **Whole-program total refinement** with `f`, `g` replaced and `h` unchanged. -/
theorem replace_call3 {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp} {s0 : State}
    (he : Entry C.domL Left.fn_main.entry s0) (hR0 : ¬ C.domR.mem (s0.reg 1))
    (hpre : (Left.fn_main.sig.spec T).pre a s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C (deadZ 16 0 s0) (JT C cL rs hs 16 Left.fn_main T a s0)) s0 s0 :=
  wholeRefine ctx_ok hout main_ok tables det_R he hR0 hpre

/-! Negatives (cases.toml `lean-replace-callee`). -/

/-- `h` changed in the candidate (`add` → `sub` in its body): not the same code. -/
example : sameFits C cL ⟨F.codeR.base, F.codeR.words.set! 16 0x40a50433⟩ Left.fn_h = false := by
  decide +kernel

/-- `h` left out of `hs`: `main`'s call of `h` is to no checked callee. -/
example : mainOk C cL cR rs [] 16 0 Left.fn_main rets = false := by decide +kernel

end RelTests.ReplaceCalleeCtx
