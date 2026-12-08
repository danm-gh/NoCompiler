import RelTests.ReplaceHelper
import RelTests.ReplaceRV64Facts
import NoCompiler.Rel.Replacement.Context.RV64

/-!
Whole-program replacement with an **added helper** (P1-A item 4): `examples/rel/replace_helper_{l,r}.s`.
The candidate `f` saves `ra` in its frame (16 bytes below the caller's `sp`: the dead zone) and
calls a new function `h`, placed right after it in free space. The region's right domain is
`regionDR`: `f`'s code and `h`'s. The candidate's `f` and the helper are a closed typed program
of the candidate image (Theorem D gives the right side's totality); the relational certificate
is checked on that domain, its symbolic executor following the call into `h` and back.
Every piece is a `decide +kernel` Bool check.
-/
namespace RelTests.ReplaceHelperCtx
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open RelTests.ReplaceHelper

abbrev cL : Code := F.codeL
abbrev cR : Code := F.codeR

def eF : Word := 0x11138

/-- `main`'s six points; `ra` after `jal f` (0x11128). -/
def C : CtxCert where
  pcs := (List.range 6).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun q => if q == eF then some 0x1112c else none
  entry := fun q => q == eF
  domL := [(0x11120, 24), (0x11138, 8)]
  domR := [(0x11120, 24), (0x11138, 24), (0x11150, 8)]

def rets : List Word := [0x11134]

def rs : List (Typed.Fn × Typed.Fn × Cert) := [(Left.fn_f, Right.fn_f, F.cert)]

/-- The added helpers of the candidate. -/
def add : List Typed.Fn := [Right.fn_h]

theorem ctx_ok : ctxOk C rets cL cR = true := by decide +kernel

theorem main_ok : mainOk C cL cR rs [] [] 16 16 Left.fn_main rets add = true := by decide +kernel

theorem tables : ∀ x ∈ rs, TableOk x.2.2.table := by
  intro x hx
  simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact F.tab_ok

theorem det_R : Core.Det (stepOf cR) (inDom C.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **Whole-program total refinement with an added helper**: the results agree everywhere but
    the 16 dead bytes below `main`'s frame. -/
theorem replace_helper {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp} {s0 : State}
    (he : Entry C.domL Left.fn_main.entry s0) (hR0 : ¬ C.domR.mem (s0.reg 1))
    (hpre : (Left.fn_main.sig.spec T).pre a s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C rets (deadZ 16 16 s0) (JT C cL rs [] [] 16 Left.fn_main T a s0)) s0 s0 :=
  wholeRefine ctx_ok main_ok tables det_R he hR0 hpre

#print axioms replace_helper

/-! Negatives -/

def setWord (c : Code) (k : Nat) (w : BitVec 32) : Code := ⟨c.base, c.words.set! k w⟩

/-- The helper not declared: the candidate's `f` calls a function outside its typed program. -/
example : mainOk C cL cR rs [] [] 16 16 Left.fn_main rets = false := by decide +kernel

/-- The candidate's domain without the helper's code. -/
example : mainOk { C with domR := [(0x11120, 24), (0x11138, 24)] } cL cR rs [] [] 16 16 Left.fn_main
    rets add = false := by decide +kernel

/-- A different helper (`addi a0, a0, 1` in place of `add a0, a0, a0`): the relational check on
    `regionDR` fails. -/
example : mainOk C cL (setWord cR 12 0x00150513) rs [] [] 16 16 Left.fn_main rets add = false := by
  decide +kernel

/-- No dead zone declared (`N = 0`): the candidate's frame below the caller's `sp` is not allowed. -/
example : mainOk C cL cR rs [] [] 16 0 Left.fn_main rets add = false := by decide +kernel

end RelTests.ReplaceHelperCtx
