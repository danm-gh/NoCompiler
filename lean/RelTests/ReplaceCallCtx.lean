import RelTests.ReplaceCall
import RelTests.ReplaceRV64Facts
import NoCompiler.Rel.Replacement.Context.RV64

/-!
Whole-program replacement where the **replaced function calls an unchanged one** (M4 (b)):
`examples/rel/replace_call_{l,r}.s`. `main` calls `f`; `f` (replaced) saves `ra` in its frame,
calls `g` and doubles the result; `g` is the same code at the same address in both programs.

- The region is a relational call contract on the shared call model (`regionK`, a
  `Core.RelContract` over `rv64Target`); the whole-program proof takes its segment from
  `RelContract.seg`.
- The left domain is `regionDL f sh` (`f` and `g`), with `sh = [g]` typed on the original:
  `[g, f]` is a closed typed program of the original (Theorem D gives the left side's totality).
- The right domain is `regionDR f add` with `add = [g]` typed on the candidate.
- The relational certificate is checked on both domains, the symbolic executor following the
  call into `g` on each side.
Every piece is a `decide +kernel` Bool check.
-/
namespace RelTests.ReplaceCallCtx
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open RelTests.ReplaceCall

abbrev cL : Code := F.codeL
abbrev cR : Code := F.codeR

def eF : Word := 0x11138

/-- `main`'s six points; `ra` after `jal f` (0x1112c). -/
def C : CtxCert where
  pcs := (List.range 6).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun q => if q == eF then some 0x1112c else none
  entry := fun q => q == eF
  domL := [(0x11120, 24), (0x11138, 28), (0x11154, 8)]
  domR := [(0x11120, 24), (0x11138, 28), (0x11154, 8)]

def rets : List Word := [0x11134]

def rs : List (Typed.Fn × Typed.Fn × Cert) := [(F.fnL, F.fnR, F.cert)]

/-- The unchanged function `f` calls, typed on the original image. -/
def sh : List Typed.Fn := [Left.fn_g]

/-- The same function, typed on the candidate image. -/
def add : List Typed.Fn := [Right.fn_g]

theorem ctx_ok : ctxOk C rets cL cR = true := by decide +kernel

theorem main_ok : mainOk C cL cR rs [] sh 16 0 Left.fn_main rets add = true := by decide +kernel

theorem tables : ∀ x ∈ rs, TableOk x.2.2.table := by
  intro x hx
  simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact F.tab_ok

theorem det_R : Core.Det (stepOf cR) (inDom C.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **Whole-program total refinement with a call from the replaced region into unchanged code.** -/
theorem replace_call {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp} {s0 : State}
    (he : Entry C.domL Left.fn_main.entry s0) (hR0 : ¬ C.domR.mem (s0.reg 1))
    (hpre : (Left.fn_main.sig.spec T).pre a s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C rets (deadZ 16 0 s0) (JT C cL rs [] sh 16 Left.fn_main T a s0)) s0 s0 :=
  wholeRefine ctx_ok main_ok tables det_R he hR0 hpre

#print axioms replace_call

/-! Negatives -/

def setWord (c : Code) (k : Nat) (w : BitVec 32) : Code := ⟨c.base, c.words.set! k w⟩

/-- `g` not declared on the left: `f` is not a leaf, and `[f]` alone is not a closed program. -/
example : mainOk C cL cR rs [] [] 16 0 Left.fn_main rets add = false := by decide +kernel

/-- `g` not declared on the right. -/
example : mainOk C cL cR rs [] sh 16 0 Left.fn_main rets = false := by decide +kernel

/-- A different `g` in the candidate (`addi a0, a0, 4`): the relational check, which follows the
    call on both sides, fails (and so does `g`'s typed record on the candidate). -/
example : mainOk C cL (setWord cR 13 0x00450513) rs [] sh 16 0 Left.fn_main rets add = false := by
  decide +kernel

/-- The original's domain without `g`'s code: the region's left domain is not inside it. -/
example : mainOk { C with domL := [(0x11120, 24), (0x11138, 28)] } cL cR rs [] sh 16 0
    Left.fn_main rets add = false := by decide +kernel

end RelTests.ReplaceCallCtx
