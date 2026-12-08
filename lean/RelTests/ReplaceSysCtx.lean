import RelTests.ReplaceSys
import NoCompiler.Rel.Replacement.Context.RV64

/-!
Whole-program replacement with a **syscall in the shared code** (P1-A, M4 (a)):
`examples/rel/replace_sys_{l,r}.s`. The typed `main` calls `f` (replaced) and exits through `ecall`
(`a7 = 93`) when `f` returns 0, else returns. The `ecall` lowers to the shared `.sys` handoff; the
context check (`codeOk`) admits it at a covered pc when every register agrees there, no stack
zone is declared (`N = 0`: the states are then equal), and the next pc is a valid point with no
known `ra`. Both programs then take the same kernel step.

The kernel step is nondeterministic (`Sys`), so `TotalRefine` (which needs a deterministic
candidate) is stated on the fixed-environment machine `stepE E` (`SysEnv`: one kernel answer per
state; docs/specification/replacement.md). Every piece is a `decide +kernel` Bool check.
-/
namespace RelTests.ReplaceSysCtx
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open RelTests.ReplaceSys

abbrev cL : Code := F.codeL
abbrev cR : Code := F.codeR

def eF : Word := 0x11144
/-- The shared `ecall`. -/
def pSys : Word := 0x11134

/-- `main`'s nine points; `ra` after `jal f` (0x1112c). -/
def C : CtxCert where
  pcs := (List.range 9).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun q => if q == eF then some 0x1112c else none
  entry := fun q => q == eF
  domL := [(0x11120, 36), (0x11144, 8)]
  domR := [(0x11120, 36), (0x11144, 8)]

def rets : List Word := [0x11140]

def rs : List (Typed.Fn × Typed.Fn × Cert) := [(F.fnL, F.fnR, F.cert)]

theorem ctx_ok : ctxOk C rets cL cR = true := by decide +kernel

theorem main_ok : mainOk C cL cR rs [] [] 16 0 Left.fn_main rets = true := by decide +kernel

theorem tables : ∀ x ∈ rs, TableOk x.2.2.table := by
  intro x hx
  simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact F.tab_ok

/-- **Whole-program total refinement with a shared syscall**, for every fixed kernel environment
    `E`: the candidate refines the original and terminates since the original does. -/
theorem replace_sys (E : SysEnv) {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp} {s0 : State}
    (he : Entry C.domL Left.fn_main.entry s0) (hR0 : ¬ C.domR.mem (s0.reg 1))
    (hpre : (Left.fn_main.sig.spec T).pre a s0) :
    Core.TotalRefine (stepE E cL) (stepE E cR) (inDom C.domL) (inDom C.domR)
      (InvT C rets (deadZ 16 0 s0) (JT C cL rs [] [] 16 Left.fn_main T a s0)) s0 s0 :=
  wholeRefineE E ctx_ok main_ok tables he hR0 hpre

#print axioms replace_sys

/-! Negatives -/

def setWord (c : Code) (k : Nat) (w : BitVec 32) : Code := ⟨c.base, c.words.set! k w⟩

/-- A register (`t0`) not known to agree at the `ecall`: the kernel could see different states. -/
example : ctxOk { C with agr := fun p r => !(p == pSys && r == 5) } rets cL cR = false := by
  decide +kernel

/-- A known `ra` after the `ecall` (here also rejected by the shared rows). -/
example : ctxOk { C with ra := fun q => if q == eF || q == pSys + 4 then some 0x1112c else none }
    rets cL cR = false := by
  decide +kernel

/-- A stack zone (`N = 16`, the region certified with that zone): the memories may differ below
    `sp`, which a syscall could read. The region fits; only the syscall rule fails. -/
example : mainOk C cL cR [(F.fnL, F.fnR, F.certZ)] [] [] 16 16 Left.fn_main rets = false := by
  decide +kernel

/-- An `ecall` inside the candidate's region (its first instruction): regions stay syscall-free. -/
example : mainOk C cL (setWord cR 9 0x00000073) rs [] [] 16 0 Left.fn_main rets = false := by
  decide +kernel

end RelTests.ReplaceSysCtx
