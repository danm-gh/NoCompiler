import RelTests.ReplaceMainCtx
import NoCompiler.Rel.Replacement.Composition.SafeRV64

/-!
Safety beside equivalence for `RelTests/ReplaceMainCtx` (`examples/rel/replace_main_{l,r}.s`,
`f` and `g` replaced): the candidate is memory safe under `main`'s permission, fault free and
total, and totally refines the original (`ReplaceSafeRV64.safe_equiv`), on the same machine
(`Step c Perm.top`), domain and contract as `replace_main`.

The candidate's typed program is the replaced functions' records (checked on the candidate image,
as the region certificates already do: `F.chkR`, `G.chkR`) and the **original's** `main` record:
its typing on the original image (`mainOk`) carries over since the candidate decodes the same at
`main`'s points (`Fn.check_of_same`: 12 decodes, no re-typing). The environment part
(`Prog.checkEnv`: signatures, call distances, the callees' new domains) is checked on its own.

Negatives: a typed program with `g`'s record but `f`'s code changed at a point of `main` fails
`sameAt`; an environment where `main`'s callee `g` has the original's (smaller) domain is not
`C.domR`.
-/
namespace RelTests.ReplaceMainSafe
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceSafeRV64
open NoCompiler.Rel.Replace.Safe
open RelTests.ReplaceMain RelTests.ReplaceMainCtx

/-- The candidate's typed program: the new `f` and `g`, the original `main`. -/
def progR : List Typed.Fn := [Right.fn_f, Right.fn_g, Left.fn_main]

theorem main_same : Left.fn_main.sameAt cL cR = true := by decide +kernel

theorem env_ok : Typed.Prog.checkEnv [] progR = true := by decide +kernel

theorem progR_ok : Typed.Prog.check cR [] progR = true := by
  refine Typed.Prog.check_iff.2 ⟨?_, env_ok⟩
  intro f hf
  simp only [progR, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact F.chkR
  · exact G.chkR
  · exact Typed.Fn.check_of_same (mainFacts main_ok).chk main_same

/-- `main` is in the candidate's environment with the candidate's domain. -/
theorem main_env : (Left.fn_main.entry, Left.fn_main.sig, C.domR) ∈ Typed.Prog.env [] progR := by
  decide +kernel

/-- **Safety and total equivalence of the candidate.** -/
theorem replace_main_safe {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp} {s0 : State}
    (he : Entry C.domL Left.fn_main.entry s0) (hR0 : ¬ C.domR.mem (s0.reg 1))
    (hpre : (Left.fn_main.sig.spec T).pre a s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C rets (deadZ 16 0 s0) (JT C cL rs [] [] 16 Left.fn_main T a s0)) s0 s0 ∧
    SafeS (stepOf cR) (Step cR ((Left.fn_main.sig.spec T).perm a s0)) (inDom C.domR) s0 ∧
    FaultFreeS (stepOf cR) (inDom C.domR) s0 ∧
    Core.Exec (stepOf cR) (inDom C.domR) ((Left.fn_main.sig.spec T).Done a s0) s0 :=
  safe_equiv ctx_ok main_ok tables det_R progR_ok main_env he hR0 hpre

#print axioms replace_main_safe

/-! Negatives -/

/-- A candidate image that changes `main`'s fourth instruction (`li s1, 2` → `li s1, 3`): the
    original's typing of `main` does not carry over. -/
example : Left.fn_main.sameAt cL
    ⟨0x11120#64, #[0xff010113#32, 0x00113423#32, 0x00913023#32, 0x00300493#32, 0x020000ef#32,
      0x024000ef#32, 0xfff48493#32, 0xfe049ae3#32, 0x00013483#32, 0x00813083#32, 0x01010113#32,
      0x00008067#32, 0x00a50533#32, 0x00008067#32, 0x00150513#32, 0x00250513#32,
      0x00008067#32]⟩ = false := by decide +kernel

/-- With the original's `g` record (8 bytes), `main`'s domain is not the candidate's. -/
example : (Left.fn_main.entry, Left.fn_main.sig, C.domR) ∉
    Typed.Prog.env [] [Right.fn_f, Left.fn_g, Left.fn_main] := by decide +kernel

/-- The original's `g` record is not a typing of the candidate's `g` (different code). -/
example : Left.fn_g.check cR = false := by decide +kernel

end RelTests.ReplaceMainSafe
