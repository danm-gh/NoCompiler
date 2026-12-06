import RelTests.ReplaceZone
import RelTests.ReplaceRV64Facts
import NoCompiler.Rel.ReplaceCtxTypedRV64

/-!
Whole-program replacement with a stack zone: `examples/rel/replace_zone_{l,r}.s`. The candidate
`f` spills its argument 16 bytes below the caller's `sp`, where the original leaves memory alone.
The two programs' memories then differ in the dead zone below `main`'s frame (`deadZ 16 16 s0`),
which `main` never reads (`loadsB`: its loads are from `sp` upward, at depth ≤ 16). The region's
certificate has entry zone and result zone 16. Every piece is a `decide +kernel` Bool check.
-/
namespace RelTests.ReplaceZoneCtx
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open RelTests.ReplaceZone

abbrev cL : Code := F.codeL
abbrev cR : Code := F.codeR

def eF : Word := 0x1114c

/-- `main`'s eleven points; `ra` after `jal f` (0x11130). -/
def C : CtxCert where
  pcs := (List.range 11).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun q => if q == eF then some 0x11134 else none
  entry := fun q => q == eF
  domL := [(0x11120, 44), (0x1114c, 8)]
  domR := [(0x11120, 44), (0x1114c, 24)]

def rets : List Word := [0x11148]

def rs : List (Typed.Fn × Typed.Fn × Cert) := [(F.fnL, F.fnR, F.cert)]

theorem ctx_ok : ctxOkT C (fun _ => true) rets cL cR = true := by decide +kernel

theorem main_ok : mainOk C cL cR rs [] 16 16 Left.fn_main rets = true := by decide +kernel

theorem hout : ∀ q, ¬ C.domL.mem q → AgreeRV64.sub (C.agr q) (fun _ => true) = true ∧ C.ra q = none := by
  intro q hq
  refine ⟨(by decide +kernel : AgreeRV64.sub (fun _ => true) (fun _ => true) = true), ?_⟩
  have h1 : q ≠ eF := fun e => hq (e ▸ by decide +kernel)
  simp [C, h1]

theorem tables : ∀ x ∈ rs, TableOk x.2.2.table := by
  intro x hx
  simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact F.tab_ok

theorem det_R : Core.Det (stepOf cR) (inDom C.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

/-- **Whole-program total refinement with a stack zone**: the results agree everywhere but the
    16 dead bytes below `main`'s frame. -/
theorem replace_zone {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp} {s0 : State}
    (he : Entry C.domL Left.fn_main.entry s0) (hR0 : ¬ C.domR.mem (s0.reg 1))
    (hpre : (Left.fn_main.sig.spec T).pre a s0) :
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom C.domL) (inDom C.domR)
      (InvT C (deadZ 16 16 s0) (JT C cL rs [] 16 Left.fn_main T a s0)) s0 s0 :=
  wholeRefine ctx_ok hout main_ok tables det_R he hR0 hpre

/-! Negatives (cases.toml `walk-read-in-zone`, `lean-replace-zone`). -/

def setWord (c : Code) (k : Nat) (w : BitVec 32) : Code := ⟨c.base, c.words.set! k w⟩

/-- `main` reads the zone: `ld s1, -8(sp)` in place of `ld s1, 0(sp)` (after the calls). -/
example : loadsB (setWord cL 7 0xff813483) Left.fn_main 16 = false := by decide +kernel

/-- The region's certificate without the zone (`--zone 0`): it does not fit the zone `16`. -/
example : regionFitsZ C 16 F.fnL F.fnR { F.cert with zone := 0 } = false := by decide +kernel

/-- The zone not declared (`N = 0`): the region's zone-16 certificate does not fit. -/
example : mainOk C cL cR rs [] 16 0 Left.fn_main rets = false := by decide +kernel

end RelTests.ReplaceZoneCtx
