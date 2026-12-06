import RelTests.L4Main
import NoCompiler.Rel.ReplaceInPlaceRV64

/-!
# L4, in place, with untyped shared code (RV64 static `ET_EXEC`)

The files of `RelTests/L4Main` (`examples/deploy/rv64-main_{l,r}.elf`: `main` calls `f` and `g`
in a loop; the files differ only in `f`'s and `g`'s bytes [0x11150, 0x11164)), with `main`
treated as untyped shared code (the shape of person: no typed certificate outside the replaced
regions; `main`'s typed certificate is not used). Composed, all checked by the kernel:
- L2: each file's code image is in the Linux loader's initial memory (`L4Main.loadedL`, `loadedR`);
- the shared code by the context table `CU` (`ctxOkU`), `main`'s `ret` a dynamic jump (`dyns`);
- the regions by their typed and rel certificates (`mainOkU`);
- the two processes start from their own initial states, equal but for memory in the replaced
  bytes (`ReplaceInPlaceRV64.refine_inplace`, from `Linux.coupled_inplace`); the results are
  equal but for memory there.

This closes the gap noted in `L4Main` (L3 stated for one start state). The statement is
conditional (docs/implementation/replacement-notes.md §10): H-total, H-entry, H-sp (`sp` stays in
`[0x20000, 2^64 - 4096)`, above the code, at the shared states) and H-dyn (`main`'s `ret` lands
on a valid point) are hypotheses about the original's run; H-jt, H-fp, H-sys and H-miss (from
H-sp, `spLoadB`) are discharged by Bool checks.
-/
set_option maxRecDepth 100000

namespace RelTests.L4InPlace
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceUntypedRV64 NoCompiler.Rel.ReplaceInPlaceRV64
open RelTests.ReplaceMainCtx (cL cR eF eG rs tables)
open RelTests.L4Main (elfL elfR same loadedL loadedR)

/-- `main`'s points but its `ret` (0x1114c), a dynamic jump; the known `ra` at `f` and `g`. -/
def CU : CtxCertU where
  pcs := (List.range 11).map fun k => 0x11120 + BitVec.ofNat 64 (4 * k)
  agr := fun _ _ => true
  ra := fun q => if q == eF then some 0x11134 else if q == eG then some 0x11138 else none
  entry := fun q => q == eF || q == eG || q == 0x1114c
  domL := [(0x11120, 48), (0x11150, 8), (0x11158, 8)]
  domR := [(0x11120, 48), (0x11150, 8), (0x11158, 12)]
  dyns := [0x1114c]

theorem ctx_ok : ctxOkU CU cL cR = true := by decide +kernel

theorem main_ok : mainOkU CU cL cR rs [] [] 0x11120 = true := by decide +kernel

theorem entries : ∀ q, CU.entry q = true → (∃ x ∈ rs, x.1.entry = q) ∨ q ∈ CU.dyns := by
  intro q hq
  simp only [CU, Bool.or_eq_true, beq_iff_eq] at hq
  rcases hq with (h | h) | h <;> subst h
  · exact .inl ⟨_, List.mem_cons_self, rfl⟩
  · exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · exact .inr List.mem_cons_self

theorem det_R : Core.Det (stepOf cR) (inDom CU.domR) :=
  RelTests.ReplaceRV64Facts.det_of (RelTests.ReplaceRV64Facts.noEcallB_sound (by decide +kernel))

theorem no_fp : noFpB rs = true := by decide +kernel

theorem entry_main : elfL.entry = 0x11120 := by decide +kernel

/-- `main`'s loads (`ld s1, 0(sp)`, `ld ra, 8(sp)`) miss `f`'s and `g`'s bytes for every `sp` in
    `[0x20000, 2^64 - 4096)` (`spLoadB`). -/
theorem miss_ok : CU.pcs.all (loadMissSB 0x11150 0x11164 0x20000 (2 ^ 64 - 4096) CU cL) = true := by
  decide +kernel

/-- **L4, in place, untyped shared code.** For coupled handoffs of the two files with the same
    auxiliary vector: both code images are loaded, and every run of the original from the left
    process's initial state `sL` is matched by the candidate's from the right process's initial
    state `sR`, the results equal but for memory in `f`'s and `g`'s bytes, under H-total,
    H-entry, H-sp (`sp` in `[0x20000, 2^64 - 4096)` at the shared states) and H-dyn on the
    original's run from `sL`. -/
theorem l4_inplace {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary) (T : Typed.TokEnv)
    (htot : Core.Exec (stepOf cL) (inDom CU.domL) (fun _ => True)
      (LinuxRV64.initial elfL inL chL))
    (hentry : EntryHyp stepOf CU cL rs T (LinuxRV64.initial elfL inL chL))
    (hsp : SpHyp stepOf CU cL 0x20000 (2 ^ 64 - 4096) (LinuxRV64.initial elfL inL chL))
    (hdyn : DynHyp stepOf CU cL (LinuxRV64.initial elfL inL chL)) :
    cL.Loaded (LinuxRV64.initial elfL inL chL).mem ∧
    cR.Loaded (LinuxRV64.initial elfR inR chR).mem ∧
    Core.TotalRefine (stepOf cL) (stepOf cR) (inDom CU.domL) (inDom CU.domR)
      (InvZ CU (codeZone 0x11150 0x11164)
        (ReachedK stepOf CU cL (LinuxRV64.initial elfL inL chL)))
      (LinuxRV64.initial elfL inL chL) (LinuxRV64.initial elfR inR chR) :=
  ⟨loadedL inL chL.toLayout, loadedR inR chR.toLayout,
    refine_inplace machOf ctx_ok main_ok tables entries det_R T h same aux entry_main htot hentry
      (fun _ _ _ _ _ _ h _ => absurd rfl h) (missHyp_of_sp_all hsp miss_ok) (fpHyp_of_noFp no_fp)
      (sysHyp_of_noEcall (by decide +kernel)) hdyn⟩

#print axioms l4_inplace

/-! Negatives -/

/-- A stack range that reaches down into the code: `main`'s frame loads are not discharged. -/
example : CU.pcs.all (loadMissSB 0x11150 0x11164 0x11000 (2 ^ 64 - 4096) CU cL) = false := by
  decide +kernel

/-- The zone without `g`'s last word: the files are not equal outside it. -/
example : elfL.sameOutside elfR 0x11150 0x11160 = false := by decide +kernel

/-- `main`'s `ret` covered instead of a dynamic jump: no target declared, the context check
    fails. -/
def CU12 : CtxCertU :=
  { CU with pcs := (List.range 12).map (fun k => 0x11120 + BitVec.ofNat 64 (4 * k)), dyns := [] }

example : ctxOkU CU12 cL cR = false := by
  decide +kernel

end RelTests.L4InPlace
