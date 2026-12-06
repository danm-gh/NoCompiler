import RelTests.ReplaceMainCtx
import NoCompiler.Deployment.InPlace
import NoCompiler.Deployment.L2

/-!
# L4, first example (RV64 static `ET_EXEC`): the typed `main` with `f`, `g` replaced, as ELF files

`examples/deploy/rv64-main_{l,r}.elf` are `examples/rel/replace_main_{l,r}.s` linked at the
addresses of the L3 certificates (`layout-main.ld`: `.text` at 0x11120, padded to 0x50 bytes in
both files). Composed, all checked by the kernel:
- L2 binding: each file's code image (`ReplaceMainCtx.cL`, `.cR`) is in the Linux loader's initial
  memory for every input and layout (`rvLinux_loaded`, no hypothesis);
- in place: outside `f` and `g` ([0x11150, 0x11164)) the files are the same (`Elf.sameOutside`);
- L4 entry: coupled handoffs (`Linux.Coupled`, the same auxv) start with equal registers and `pc`
  and memories equal outside [0x11150, 0x11164) (`coupled_inplace`);
- L3: A's whole-program `replace_main` at the left process's initial state.

Not yet composed: L3 is stated for both machines started in one state, while the right process's
memory differs from the left's in the replaced code bytes. Closing that needs an L3 whose memory
agreement excludes the replaced bytes (coord.md, B->A).
-/
set_option maxRecDepth 100000

namespace RelTests.L4Main
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open RelTests.ReplaceMainCtx (C rs)

def bytesL : ByteArray := elf_file "../../examples/deploy/rv64-main_l.elf"
def bytesR : ByteArray := elf_file "../../examples/deploy/rv64-main_r.elf"
def elfL : Elf := (parseElf 243 bytesL).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩
def elfR : Elf := (parseElf 243 bytesR).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩

theorem parsedL : parseElf 243 bytesL = some elfL := Image.eq_some_getD (by decide +kernel)
theorem parsedR : parseElf 243 bytesR = some elfR := Image.eq_some_getD (by decide +kernel)

/-- L2: the code images of the L3 theorem are what the files deliver (Linux model). -/
theorem loadedL (input : Linux.Input) (layout : Linux.Layout) :
    ReplaceMainCtx.cL.Loaded (Linux.memory elfL input layout) :=
  Image.rvLinux_loaded (by decide +kernel) input layout
theorem loadedR (input : Linux.Input) (layout : Linux.Layout) :
    ReplaceMainCtx.cR.Loaded (Linux.memory elfR input layout) :=
  Image.rvLinux_loaded (by decide +kernel) input layout

/-- In place: the files differ only in `f` and `g`. -/
theorem same : elfL.sameOutside elfR 0x11150 0x11164 = true := by decide +kernel

-- a region that leaves out g's last word (the candidate's `ret` at 0x11160) is not in place
example : elfL.sameOutside elfR 0x11150 0x11160 = false := by decide +kernel

-- the files start at `main`, the entry of the L3 theorem
example : elfL.entry = ReplaceMain.Left.fn_main.entry := by decide +kernel

/-- **L4, first example.** For coupled handoffs of the two files with the same auxiliary vector,
    and `main`'s entry contract at the left process's initial state `sL`: both code images are
    loaded, the right process's initial state `sR` equals `sL` except in the bytes of `f` and `g`,
    and from `sL` the candidate program totally refines the original (`replace_main`). -/
theorem l4_main {inL inR : Linux.Input} {chL chR : LinuxRV64.Choice}
    (h : Linux.Coupled inL inR chL chR) (aux : chL.auxiliary = chR.auxiliary)
    {T : Typed.TokEnv} {a : Typed.Val × Typed.TokFp}
    (he : Entry C.domL ReplaceMain.Left.fn_main.entry (LinuxRV64.initial elfL inL chL))
    (hR0 : ¬ C.domR.mem ((LinuxRV64.initial elfL inL chL).reg 1))
    (hpre : (ReplaceMain.Left.fn_main.sig.spec T).pre a (LinuxRV64.initial elfL inL chL)) :
    ReplaceMainCtx.cL.Loaded (LinuxRV64.initial elfL inL chL).mem ∧
    ReplaceMainCtx.cR.Loaded (LinuxRV64.initial elfR inR chR).mem ∧
    (LinuxRV64.initial elfR inR chR).regs = (LinuxRV64.initial elfL inL chL).regs ∧
    (LinuxRV64.initial elfR inR chR).pc = (LinuxRV64.initial elfL inL chL).pc ∧
    (∀ x : Word, inRegion 0x11150 0x11164 x.toNat = false →
      (LinuxRV64.initial elfR inR chR).mem x = (LinuxRV64.initial elfL inL chL).mem x) ∧
    Core.TotalRefine (stepOf ReplaceMainCtx.cL) (stepOf ReplaceMainCtx.cR) (inDom C.domL)
      (inDom C.domR)
      (InvT C ReplaceMainCtx.rets (deadZ 16 0 (LinuxRV64.initial elfL inL chL))
        (JT C ReplaceMainCtx.cL rs [] [] 16 ReplaceMain.Left.fn_main T a
          (LinuxRV64.initial elfL inL chL)))
      (LinuxRV64.initial elfL inL chL) (LinuxRV64.initial elfL inL chL) := by
  obtain ⟨hr, hpc, hm⟩ := Linux.coupled_inplace h same aux
  exact ⟨loadedL inL chL.toLayout, loadedR inR chR.toLayout, hr.symm, hpc.symm,
    fun x hx => (hm x hx).symm, ReplaceMainCtx.replace_main he hR0 hpre⟩

#print axioms l4_main

end RelTests.L4Main
