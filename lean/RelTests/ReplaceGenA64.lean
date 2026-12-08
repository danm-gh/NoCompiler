import RelTests.A64Basic
import NoCompiler.Rel.Replacement.Checker.Gen

/-!
The split-entry adapter `Rel.Gen.checkWith_sound_split` instantiated on AArch64
(`A64.Rel.sym_sound`), with the certificate of `RelTests/A64Basic` (sumL vs sumR). The right entry
`t` is any state with the left one's registers and further state at the right entry
(`SplitEntry`; this certificate is not split-entry, so its memory is the left one's).
-/
namespace RelTests.ReplaceGenA64
open NoCompiler NoCompiler.Rel NoCompiler.A64.Rel RelTests.A64Basic

theorem sum_split {s t l r : Arm64.State}
    (hpc : mach.pc s = 0x210120) (hlive : mach.live s) (hxi : mach.xinit s)
    (hretL : ¬ mach.inDom DL (mach.retPc (mach.reg s isa.ra)))
    (hretR : ¬ mach.inDom DR (mach.retPc (mach.reg s isa.ra)))
    (hretOk : mach.retOk (mach.reg s isa.ra)) (ht : Gen.SplitEntry (M := mach) X 0x210148 s t)
    (hpre : Gen.PreSplit (M := mach) X s t)
    (runL : Core.Run (mach.step code) (mach.inD DL) s l)
    (runR : Core.Run (mach.step code) (mach.inD DR) t r) :
    Gen.FinalFrom (M := mach) A64.preservedRegs isa X.outs X.zone s l r (mach.mem t) :=
  Gen.checkWith_sound_split sym_sound (decArithWith_sound (refutesT_sound X.table X.search)) chk
    hpc hlive hxi hretL hretR hretOk ht hpre runL runR

end RelTests.ReplaceGenA64
