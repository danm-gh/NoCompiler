import NoCompiler.ISA.Armv7EM.Rel.Main

/-!
# ARMv7E-M relational checker with goals proved by hand

`checkVH`: `checkV` (refutations from the table, `TableOk` checked apart) where the conditions in
`hs : HandRefs` (literal lists no environment satisfies, proved in Lean: `HandOk hs`) are also
refuted, as RV64's `Rel.checkVH` (`decH`). `nocompiler_equiv X assuming hs` uses it on ARMv7E-M
(`Tactic/Armv7EM.lean`).
-/
namespace NoCompiler.Armv7em.Rel
open NoCompiler.Rel

def checkVH (prof : Profile) (cL : Code) (DL : Dom32) (eL : Addr32)
    (cR : Code) (DR : Dom32) (eR : Addr32) (X : Cert) (hs : HandRefs) : Bool :=
  Rel.Gen.checkWith (isa prof) (decH hs (refutesV X.table)) keepRegs
    cL DL (eL.zeroExtend 64) cR DR (eR.zeroExtend 64) X

theorem checkVH_sound {prof : Profile} {cL cR : Code} {DL DR : Dom32} {eL eR : Addr32} {X : Cert}
    {hs : HandRefs} (h : checkVH prof cL DL eL cR DR eR X hs = true) (ht : TableOk X.table)
    (hh : HandOk hs) : PartialEquiv prof cL DL eL cR DR eR (Pre prof X) (obsOf X) :=
  checkWith_sound (decH_sound hh (refutesV_sound ht)) h

end NoCompiler.Armv7em.Rel
