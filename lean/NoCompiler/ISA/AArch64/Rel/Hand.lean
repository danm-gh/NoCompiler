import NoCompiler.ISA.AArch64.Rel.Main

/-!
# AArch64 relational checker with goals proved by hand

`checkVH`: `checkV` (refutations from the table, `TableOk` checked apart) where the conditions in
`hs : HandRefs` (literal lists no environment satisfies, proved in Lean: `HandOk hs`) are also
refuted, as RV64's `Rel.checkVH` (`decH`). `nocompiler_equiv X assuming hs` uses it on AArch64
(`Tactic/AArch64.lean`).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel

def checkVH (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word) (X : Cert)
    (hs : HandRefs) : Bool :=
  Rel.Gen.checkWith isa (decH hs (refutesV X.table)) preservedRegs cL DL eL cR DR eR X

theorem checkVH_sound {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert} {hs : HandRefs}
    (h : checkVH cL DL eL cR DR eR X hs = true) (ht : TableOk X.table) (hh : HandOk hs) :
    PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X) :=
  checkWith_sound (decH_sound hh (refutesV_sound ht)) h

end NoCompiler.A64.Rel
