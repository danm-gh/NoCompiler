import NoCompiler.Rel.Checker.Soundness

/-! # `sep` in certificates (docs/implementation/relational-checker.md)

`sep A, LA, B, LB` is three entry facts: the byte ranges `[A, A+LA)` and `[B, B+LB)` do not wrap,
and one ends before the other starts. The terms below are what `nocompiler equiv cert to-lean` writes for `sep a0, 8, a1, 8` and
`sep a0, 8, a1 + 8, 8`. The left function stores through `a0` and then loads through `a1`; the
right one loads first. They agree exactly when the two doublewords do not overlap: with the fact
the load passes the store (`resolveP`), and the theorem has the fact as its precondition.
-/

namespace RelTests.CertSep
open NoCompiler NoCompiler.Rel

/-- `sd a2, 0(a0); ld a0, 0(a1); ret` -/
def storeLoad : Code := ⟨0x1000#64, #[0x00c53023#32, 0x0005b503#32, 0x00008067#32]⟩
def Dsl : Dom := [(0x1000, 12)]
/-- `ld a3, 0(a1); sd a2, 0(a0); mv a0, a3; ret` -/
def loadStore : Code := ⟨0x2000#64, #[0x0005b683#32, 0x00c53023#32, 0x00068513#32, 0x00008067#32]⟩
def Dls : Dom := [(0x2000, 16)]

/-- `sep a0, 8, a1, 8`: neither range wraps, and one ends before the other starts -/
def sepFacts : List Tm := [((.bnot (.br .bltu (.rop .add (.var 10) (.lit 0x8#64)) (.var 10))) : Tm), ((.bnot (.br .bltu (.rop .add (.var 11) (.lit 0x8#64)) (.var 11))) : Tm), ((.ite (.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.lit 0x8#64)))) (.blit true) (.bnot (.br .bltu (.var 10) (.rop .add (.var 11) (.lit 0x8#64))))) : Tm)]
/-- `sep a0, 8, a1 + 8, 8`: a range that misses the load -/
def sepOff : List Tm := [((.bnot (.br .bltu (.rop .add (.var 10) (.lit 0x8#64)) (.var 10))) : Tm), ((.bnot (.br .bltu (.rop .add (.rop .add (.var 11) (.lit 0x8#64)) (.lit 0x8#64)) (.rop .add (.var 11) (.lit 0x8#64)))) : Tm), ((.ite (.bnot (.br .bltu (.rop .add (.var 11) (.lit 0x8#64)) (.rop .add (.var 10) (.lit 0x8#64)))) (.blit true) (.bnot (.br .bltu (.var 10) (.rop .add (.rop .add (.var 11) (.lit 0x8#64)) (.lit 0x8#64))))) : Tm)]

def X : Cert := { outs := [10], zone := 0, pre := sepFacts }

theorem store_load : check storeLoad Dsl 0x1000 loadStore Dls 0x2000 X = true := by decide +kernel

/-- The precondition of the theorem is the `sep` facts. -/
theorem store_load_equiv :
    PartialEquiv storeLoad Dsl 0x1000 loadStore Dls 0x2000 X.Pre X.obs :=
  check_sound store_load

-- Rejections, evaluated (`#guard`, as in `DagRegions`).
/- Without `sep` the load does not pass the store. -/
#guard check storeLoad Dsl 0x1000 loadStore Dls 0x2000 { X with pre := [] } = false
/- A `sep` that does not cover the load does not help. -/
#guard check storeLoad Dsl 0x1000 loadStore Dls 0x2000 { X with pre := sepOff } = false

end RelTests.CertSep
