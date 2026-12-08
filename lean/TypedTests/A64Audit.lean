import NoCompiler.ISA.AArch64.Typed.Checker.Soundness
/-! Soundness audit of the AArch64 rules (audit E-24, as RISC-V's `SoundnessAudit.lean`): the
    record of `tests/typed/corpus/a64/o1_set.s` (a store with a `uxtw` index, exported by
    `nocompiler safe check --image … --export-lean`) is accepted, and each wrong variant of the
    contract, the record or the code is rejected by the Lean checker itself. -/
open NoCompiler NoCompiler.A64
open NoCompiler.Typed (IExpr Constr Sig TokEnv)

namespace TypedTests.A64Audit

/-- `set` (Safe) -/
def sig_set : Sig := { params := [0, 1, 2, 3], inRegs := [(0, ⟨0, [(1, 0)]⟩), (1, ⟨0, [(1, 1)]⟩), (2, ⟨0, [(1, 3)]⟩)], borrow := [{ cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 0)]⟩, len := ⟨0, [(4, 2)]⟩, mode := .rw, heap := false, fields := [] } }, outFields := [] }], take := [], pre := (.and (.dvd 4294967296 ⟨0, [(1, 1), (-1, 2)]⟩) (.and (.le ⟨0, []⟩ ⟨0, [(1, 2)]⟩) (.le ⟨0, []⟩ ⟨4294967295, [(-1, 2)]⟩))), outVars := [], outRegs := [], give := [], post := .tt, stack := 0 }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `set`: section .text offset 0x210120, 4 instructions -/
def fn_set : Fn where
  sig := sig_set
  entry := 0x210120#64
  size := 4
  regVar := [(30, 4), (19, 5), (20, 6), (21, 7), (22, 8), (23, 9), (24, 10), (25, 11), (26, 12), (27, 13), (28, 14), (29, 15), (31, 16)]
  loops := []
  fresh := 17
  types := [
    (0, { regs := [(0, ⟨0, [(1, 0)]⟩), (1, ⟨0, [(1, 1)]⟩), (2, ⟨0, [(1, 3)]⟩), (19, ⟨0, [(1, 5)]⟩), (20, ⟨0, [(1, 6)]⟩), (21, ⟨0, [(1, 7)]⟩), (22, ⟨0, [(1, 8)]⟩), (23, ⟨0, [(1, 9)]⟩), (24, ⟨0, [(1, 10)]⟩), (25, ⟨0, [(1, 11)]⟩), (26, ⟨0, [(1, 12)]⟩), (27, ⟨0, [(1, 13)]⟩), (28, ⟨0, [(1, 14)]⟩), (29, ⟨0, [(1, 15)]⟩), (30, ⟨0, [(1, 4)]⟩), (31, ⟨0, [(1, 16)]⟩)], facts := [(.dvd 4294967296 ⟨0, [(1, 1), (-1, 2)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 2)]⟩), (.le ⟨0, []⟩ ⟨4294967295, [(-1, 2)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 16)]⟩), (.dvd 16 ⟨0, [(1, 16)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩)] }),
    (1, { regs := [(0, ⟨0, [(1, 0)]⟩), (2, ⟨0, [(1, 3)]⟩), (19, ⟨0, [(1, 5)]⟩), (20, ⟨0, [(1, 6)]⟩), (21, ⟨0, [(1, 7)]⟩), (22, ⟨0, [(1, 8)]⟩), (23, ⟨0, [(1, 9)]⟩), (24, ⟨0, [(1, 10)]⟩), (25, ⟨0, [(1, 11)]⟩), (26, ⟨0, [(1, 12)]⟩), (27, ⟨0, [(1, 13)]⟩), (28, ⟨0, [(1, 14)]⟩), (29, ⟨0, [(1, 15)]⟩), (30, ⟨0, [(1, 4)]⟩), (31, ⟨0, [(1, 16)]⟩)], facts := [(.dvd 4294967296 ⟨0, [(1, 1), (-1, 2)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 2)]⟩), (.le ⟨0, []⟩ ⟨4294967295, [(-1, 2)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 16)]⟩), (.dvd 16 ⟨0, [(1, 16)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩)], flags := some { sub := true, a := ⟨0, [(1, 3)]⟩, b := ⟨0, [(1, 1)]⟩, w32 := true } }),
    (2, { regs := [(0, ⟨0, [(1, 0)]⟩), (2, ⟨0, [(1, 3)]⟩), (19, ⟨0, [(1, 5)]⟩), (20, ⟨0, [(1, 6)]⟩), (21, ⟨0, [(1, 7)]⟩), (22, ⟨0, [(1, 8)]⟩), (23, ⟨0, [(1, 9)]⟩), (24, ⟨0, [(1, 10)]⟩), (25, ⟨0, [(1, 11)]⟩), (26, ⟨0, [(1, 12)]⟩), (27, ⟨0, [(1, 13)]⟩), (28, ⟨0, [(1, 14)]⟩), (29, ⟨0, [(1, 15)]⟩), (30, ⟨0, [(1, 4)]⟩), (31, ⟨0, [(1, 16)]⟩)], facts := [(.le ⟨0, []⟩ ⟨0, [(1, 17)]⟩), (.le ⟨0, []⟩ ⟨4294967295, [(-1, 17)]⟩), (.dvd 4294967296 ⟨0, [(1, 3), (-1, 17)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 18)]⟩), (.le ⟨0, []⟩ ⟨4294967295, [(-1, 18)]⟩), (.dvd 4294967296 ⟨0, [(1, 1), (-1, 18)]⟩), (.not (.le ⟨0, []⟩ ⟨0, [(1, 17), (-1, 18)]⟩)), (.dvd 4294967296 ⟨0, [(1, 1), (-1, 2)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 2)]⟩), (.le ⟨0, []⟩ ⟨4294967295, [(-1, 2)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 16)]⟩), (.dvd 16 ⟨0, [(1, 16)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩)] }),
    (3, { regs := [(19, ⟨0, [(1, 5)]⟩), (20, ⟨0, [(1, 6)]⟩), (21, ⟨0, [(1, 7)]⟩), (22, ⟨0, [(1, 8)]⟩), (23, ⟨0, [(1, 9)]⟩), (24, ⟨0, [(1, 10)]⟩), (25, ⟨0, [(1, 11)]⟩), (26, ⟨0, [(1, 12)]⟩), (27, ⟨0, [(1, 13)]⟩), (28, ⟨0, [(1, 14)]⟩), (29, ⟨0, [(1, 15)]⟩), (30, ⟨0, [(1, 4)]⟩), (31, ⟨0, [(1, 16)]⟩)], facts := [(.le ⟨0, []⟩ ⟨0, [(1, 18)]⟩), (.le ⟨0, []⟩ ⟨4294967295, [(-1, 18)]⟩), (.dvd 4294967296 ⟨0, [(1, 1), (-1, 18)]⟩), (.dvd 4294967296 ⟨0, [(1, 1), (-1, 2)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 2)]⟩), (.le ⟨0, []⟩ ⟨4294967295, [(-1, 2)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 16)]⟩), (.dvd 16 ⟨0, [(1, 16)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩)] })]

def code : Code := ⟨0x210120#64, #[0x6b01005f#32, 0x54000042#32, 0xb8225803#32, 0xd65f03c0#32]⟩


/-- Accepted (checked by the kernel). -/
theorem set_checked : fn_set.check code = true := by decide +kernel

/-- The buffer borrowed read-only: the store is not allowed. -/
def roSig : Sig := { sig_set with borrow := sig_set.borrow.map fun b =>
  { b with cap := { b.cap with kind := match b.cap.kind with
    | .bytes x => .bytes { x with mode := .ro } | k => k } } }
example : ({ fn_set with sig := roSig } : Fn).check code = false := by decide +kernel

/-- The buffer one element short: `p[n − 1]` is outside it. -/
def shortSig : Sig := { sig_set with borrow := sig_set.borrow.map fun b =>
  { b with cap := { b.cap with kind := match b.cap.kind with
    | .bytes x => .bytes { x with len := x.len.add (.lit (-4)) } | k => k } } }
example : ({ fn_set with sig := shortSig } : Fn).check code = false := by decide +kernel

/-- `b.hi` in place of `b.hs` (the code changed, the record not): `i = n` reaches the store. -/
def codeHi : Code := ⟨0x210120#64, #[0x6b01005f#32, 0x54000048#32, 0xb8225803#32, 0xd65f03c0#32]⟩
example : fn_set.check codeHi = false := by decide +kernel

/-- A record that claims what the code does not give (ρ = 0 at the return). -/
def fnWrong : Fn := { fn_set with types := fn_set.types.map fun (k, S) =>
  (k, if k = 3 then S.addFacts [.eq (.var 0) (.lit 0)] else S) }
example : fnWrong.check code = false := by decide +kernel

end TypedTests.A64Audit
