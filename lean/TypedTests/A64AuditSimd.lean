import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Prog

/-! Soundness audit of the AArch64 SIMD/FP data-processing rule (A-11, audit E-24): the record of
    `pc` in `tests/typed/corpus/a64/o3_simd_scalar.s` (`fmov d0, x0; cnt; uaddlv; fmov w0, s0`)
    is accepted, and rejected when the code writes v8 (callee-saved low half) and returns without
    restoring it (with the record unmarked or marked), when the record
    claims the general register a SIMD instruction writes keeps a value, and for an encoding
    upstream decodes but does not model. -/

namespace TypedTests.A64AuditSimd
open NoCompiler NoCompiler.A64
open NoCompiler.Typed (Sig TokEnv)

/-- `pc` (Safe) -/
def sig_pc : Sig := { params := [0], inRegs := [(0, ⟨0, [(1, 0)]⟩)], borrow := [], take := [], pre := .tt, outVars := [1], outRegs := [(0, ⟨0, [(1, 1)]⟩)], give := [], post := .tt, stack := 0 }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `pc`: section .text offset 0x210120, 8 instructions -/
def fn_pc : Fn where
  sig := sig_pc
  entry := 0x210120#64
  size := 8
  regVar := [(30, 8), (19, 9), (20, 10), (21, 11), (22, 12), (23, 13), (24, 14), (25, 15), (26, 16), (27, 17), (28, 18), (29, 19), (31, 20)]
  loops := []
  fresh := 21
  types := [
    (0, { regs := [(19, ⟨0, [(1, 9)]⟩), (20, ⟨0, [(1, 10)]⟩), (21, ⟨0, [(1, 11)]⟩), (22, ⟨0, [(1, 12)]⟩), (23, ⟨0, [(1, 13)]⟩), (24, ⟨0, [(1, 14)]⟩), (25, ⟨0, [(1, 15)]⟩), (26, ⟨0, [(1, 16)]⟩), (27, ⟨0, [(1, 17)]⟩), (28, ⟨0, [(1, 18)]⟩), (29, ⟨0, [(1, 19)]⟩), (30, ⟨0, [(1, 8)]⟩), (31, ⟨0, [(1, 20)]⟩)], facts := [(.le ⟨0, []⟩ ⟨0, [(1, 20)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 20)]⟩), (.dvd 16 ⟨0, [(1, 20)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 20)]⟩)] }),
    (1, { regs := [(19, ⟨0, [(1, 9)]⟩), (20, ⟨0, [(1, 10)]⟩), (21, ⟨0, [(1, 11)]⟩), (22, ⟨0, [(1, 12)]⟩), (23, ⟨0, [(1, 13)]⟩), (24, ⟨0, [(1, 14)]⟩), (25, ⟨0, [(1, 15)]⟩), (26, ⟨0, [(1, 16)]⟩), (27, ⟨0, [(1, 17)]⟩), (28, ⟨0, [(1, 18)]⟩), (29, ⟨0, [(1, 19)]⟩), (30, ⟨0, [(1, 8)]⟩), (31, ⟨0, [(1, 20)]⟩)], facts := [(.le ⟨0, []⟩ ⟨0, [(1, 20)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 20)]⟩), (.dvd 16 ⟨0, [(1, 20)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 20)]⟩)] }),
    (2, { regs := [(19, ⟨0, [(1, 9)]⟩), (20, ⟨0, [(1, 10)]⟩), (21, ⟨0, [(1, 11)]⟩), (22, ⟨0, [(1, 12)]⟩), (23, ⟨0, [(1, 13)]⟩), (24, ⟨0, [(1, 14)]⟩), (25, ⟨0, [(1, 15)]⟩), (26, ⟨0, [(1, 16)]⟩), (27, ⟨0, [(1, 17)]⟩), (28, ⟨0, [(1, 18)]⟩), (29, ⟨0, [(1, 19)]⟩), (30, ⟨0, [(1, 8)]⟩), (31, ⟨0, [(1, 20)]⟩)], facts := [(.le ⟨0, []⟩ ⟨0, [(1, 20)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 20)]⟩), (.dvd 16 ⟨0, [(1, 20)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 20)]⟩)] }),
    (3, { regs := [(19, ⟨0, [(1, 9)]⟩), (20, ⟨0, [(1, 10)]⟩), (21, ⟨0, [(1, 11)]⟩), (22, ⟨0, [(1, 12)]⟩), (23, ⟨0, [(1, 13)]⟩), (24, ⟨0, [(1, 14)]⟩), (25, ⟨0, [(1, 15)]⟩), (26, ⟨0, [(1, 16)]⟩), (27, ⟨0, [(1, 17)]⟩), (28, ⟨0, [(1, 18)]⟩), (29, ⟨0, [(1, 19)]⟩), (30, ⟨0, [(1, 8)]⟩), (31, ⟨0, [(1, 20)]⟩)], facts := [(.le ⟨0, []⟩ ⟨0, [(1, 20)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 20)]⟩), (.dvd 16 ⟨0, [(1, 20)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 20)]⟩)] }),
    (4, { regs := [(0, ⟨0, [(1, 21)]⟩), (19, ⟨0, [(1, 9)]⟩), (20, ⟨0, [(1, 10)]⟩), (21, ⟨0, [(1, 11)]⟩), (22, ⟨0, [(1, 12)]⟩), (23, ⟨0, [(1, 13)]⟩), (24, ⟨0, [(1, 14)]⟩), (25, ⟨0, [(1, 15)]⟩), (26, ⟨0, [(1, 16)]⟩), (27, ⟨0, [(1, 17)]⟩), (28, ⟨0, [(1, 18)]⟩), (29, ⟨0, [(1, 19)]⟩), (30, ⟨0, [(1, 8)]⟩), (31, ⟨0, [(1, 20)]⟩)], facts := [(.le ⟨0, []⟩ ⟨0, [(1, 20)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 20)]⟩), (.dvd 16 ⟨0, [(1, 20)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 20)]⟩)] })]

def code : Code := ⟨0x210120#64, #[0x9e670000#32, 0x0e205800#32, 0x2e303800#32, 0x1e260000#32, 0xd65f03c0#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0x1e212000#32, 0x1a9f57e0#32, 0xd65f03c0#32, 0xd503201f#32, 0x9e620000#32, 0x9e620021#32, 0x1e611800#32, 0x9e780000#32, 0xd65f03c0#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0xdac00c00#32, 0xd65f03c0#32]⟩

theorem pc_checked : fn_pc.check code = true := by decide +kernel

/-- `fmov d8, x0`: writes v8. -/
def code8 : Code := ⟨code.base, code.words.set! 0 0x9e670008#32⟩
example : fn_pc.check code8 = false := by decide +kernel

/-- The same with a record that marks v8 after the write: the return finds it not restored. -/
def fn_pc8 : Fn :=
  { fn_pc with types := fn_pc.types.map fun (k, t) => (k, if k = 0 then t else { t with vdirty := [8] }) }
example : fn_pc8.check code8 = false := by decide +kernel

/-- The record says x0 is still the argument after `fmov w0, s0`. -/
def keepSig : Sig := { sig_pc with outVars := [], outRegs := [(0, ⟨0, [(1, 0)]⟩)] }
example : ({ fn_pc with sig := keepSig } : Fn).check code = false := by decide +kernel

/-- Upstream reads 6f00fc90 (unallocated: modified immediate with o2 = 1) as `simdImmShift`;
    the profile gives it no step. -/
def codeU : Code := ⟨code.base, code.words.set! 1 0x6f00fc90#32⟩
example : fn_pc.check codeU = false := by decide +kernel

end TypedTests.A64AuditSimd
