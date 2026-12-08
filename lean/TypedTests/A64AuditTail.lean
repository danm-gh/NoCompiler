import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Prog

/-! Soundness audit of the AArch64 tail-call rule (A-8, audit E-24): the record of
    `tests/typed/corpus/a64/o2_tail.s` (`b put` with the frame given back) is accepted, and wrong
    variants of the callee's contract and of the caller's are rejected by the Lean checker. -/

namespace TypedTests.A64AuditTail
open NoCompiler NoCompiler.A64
open NoCompiler.Typed (Sig TokEnv)

/-- `put` (assumed) -/
def sig_put : Sig := { params := [0], inRegs := [(0, ⟨0, [(1, 0)]⟩)], borrow := [], take := [], pre := .tt, outVars := [], outRegs := [], give := [], post := .tt, stack := 0 }

/-- `put1` (Safe) -/
def sig_put1 : Sig := { params := [1], inRegs := [(0, ⟨0, [(1, 1)]⟩)], borrow := [], take := [], pre := .tt, outVars := [], outRegs := [], give := [], post := .tt, stack := 0 }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `put1`: section .text offset 0x210124, 2 instructions -/
def fn_put1 : Fn where
  sig := sig_put1
  entry := 0x210124#64
  size := 2
  regVar := [(30, 2), (19, 3), (20, 4), (21, 5), (22, 6), (23, 7), (24, 8), (25, 9), (26, 10), (27, 11), (28, 12), (29, 13), (31, 14)]
  loops := []
  fresh := 15
  callees := [(0x210120#64, sig_put)]
  types := [
    (0, { regs := [(0, ⟨0, [(1, 1)]⟩), (19, ⟨0, [(1, 3)]⟩), (20, ⟨0, [(1, 4)]⟩), (21, ⟨0, [(1, 5)]⟩), (22, ⟨0, [(1, 6)]⟩), (23, ⟨0, [(1, 7)]⟩), (24, ⟨0, [(1, 8)]⟩), (25, ⟨0, [(1, 9)]⟩), (26, ⟨0, [(1, 10)]⟩), (27, ⟨0, [(1, 11)]⟩), (28, ⟨0, [(1, 12)]⟩), (29, ⟨0, [(1, 13)]⟩), (30, ⟨0, [(1, 2)]⟩), (31, ⟨0, [(1, 14)]⟩)], facts := [(.le ⟨0, []⟩ ⟨0, [(1, 14)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 14)]⟩), (.dvd 16 ⟨0, [(1, 14)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 14)]⟩)] }),
    (1, { regs := [(0, ⟨1, [(1, 1)]⟩), (19, ⟨0, [(1, 3)]⟩), (20, ⟨0, [(1, 4)]⟩), (21, ⟨0, [(1, 5)]⟩), (22, ⟨0, [(1, 6)]⟩), (23, ⟨0, [(1, 7)]⟩), (24, ⟨0, [(1, 8)]⟩), (25, ⟨0, [(1, 9)]⟩), (26, ⟨0, [(1, 10)]⟩), (27, ⟨0, [(1, 11)]⟩), (28, ⟨0, [(1, 12)]⟩), (29, ⟨0, [(1, 13)]⟩), (30, ⟨0, [(1, 2)]⟩), (31, ⟨0, [(1, 14)]⟩)], facts := [(.le ⟨0, []⟩ ⟨0, [(1, 14)]⟩), (.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 14)]⟩), (.dvd 16 ⟨0, [(1, 14)]⟩), (.le ⟨0, []⟩ ⟨0, [(1, 14)]⟩)] })]

def code : Code := ⟨0x210120#64, #[0xd65f03c0#32, 0x91000400#32, 0x17fffffe#32]⟩

/-- The external callees (declared by signature only), assumed to meet them. -/
def ext : Lib := [(0x210120#64, sig_put, [(0x210120#64, 4)])]

/-- The checked functions, callees first. -/
def prog : List Fn := [fn_put1]



theorem put1_checked : fn_put1.check code = true := by decide +kernel

/-- The callee may use stack, the caller has none. -/
example : ({ fn_put1 with callees := [(0x210120#64, { sig_put with stack := 16 })] } : Fn).check code = false := by
  decide +kernel

/-- The caller promises x0 = c + 1, which the callee does not give. -/
def outSig : Sig := { sig_put1 with outVars := [], outRegs := [(0, ⟨1, [(1, 1)]⟩)] }
example : ({ fn_put1 with sig := outSig } : Fn).check code = false := by decide +kernel

end TypedTests.A64AuditTail
