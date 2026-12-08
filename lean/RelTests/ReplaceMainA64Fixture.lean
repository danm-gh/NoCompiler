import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Prog

/-! Exported by `nocompiler safe check --export-lean` (AArch64). The record is a hint:
    `A64.Fn.check` re-checks it against the decoded image. -/

namespace RelTests.ReplaceMainA64.Left
open NoCompiler NoCompiler.A64
open NoCompiler.Typed (Sig TokEnv rangeAll_succ rangeAll_zero)

/-- `main` (Safe) -/
def sig_main : Sig := { params := [], inRegs := [], borrow := [], take := [], pre := .tt, outVars := [], outRegs := [], give := [], post := .tt, stack := 0, exits := .mayExit }

/-- `bump` (Safe) -/
def sig_bump : Sig := { params := [0], inRegs := [(0, ⟨0, [(1, 0)]⟩)], borrow := [], take := [], pre := .tt, outVars := [1], outRegs := [(0, ⟨0, [(1, 1)]⟩)], give := [], post := .tt, stack := 0 }

/-- `helper` (Safe) -/
def sig_helper : Sig := { params := [2], inRegs := [(0, ⟨0, [(1, 2)]⟩)], borrow := [], take := [], pre := .tt, outVars := [3], outRegs := [(0, ⟨0, [(1, 3)]⟩)], give := [], post := .tt, stack := 0 }

def facts_main_0 : List NoCompiler.Typed.Constr := ((.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩)) :: ((.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 16)]⟩)) :: ((.dvd 16 ⟨0, [(1, 16)]⟩)) :: ((.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩)) :: []
def ty_main_0 : Ty := { regs := [(31, ⟨0, [(1, 16)]⟩)], facts := facts_main_0 }

def ty_main_1 : Ty := { regs := [(0, ⟨5, []⟩), (31, ⟨0, [(1, 16)]⟩)], facts := facts_main_0 }

def ty_main_2 : Ty := { regs := [], facts := [] }

def ty_main_3 : Ty := { regs := [(8, ⟨93, []⟩)], facts := [] }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `main`: section .text offset 0x210120, 4 instructions -/
def fn_main : Fn where
  sig := sig_main
  entry := 0x210120#64
  size := 4
  regVar := [(30, 4), (19, 5), (20, 6), (21, 7), (22, 8), (23, 9), (24, 10), (25, 11), (26, 12), (27, 13), (28, 14), (29, 15), (31, 16)]
  loops := []
  fresh := 17
  callees := [(0x210130#64, sig_bump)]
  types := [
    (0, ty_main_0),
    (1, ty_main_1),
    (2, ty_main_2),
    (3, ty_main_3)]

def facts_bump_0 : List NoCompiler.Typed.Constr := ((.le ⟨0, []⟩ ⟨0, [(1, 30)]⟩)) :: ((.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 30)]⟩)) :: ((.dvd 16 ⟨0, [(1, 30)]⟩)) :: ((.le ⟨0, []⟩ ⟨0, [(1, 30)]⟩)) :: []
def ty_bump_0 : Ty := { regs := [(0, ⟨0, [(1, 0)]⟩), (19, ⟨0, [(1, 19)]⟩), (20, ⟨0, [(1, 20)]⟩), (21, ⟨0, [(1, 21)]⟩), (22, ⟨0, [(1, 22)]⟩), (23, ⟨0, [(1, 23)]⟩), (24, ⟨0, [(1, 24)]⟩), (25, ⟨0, [(1, 25)]⟩), (26, ⟨0, [(1, 26)]⟩), (27, ⟨0, [(1, 27)]⟩), (28, ⟨0, [(1, 28)]⟩), (29, ⟨0, [(1, 29)]⟩), (30, ⟨0, [(1, 18)]⟩), (31, ⟨0, [(1, 30)]⟩)], facts := facts_bump_0 }

def ty_bump_1 : Ty := { regs := [(0, ⟨0, [(2, 0)]⟩), (19, ⟨0, [(1, 19)]⟩), (20, ⟨0, [(1, 20)]⟩), (21, ⟨0, [(1, 21)]⟩), (22, ⟨0, [(1, 22)]⟩), (23, ⟨0, [(1, 23)]⟩), (24, ⟨0, [(1, 24)]⟩), (25, ⟨0, [(1, 25)]⟩), (26, ⟨0, [(1, 26)]⟩), (27, ⟨0, [(1, 27)]⟩), (28, ⟨0, [(1, 28)]⟩), (29, ⟨0, [(1, 29)]⟩), (30, ⟨0, [(1, 18)]⟩), (31, ⟨0, [(1, 30)]⟩)], facts := facts_bump_0 }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `bump`: section .text offset 0x210130, 2 instructions -/
def fn_bump : Fn where
  sig := sig_bump
  entry := 0x210130#64
  size := 2
  regVar := [(30, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (31, 30)]
  loops := []
  fresh := 31
  callees := [(0x210138#64, sig_helper)]
  types := [
    (0, ty_bump_0),
    (1, ty_bump_1)]

def facts_helper_0 : List NoCompiler.Typed.Constr := ((.le ⟨0, []⟩ ⟨0, [(1, 44)]⟩)) :: ((.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 44)]⟩)) :: ((.dvd 16 ⟨0, [(1, 44)]⟩)) :: ((.le ⟨0, []⟩ ⟨0, [(1, 44)]⟩)) :: []
def ty_helper_0 : Ty := { regs := [(19, ⟨0, [(1, 33)]⟩), (20, ⟨0, [(1, 34)]⟩), (21, ⟨0, [(1, 35)]⟩), (22, ⟨0, [(1, 36)]⟩), (23, ⟨0, [(1, 37)]⟩), (24, ⟨0, [(1, 38)]⟩), (25, ⟨0, [(1, 39)]⟩), (26, ⟨0, [(1, 40)]⟩), (27, ⟨0, [(1, 41)]⟩), (28, ⟨0, [(1, 42)]⟩), (29, ⟨0, [(1, 43)]⟩), (30, ⟨0, [(1, 32)]⟩), (31, ⟨0, [(1, 44)]⟩)], facts := facts_helper_0 }

def ty_helper_1 : Ty := { regs := [(0, ⟨0, [(1, 45)]⟩), (19, ⟨0, [(1, 33)]⟩), (20, ⟨0, [(1, 34)]⟩), (21, ⟨0, [(1, 35)]⟩), (22, ⟨0, [(1, 36)]⟩), (23, ⟨0, [(1, 37)]⟩), (24, ⟨0, [(1, 38)]⟩), (25, ⟨0, [(1, 39)]⟩), (26, ⟨0, [(1, 40)]⟩), (27, ⟨0, [(1, 41)]⟩), (28, ⟨0, [(1, 42)]⟩), (29, ⟨0, [(1, 43)]⟩), (30, ⟨0, [(1, 32)]⟩), (31, ⟨0, [(1, 44)]⟩)], facts := facts_helper_0 }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `helper`: section .text offset 0x210138, 2 instructions -/
def fn_helper : Fn where
  sig := sig_helper
  entry := 0x210138#64
  size := 2
  regVar := [(30, 32), (19, 33), (20, 34), (21, 35), (22, 36), (23, 37), (24, 38), (25, 39), (26, 40), (27, 41), (28, 42), (29, 43), (31, 44)]
  loops := []
  fresh := 45
  types := [
    (0, ty_helper_0),
    (1, ty_helper_1)]

def code : Code := ⟨0x210120#64, #[0xd28000a0#32, 0x94000003#32, 0xd2800ba8#32, 0xd4000001#32, 0x8b000000#32, 0x14000001#32, 0x91000400#32, 0xd65f03c0#32]⟩

/-- The external callees (declared by signature only), assumed to meet them. -/
def ext : Lib := []

/-- The checked functions, callees first. -/
def prog : List Fn := [fn_helper, fn_bump, fn_main]

end RelTests.ReplaceMainA64.Left


/-! Exported by `nocompiler safe check --export-lean` (AArch64). The record is a hint:
    `A64.Fn.check` re-checks it against the decoded image. -/

namespace RelTests.ReplaceMainA64.Right
open NoCompiler NoCompiler.A64
open NoCompiler.Typed (Sig TokEnv rangeAll_succ rangeAll_zero)

/-- `main` (Safe) -/
def sig_main : Sig := { params := [], inRegs := [], borrow := [], take := [], pre := .tt, outVars := [], outRegs := [], give := [], post := .tt, stack := 0, exits := .mayExit }

/-- `bump` (Safe) -/
def sig_bump : Sig := { params := [0], inRegs := [(0, ⟨0, [(1, 0)]⟩)], borrow := [], take := [], pre := .tt, outVars := [1], outRegs := [(0, ⟨0, [(1, 1)]⟩)], give := [], post := .tt, stack := 0 }

/-- `helper` (Safe) -/
def sig_helper : Sig := { params := [2], inRegs := [(0, ⟨0, [(1, 2)]⟩)], borrow := [], take := [], pre := .tt, outVars := [3], outRegs := [(0, ⟨0, [(1, 3)]⟩)], give := [], post := .tt, stack := 0 }

def facts_main_0 : List NoCompiler.Typed.Constr := ((.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩)) :: ((.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 16)]⟩)) :: ((.dvd 16 ⟨0, [(1, 16)]⟩)) :: ((.le ⟨0, []⟩ ⟨0, [(1, 16)]⟩)) :: []
def ty_main_0 : Ty := { regs := [(31, ⟨0, [(1, 16)]⟩)], facts := facts_main_0 }

def ty_main_1 : Ty := { regs := [(0, ⟨5, []⟩), (31, ⟨0, [(1, 16)]⟩)], facts := facts_main_0 }

def ty_main_2 : Ty := { regs := [], facts := [] }

def ty_main_3 : Ty := { regs := [(8, ⟨93, []⟩)], facts := [] }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `main`: section .text offset 0x210120, 4 instructions -/
def fn_main : Fn where
  sig := sig_main
  entry := 0x210120#64
  size := 4
  regVar := [(30, 4), (19, 5), (20, 6), (21, 7), (22, 8), (23, 9), (24, 10), (25, 11), (26, 12), (27, 13), (28, 14), (29, 15), (31, 16)]
  loops := []
  fresh := 17
  callees := [(0x210130#64, sig_bump)]
  types := [
    (0, ty_main_0),
    (1, ty_main_1),
    (2, ty_main_2),
    (3, ty_main_3)]

def facts_bump_0 : List NoCompiler.Typed.Constr := ((.le ⟨0, []⟩ ⟨0, [(1, 30)]⟩)) :: ((.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 30)]⟩)) :: ((.dvd 16 ⟨0, [(1, 30)]⟩)) :: ((.le ⟨0, []⟩ ⟨0, [(1, 30)]⟩)) :: []
def ty_bump_0 : Ty := { regs := [(0, ⟨0, [(1, 0)]⟩), (19, ⟨0, [(1, 19)]⟩), (20, ⟨0, [(1, 20)]⟩), (21, ⟨0, [(1, 21)]⟩), (22, ⟨0, [(1, 22)]⟩), (23, ⟨0, [(1, 23)]⟩), (24, ⟨0, [(1, 24)]⟩), (25, ⟨0, [(1, 25)]⟩), (26, ⟨0, [(1, 26)]⟩), (27, ⟨0, [(1, 27)]⟩), (28, ⟨0, [(1, 28)]⟩), (29, ⟨0, [(1, 29)]⟩), (30, ⟨0, [(1, 18)]⟩), (31, ⟨0, [(1, 30)]⟩)], facts := facts_bump_0 }

def ty_bump_1 : Ty := { regs := [(0, ⟨0, [(2, 0)]⟩), (19, ⟨0, [(1, 19)]⟩), (20, ⟨0, [(1, 20)]⟩), (21, ⟨0, [(1, 21)]⟩), (22, ⟨0, [(1, 22)]⟩), (23, ⟨0, [(1, 23)]⟩), (24, ⟨0, [(1, 24)]⟩), (25, ⟨0, [(1, 25)]⟩), (26, ⟨0, [(1, 26)]⟩), (27, ⟨0, [(1, 27)]⟩), (28, ⟨0, [(1, 28)]⟩), (29, ⟨0, [(1, 29)]⟩), (30, ⟨0, [(1, 18)]⟩), (31, ⟨0, [(1, 30)]⟩)], facts := facts_bump_0 }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `bump`: section .text offset 0x210130, 2 instructions -/
def fn_bump : Fn where
  sig := sig_bump
  entry := 0x210130#64
  size := 2
  regVar := [(30, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (31, 30)]
  loops := []
  fresh := 31
  callees := [(0x210138#64, sig_helper)]
  types := [
    (0, ty_bump_0),
    (1, ty_bump_1)]

def facts_helper_0 : List NoCompiler.Typed.Constr := ((.le ⟨0, []⟩ ⟨0, [(1, 44)]⟩)) :: ((.le ⟨0, []⟩ ⟨18446744073709551615, [(-1, 44)]⟩)) :: ((.dvd 16 ⟨0, [(1, 44)]⟩)) :: ((.le ⟨0, []⟩ ⟨0, [(1, 44)]⟩)) :: []
def ty_helper_0 : Ty := { regs := [(19, ⟨0, [(1, 33)]⟩), (20, ⟨0, [(1, 34)]⟩), (21, ⟨0, [(1, 35)]⟩), (22, ⟨0, [(1, 36)]⟩), (23, ⟨0, [(1, 37)]⟩), (24, ⟨0, [(1, 38)]⟩), (25, ⟨0, [(1, 39)]⟩), (26, ⟨0, [(1, 40)]⟩), (27, ⟨0, [(1, 41)]⟩), (28, ⟨0, [(1, 42)]⟩), (29, ⟨0, [(1, 43)]⟩), (30, ⟨0, [(1, 32)]⟩), (31, ⟨0, [(1, 44)]⟩)], facts := facts_helper_0 }

def ty_helper_1 : Ty := { regs := [(0, ⟨0, [(1, 45)]⟩), (19, ⟨0, [(1, 33)]⟩), (20, ⟨0, [(1, 34)]⟩), (21, ⟨0, [(1, 35)]⟩), (22, ⟨0, [(1, 36)]⟩), (23, ⟨0, [(1, 37)]⟩), (24, ⟨0, [(1, 38)]⟩), (25, ⟨0, [(1, 39)]⟩), (26, ⟨0, [(1, 40)]⟩), (27, ⟨0, [(1, 41)]⟩), (28, ⟨0, [(1, 42)]⟩), (29, ⟨0, [(1, 43)]⟩), (30, ⟨0, [(1, 32)]⟩), (31, ⟨0, [(1, 44)]⟩)], facts := facts_helper_0 }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `helper`: section .text offset 0x210138, 2 instructions -/
def fn_helper : Fn where
  sig := sig_helper
  entry := 0x210138#64
  size := 2
  regVar := [(30, 32), (19, 33), (20, 34), (21, 35), (22, 36), (23, 37), (24, 38), (25, 39), (26, 40), (27, 41), (28, 42), (29, 43), (31, 44)]
  loops := []
  fresh := 45
  types := [
    (0, ty_helper_0),
    (1, ty_helper_1)]

def code : Code := ⟨0x210120#64, #[0xd28000a0#32, 0x94000003#32, 0xd2800ba8#32, 0xd4000001#32, 0xd37ff800#32, 0x14000001#32, 0x91000400#32, 0xd65f03c0#32]⟩

/-- The external callees (declared by signature only), assumed to meet them. -/
def ext : Lib := []

/-- The checked functions, callees first. -/
def prog : List Fn := [fn_helper, fn_bump, fn_main]

end RelTests.ReplaceMainA64.Right
