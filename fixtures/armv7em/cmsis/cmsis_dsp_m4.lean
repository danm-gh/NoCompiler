-- Typed ARMv7E-M (Profile.withDsp) memory-safety specs for CMSIS-DSP scalar intrinsics
-- compiled in `cmsis-cortex-m4-O2.elf` (`fixtures/armv7em/cmsis/build.sh`).
-- Profile.withDsp
open NoCompiler.Typed (Sig IExpr Constr)

def regVar : List (Reg4 × Typed.Var) :=
  [(14, 2), (4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 8), (10, 9), (11, 10), (13, 11)]

def kept : List (Reg4 × IExpr) := regVar.map fun (r, v) => (r, .var v)
def v (x : Typed.Var) : IExpr := .var x

def sigDsp (args : List (Reg × IExpr)) : Sig :=
  { params := [0, 1], inRegs := args, outVars := [12], outRegs := [(0, v 12)] }

def fn_cmsis_qadd : Fn where
  sig := sigDsp [(0, v 0), (1, v 1)]
  entry := 0x8000190#32
  offsets := [0, 4, 6]
  regVar := regVar
  fresh := 13
  types :=
    [(0, { regs := kept ++ [(0, v 0), (1, v 1)] }),
     (1, { regs := kept ++ [(0, v 13)] })]

def fn_cmsis_smlabb : Fn where
  sig := sigDsp [(1, v 0), (2, v 1)]
  entry := 0x8000196#32
  offsets := [0, 4, 6]
  regVar := regVar
  fresh := 13
  types :=
    [(0, { regs := kept ++ [(1, v 0), (2, v 1)] }),
     (1, { regs := kept ++ [(0, v 13)] })]
