-- Typed ARMv7-M (Profile.base) memory-safety specs for CMSIS-DSP / CMSIS-NN kernels
-- compiled in `cmsis-cortex-m4-O2.elf` (`fixtures/armv7em/cmsis/build.sh`).
open NoCompiler.Typed (Sig IExpr Constr)

def regVar : List (Reg4 × Typed.Var) :=
  [(14, 20), (4, 21), (5, 22), (6, 23), (7, 24), (8, 25), (9, 26), (10, 27), (11, 28), (13, 29)]

def kept : List (Reg4 × IExpr) := regVar.map fun (r, v) => (r, .var v)

def x (i : Typed.Var) : IExpr := .var i
def lit (c : Int) : IExpr := .lit c

def bytesCap (base len : IExpr) (mode : Typed.Mode) : Typed.Borrow :=
  ⟨⟨.tt, .bytes ⟨base, len, mode, false, []⟩⟩, []⟩

-- 1. arm_copy_q31(pSrc=r0, pDst=r1, blockSize=r2) at 0x8000000
def sigCopyQ31 : Sig :=
  { params := [0, 1, 2],
    inRegs := [(0, x 0), (1, x 1), (2, x 2)],
    borrow := [bytesCap (x 0) ((x 2).smul 4) .ro, bytesCap (x 1) ((x 2).smul 4) .rw],
    pre := .and (.dvd 4 (x 0)) (.dvd 4 (x 1)) }

def invCopyQ31 : List Constr :=
  [sigCopyQ31.pre, .le (lit 1) (x 10), .le (x 10) (x 2),
   .eq (x 11) (((x 0).add (lit (-4))).add (((x 2).sub (x 10)).smul 4)),
   .eq (x 12) (((x 1).add (lit (-4))).add (((x 2).sub (x 10)).smul 4))]

def fn_arm_copy_q31 : Fn :=
  let cmp0 : Option Flags32 := some { sub := true, a := x 2, b := lit 0 }
  let subs1 : Option Flags32 := some { sub := true, a := x 10, b := lit 1 }
  let args := [(0, x 0), (1, x 1), (2, x 2)]
  { sig := sigCopyQ31, entry := 0x8000000#32, regVar, fresh := 30
    offsets := [0, 2, 4, 6, 8, 10, 12, 16, 18, 22, 24, 26]
    loops := [{ head := 6, last := 9, vars := [10, 11, 12], meas := x 10 }]
    types :=
      [{ regs := kept ++ args, facts := [sigCopyQ31.pre] },
       { regs := kept ++ args, facts := [sigCopyQ31.pre], flags := cmp0 },
       { regs := kept ++ args, facts := [sigCopyQ31.pre], flags := cmp0, it := 0x08#8 },
       { regs := kept ++ args, facts := [sigCopyQ31.pre, .le (lit 1) (x 2)] },
       { regs := kept ++ [(0, x 0), (1, (x 1).add (lit (-4))), (2, x 2)],
         facts := [sigCopyQ31.pre, .le (lit 1) (x 2)] },
       { regs := kept ++ [(0, (x 0).add (lit (-4))), (1, (x 1).add (lit (-4))), (2, x 2)],
         facts := [sigCopyQ31.pre, .le (lit 1) (x 2)] },
       { regs := kept ++ [(0, x 11), (1, x 12), (2, x 10)], facts := invCopyQ31 },
       { regs := kept ++ [(0, (x 11).add (lit 4)), (1, x 12), (2, x 10), (3, x 13)],
         facts := invCopyQ31 },
       { regs := kept ++ [(0, (x 11).add (lit 4)), (1, x 12), (2, (x 10).sub (lit 1)), (3, x 13)],
         facts := invCopyQ31, flags := subs1 },
       { regs := kept ++ [(0, (x 11).add (lit 4)), (1, (x 12).add (lit 4)), (2, (x 10).sub (lit 1))],
         facts := invCopyQ31, flags := subs1 },
       { regs := kept }].zipIdx.map fun (S, k) => (k, S) }

-- 2. arm_fill_q31(value=r0, pDst=r1, blockSize=r2) at 0x800001a
def sigFillQ31 : Sig :=
  { params := [0, 1, 2],
    inRegs := [(0, x 0), (1, x 1), (2, x 2)],
    borrow := [bytesCap (x 1) ((x 2).smul 4) .rw],
    pre := .dvd 4 (x 1) }

def invFillQ31 : List Constr :=
  [.dvd 4 (x 1), .le (lit 1) (x 10), .le (x 10) (x 2),
   .eq (x 12) (((x 1).add (lit (-4))).add (((x 2).sub (x 10)).smul 4))]

def fn_arm_fill_q31 : Fn :=
  let cmp0 : Option Flags32 := some { sub := true, a := x 2, b := lit 0 }
  let subs1 : Option Flags32 := some { sub := true, a := x 10, b := lit 1 }
  let args := [(0, x 0), (1, x 1), (2, x 2)]
  { sig := sigFillQ31, entry := 0x800001a#32, regVar, fresh := 30
    offsets := [0, 2, 4, 6, 8, 10, 12, 16, 18, 20]
    loops := [{ head := 5, last := 7, vars := [10, 12], meas := x 10 }]
    types :=
      [{ regs := kept ++ args, facts := [.dvd 4 (x 1)] },
       { regs := kept ++ args, facts := [.dvd 4 (x 1)], flags := cmp0 },
       { regs := kept ++ args, facts := [.dvd 4 (x 1)], flags := cmp0, it := 0x08#8 },
       { regs := kept ++ args, facts := [.dvd 4 (x 1), .le (lit 1) (x 2)] },
       { regs := kept ++ [(0, x 0), (1, (x 1).add (lit (-4))), (2, x 2)],
         facts := [.dvd 4 (x 1), .le (lit 1) (x 2)] },
       { regs := kept ++ [(0, x 0), (1, x 12), (2, x 10)], facts := invFillQ31 },
       { regs := kept ++ [(0, x 0), (1, x 12), (2, (x 10).sub (lit 1))],
         facts := invFillQ31, flags := subs1 },
       { regs := kept ++ [(0, x 0), (1, (x 12).add (lit 4)), (2, (x 10).sub (lit 1))],
         facts := invFillQ31, flags := subs1 },
       { regs := kept }].zipIdx.map fun (S, k) => (k, S) }

-- 3. arm_relu_q7(data=r0, size=r1) at 0x8000112 (CMSIS-NN)
def sigReluQ7 : Sig :=
  { params := [0, 1],
    inRegs := [(0, x 0), (1, x 1)],
    borrow := [bytesCap (x 0) (x 1) .rw],
    pre := .tt }

def invReluQ7 : List Constr :=
  [.le (lit 1) (x 10), .le (x 10) (x 1),
   .eq (x 11) ((x 0).add ((x 1).sub (x 10)))]

def fn_arm_relu_q7 : Fn :=
  let cmp0 : Option Flags32 := some { sub := true, a := x 1, b := lit 0 }
  let subs1 : Option Flags32 := some { sub := true, a := x 10, b := lit 1 }
  let args := [(0, x 0), (1, x 1)]
  { sig := sigReluQ7, entry := 0x8000112#32, regVar, fresh := 30
    offsets := [0, 2, 4, 6, 8, 10, 14, 18, 20, 22, 24, 28, 30, 32]
    loops := [{ head := 5, last := 11, vars := [10, 11], meas := x 10 }]
    types :=
      [{ regs := kept ++ args },
       { regs := kept ++ args, flags := cmp0 },
       { regs := kept ++ args, flags := cmp0, it := 0x08#8 },
       { regs := kept ++ args, facts := [.le (lit 1) (x 1)] },
       { regs := kept ++ [(0, x 0), (1, x 1), (2, lit 0)], facts := [.le (lit 1) (x 1)] },
       { regs := kept ++ [(0, x 11), (1, x 10), (2, lit 0)], facts := invReluQ7 },
       { regs := kept ++ [(0, x 11), (1, x 10), (2, lit 0)], facts := invReluQ7 },
       { regs := kept ++ [(0, x 11), (1, x 10), (2, lit 0)], facts := invReluQ7 },
       { regs := kept ++ [(0, x 11), (1, x 10), (2, lit 0)], facts := invReluQ7, it := 0xd8#8 },
       { regs := kept ++ [(0, x 11), (1, x 10), (2, lit 0)], facts := invReluQ7 },
       { regs := kept ++ [(0, x 11), (1, (x 10).sub (lit 1)), (2, lit 0)],
         facts := invReluQ7, flags := subs1 },
       { regs := kept ++ [(0, (x 11).add (lit 1)), (1, (x 10).sub (lit 1)), (2, lit 0)],
         facts := invReluQ7, flags := subs1 },
       { regs := kept }].zipIdx.map fun (S, k) => (k, S) }

-- 4. arm_q7_to_q15(pSrc=r0, pDst=r1, blockSize=r2) at 0x8000152
def sigQ7ToQ15 : Sig :=
  { params := [0, 1, 2],
    inRegs := [(0, x 0), (1, x 1), (2, x 2)],
    borrow := [bytesCap (x 0) (x 2) .ro, bytesCap (x 1) ((x 2).smul 2) .rw],
    pre := .dvd 2 (x 1) }

def invQ7ToQ15 : List Constr :=
  [.dvd 2 (x 1), .le (lit 1) (x 10), .le (x 10) (x 2),
   .eq (x 11) (((x 0).add (lit (-1))).add ((x 2).sub (x 10))),
   .eq (x 12) (((x 1).add (lit (-2))).add (((x 2).sub (x 10)).smul 2))]

def fn_arm_q7_to_q15 : Fn :=
  let cmp0 : Option Flags32 := some { sub := true, a := x 2, b := lit 0 }
  let subs1 : Option Flags32 := some { sub := true, a := x 10, b := lit 1 }
  let args := [(0, x 0), (1, x 1), (2, x 2)]
  { sig := sigQ7ToQ15, entry := 0x8000152#32, regVar, fresh := 30
    offsets := [0, 2, 4, 6, 8, 10, 14, 16, 20, 24, 26, 28]
    loops := [{ head := 5, last := 9, vars := [10, 11, 12], meas := x 10 }]
    types :=
      [{ regs := kept ++ args, facts := [.dvd 2 (x 1)] },
       { regs := kept ++ args, facts := [.dvd 2 (x 1)], flags := cmp0 },
       { regs := kept ++ args, facts := [.dvd 2 (x 1)], flags := cmp0, it := 0x08#8 },
       { regs := kept ++ args, facts := [.dvd 2 (x 1), .le (lit 1) (x 2)] },
       { regs := kept ++ [(0, x 0), (1, (x 1).add (lit (-2))), (2, x 2)],
         facts := [.dvd 2 (x 1), .le (lit 1) (x 2)] },
       { regs := kept ++ [(0, x 11), (1, x 12), (2, x 10)], facts := invQ7ToQ15 },
       { regs := kept ++ [(0, (x 11).add (lit 1)), (1, x 12), (2, x 10), (3, x 13)],
         facts := invQ7ToQ15 },
       { regs := kept ++ [(0, (x 11).add (lit 1)), (1, x 12), (2, (x 10).sub (lit 1)), (3, x 13)],
         facts := invQ7ToQ15, flags := subs1 },
       { regs := kept ++ [(0, (x 11).add (lit 1)), (1, x 12), (2, (x 10).sub (lit 1))],
         facts := invQ7ToQ15, flags := subs1 },
       { regs := kept ++ [(0, (x 11).add (lit 1)), (1, (x 12).add (lit 2)), (2, (x 10).sub (lit 1))],
         facts := invQ7ToQ15, flags := subs1 },
       { regs := kept }].zipIdx.map fun (S, k) => (k, S) }
