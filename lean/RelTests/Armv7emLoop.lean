import RelTests.Elf.CortexM4Kernels
import RelTests.Elf.CortexM7Kernels
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness

/-!
Typed loops on the linked ARMv7E-M ELFs (`fixtures/armv7em`, `sum_words` and `fill_words`,
clang -O2 with unrolling disabled), checked by `Fn.check` and lifted to `Meets` (memory safety,
termination, preserved registers) by `Fn.check_sound`.

* `sum_words(p, n)` (M4 0x800004c, 24 bytes; M7 0x800004c, 22 bytes): `cbz r1` to an early
  `movs r0, #0; bx lr`, then `subs r2, r0, #4` and the loop `ldr r3, [r2, #4]!; subs r1, #1;
  add r0, r3; bne`. The M4 build pads the loop head to 4 bytes with a `nop`, so the two records
  differ in layout. Borrows `4n` bytes read-only at `p`.
* `fill_words(p, n, v)` (M4 0x8000064, M7 0x8000062, 18 bytes each): `cmp r1, #0; it eq;
  bxeq lr` (a return inside an IT block), then `subs r0, #4` and the loop `subs r1, #1;
  str r2, [r0, #4]!; bne`. Borrows `4n` bytes read-write at `p`.

Loop invariant (both): the remaining count `m` is in `r1`, `1 ≤ m ≤ n`, and the pointer before
the pre-indexed access is `p - 4 + 4(n - m)`; the measure is `m`. `n` is bounded by the borrow
(`p + 4n ≤ 2^32`), which is what makes the `subs`/`bne` facts exact.

Negative cases: a borrow one word short, a read-only destination, no alignment precondition,
no loop declaration (the back edge has no measure), a measure that does not decrease, a
too-weak invariant, and the M4 record against the M7 layout.
-/
namespace RelTests.Armv7emLoop
open NoCompiler NoCompiler.Armv7em
open NoCompiler.Typed (Sig IExpr Constr)

/-- `lr`, `r4`..`r11`, `sp` ↦ entry variables 20..29 (params use 0..2). -/
def regVar : List (Reg4 × Typed.Var) :=
  [(14, 20), (4, 21), (5, 22), (6, 23), (7, 24), (8, 25), (9, 26), (10, 27), (11, 28), (13, 29)]

def kept : List (Reg4 × IExpr) := regVar.map fun (r, v) => (r, .var v)

def x (i : Typed.Var) : IExpr := .var i
def lit (c : Int) : IExpr := .lit c

/-- Parameters: `p = 0`, `n = 1`, `v = 2`. Loop variables: remaining `m = 10`, accumulator
    `acc = 11`, pointer `q = 12`; `13` names the loaded word. Result of `sum_words`: `3`. -/
def p : IExpr := x 0
def n : IExpr := x 1
def m : IExpr := x 10
def acc : IExpr := x 11
def q : IExpr := x 12

def aligned : Constr := .dvd 4 p

/-- `4n` bytes at `p`. -/
def words (len : IExpr := n.smul 4) (mode : Typed.Mode) : Typed.Borrow :=
  ⟨⟨.tt, .bytes ⟨p, len, mode, false, []⟩⟩, []⟩

/-- Loop facts: `1 ≤ m ≤ n` and `q = p - 4 + 4(n - m)`. -/
def inv : List Constr :=
  [aligned, .le (lit 1) m, .le m n, .eq q ((p.add (lit (-4))).add ((n.sub m).smul 4))]

def subs1 : Option Flags32 := some { sub := true, a := m, b := lit 1 }

/-! ### `sum_words` -/

def sigSum (borrow : List Typed.Borrow := [words (mode := .ro)]) (pre : Constr := aligned) : Sig :=
  { params := [0, 1], inRegs := [(0, p), (1, n)], borrow, pre,
    outVars := [3], outRegs := [(0, x 3)] }

/-- Types before the loop (`cbz`, `subs r2, r0, #4`, `movs r0, #0`[, `nop`]), the loop
    (`ldr`, `subs`, `add`, `bne`), the exit `bx lr`, and the `n = 0` path. -/
def sumTypes (nop : Bool) (headFacts : List Constr := inv) : List (Nat × Ty) :=
  let pre : List Ty :=
    [{ regs := kept ++ [(0, p), (1, n)], facts := [aligned] },
     { regs := kept ++ [(0, p), (1, n)], facts := [aligned, .le (lit 1) n] },
     { regs := kept ++ [(0, p), (1, n), (2, p.add (lit (-4)))], facts := [aligned, .le (lit 1) n] }] ++
    (if nop then
      [{ regs := kept ++ [(0, lit 0), (1, n), (2, p.add (lit (-4)))], facts := [aligned, .le (lit 1) n] }]
     else [])
  let body : List Ty :=
    [{ regs := kept ++ [(0, acc), (1, m), (2, q)], facts := headFacts },
     { regs := kept ++ [(0, acc), (1, m), (2, q.add (lit 4)), (3, x 13)], facts := inv },
     { regs := kept ++ [(0, acc), (1, m.sub (lit 1)), (2, q.add (lit 4)), (3, x 13)],
       facts := inv, flags := subs1 },
     { regs := kept ++ [(0, acc.add (x 13)), (1, m.sub (lit 1)), (2, q.add (lit 4))],
       facts := inv, flags := subs1 },
     { regs := kept ++ [(0, x 11)] },
     { regs := kept },
     { regs := kept ++ [(0, lit 0)] }]
  (pre ++ body).zipIdx.map fun (S, k) => (k, S)

def fnSum (entry : Addr32) (nop : Bool) (σ : Sig := sigSum) (headFacts : List Constr := inv)
    (loops : Option (List Typed.Loop) := none) : Fn :=
  let h := if nop then 4 else 3
  { sig := σ, entry, regVar, fresh := 30
    offsets := if nop then [0, 2, 4, 6, 8, 12, 14, 16, 18, 20, 22, 24]
               else [0, 2, 4, 6, 10, 12, 14, 16, 18, 20, 22]
    loops := loops.getD [{ head := h, last := h + 3, vars := [10, 11, 12], meas := m }]
    types := sumTypes nop headFacts }

def sumM4 : Fn := fnSum 0x800004c#32 true
def sumM7 : Fn := fnSum 0x800004c#32 false

/-! ### `fill_words` -/

def sigFill (borrow : List Typed.Borrow := [words (mode := .rw)]) (pre : Constr := aligned) : Sig :=
  { params := [0, 1, 2], inRegs := [(0, p), (1, n), (2, x 2)], borrow, pre }

def fillTypes : List (Nat × Ty) :=
  let args := [(0, p), (1, n), (2, x 2)]
  let cmp0 : Option Flags32 := some { sub := true, a := n, b := lit 0 }
  [{ regs := kept ++ args, facts := [aligned] },
   { regs := kept ++ args, facts := [aligned], flags := cmp0 },
   { regs := kept ++ args, facts := [aligned], flags := cmp0, it := 0x08#8 },
   { regs := kept ++ args, facts := [aligned, .le (lit 1) n] },
   { regs := kept ++ [(0, q), (1, m), (2, x 2)], facts := inv },
   { regs := kept ++ [(0, q), (1, m.sub (lit 1)), (2, x 2)], facts := inv, flags := subs1 },
   { regs := kept ++ [(0, q.add (lit 4)), (1, m.sub (lit 1)), (2, x 2)], facts := inv,
     flags := subs1 },
   { regs := kept }].zipIdx.map fun (S, k) => (k, S)

def fnFill (entry : Addr32) (σ : Sig := sigFill) (meas : IExpr := m) : Fn :=
  { sig := σ, entry, regVar, fresh := 30
    offsets := [0, 2, 4, 6, 8, 10, 14, 16, 18]
    loops := [{ head := 4, last := 6, vars := [10, 12], meas }]
    types := fillTypes }

def fillM4 : Fn := fnFill 0x8000064#32
def fillM7 : Fn := fnFill 0x8000062#32

/-! ### Accepted, on both linked ELFs -/

theorem sum_m4 : sumM4.check Profile.base CortexM4Kernels.image = true := by decide +kernel
theorem sum_m7 : sumM7.check Profile.base CortexM7Kernels.image = true := by decide +kernel
theorem fill_m4 : fillM4.check Profile.base CortexM4Kernels.image = true := by decide +kernel
theorem fill_m7 : fillM7.check Profile.base CortexM7Kernels.image = true := by decide +kernel

/-! ### Lifted to `Meets` by `Fn.check_sound` (any token environment `T`) -/

theorem sum_m4_meets (T : TokEnv32) :
    Meets Profile.base CortexM4Kernels.image [(sumM4.entry, sumM4.byteSize)] sumM4.entry T
      sumM4.sig :=
  Fn.check_sound sumM4 _ T sum_m4
theorem sum_m7_meets (T : TokEnv32) :
    Meets Profile.base CortexM7Kernels.image [(sumM7.entry, sumM7.byteSize)] sumM7.entry T
      sumM7.sig :=
  Fn.check_sound sumM7 _ T sum_m7
theorem fill_m4_meets (T : TokEnv32) :
    Meets Profile.base CortexM4Kernels.image [(fillM4.entry, fillM4.byteSize)] fillM4.entry T
      fillM4.sig :=
  Fn.check_sound fillM4 _ T fill_m4
theorem fill_m7_meets (T : TokEnv32) :
    Meets Profile.base CortexM7Kernels.image [(fillM7.entry, fillM7.byteSize)] fillM7.entry T
      fillM7.sig :=
  Fn.check_sound fillM7 _ T fill_m7

#print axioms sum_m4_meets
#print axioms fill_m7_meets

/-! ### Rejected -/

/-- The borrow is one word short: the last `ldr` reads past it. -/
example : (fnSum 0x800004c#32 false (sigSum [words ((n.smul 4).add (lit (-4))) .ro])).check
    Profile.base CortexM7Kernels.image = false := by decide +kernel

/-- `fill_words` with a read-only borrow: the `str` is refused. -/
example : (fnFill 0x8000064#32 (sigFill [words (mode := .ro)])).check Profile.base
    CortexM4Kernels.image = false := by decide +kernel

/-- No alignment precondition: the word accesses need `4 ∣ p`. -/
example : (fnSum 0x800004c#32 true (sigSum (pre := .tt))).check Profile.base
    CortexM4Kernels.image = false := by decide +kernel

/-- No loop declared: the `bne` back edge has no decreasing measure. -/
example : (fnSum 0x800004c#32 false (loops := some [])).check Profile.base
    CortexM7Kernels.image = false := by decide +kernel

/-- A measure that does not decrease (the pointer grows). -/
example : (fnFill 0x8000062#32 (meas := q)).check Profile.base CortexM7Kernels.image = false := by
  decide +kernel

/-- A head invariant without `m ≤ n`: too weak to establish the body's facts. -/
example : (fnSum 0x800004c#32 false (headFacts := inv.filter (· != .le m n))).check Profile.base
    CortexM7Kernels.image = false := by decide +kernel

/-- The M4 record (with the alignment `nop`) against the M7 code. -/
example : sumM4.check Profile.base CortexM7Kernels.image = false := by decide +kernel

end RelTests.Armv7emLoop
