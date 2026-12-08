import NoCompiler.ISA.AArch64.Typed.Checker.Soundness
/-! The AArch64 `sum` (the AArch64 milestone-1 example), assembled by llvm-mc, checked by the Lean checker.
    The record is written by hand (the Rust export will produce it). -/
open NoCompiler NoCompiler.A64
open NoCompiler.Typed (IExpr Constr Sig Var Loop TokEnv)

namespace TypedTests.A64Sum

/-- `llvm-mc -triple=aarch64 -filetype=obj` of `examples/typed/a64/sum.s`, `.text`:
    `mov x2, #0; cbz x1, .Lexit; ldr x3, [x0], #8; add x2, x2, x3; subs x1, x1, #1;
    b.ne .Lloop; mov x0, x2; ret`. -/
def code : Code := ⟨0x1000#64, #[0xd2800002#32, 0xb40000a1#32, 0xf8408403#32, 0x8b030042#32,
  0xf1000421#32, 0x54ffffa1#32, 0xaa0203e0#32, 0xd65f03c0#32]⟩

-- variables: n = 0, ρ = 1, k = 2 (loop), result r = 26, entry values of the kept registers 10–22
def n : IExpr := .var 0
def ρ : IExpr := .var 1
def k : IExpr := .var 2
def regVar : List (Reg × Var) := keptRegs.zipIdx.map fun (r, i) => (r, 10 + i)
def kept : List (Reg × IExpr) := regVar.map fun (r, x) => (r, .var x)

def sig : Sig where
  params := [0, 1]
  inRegs := [(0, ρ), (1, n)]
  borrow := [{ cap := ⟨.tt, .bytes ⟨ρ, n.smul 8, .ro, false, []⟩⟩, outFields := [] }]
  pre := .dvd 8 ρ
  outVars := [26]
  outRegs := [(0, .var 26)]

def entryTy : Ty := { regs := kept ++ [(0, ρ), (1, n)], facts := [.dvd 8 ρ] }
def x0At (j : Int) : IExpr := ((ρ.add (n.smul 8)).sub (k.smul 8)).add (.lit j)
def headTy : Ty := { regs := kept ++ [(0, x0At 0), (1, k)], facts := [.dvd 8 ρ, .le (.lit 1) k, .le k n] }

def fn : Fn where
  sig := sig
  entry := 0x1000#64
  size := 8
  regVar := regVar
  loops := [{ head := 2, last := 5, vars := [2], meas := k }]
  fresh := 30
  types := [
    (0, entryTy),
    (1, { entryTy with regs := (2, .lit 0) :: entryTy.regs }),
    (2, headTy),
    (3, { headTy with regs := kept ++ [(0, x0At 8), (1, k)] }),
    (4, { headTy with regs := kept ++ [(0, x0At 8), (1, k)] }),
    (5, { headTy with regs := kept ++ [(0, x0At 8), (1, k.sub (.lit 1))], flags := some { sub := true, a := k, b := .lit 1 } }),
    (6, { regs := kept, facts := [] }),
    (7, { regs := kept ++ [(0, .var 27)], facts := [] })]

/-- Accepted (checked by the kernel). -/
theorem fn_checked : fn.check code = true := by decide

/-- So `sum` meets its signature, for every meaning of tokens: ⟦σ⟧, total, on AArch64. -/
theorem sum_meets (T : TokEnv) : Meets code [(fn.entry, 4 * fn.size)] fn.entry T sig :=
  Fn.check_sound fn code T fn_checked

/-! Rejected variants. -/
/-- The buffer one word too short: the last load is out of range. -/
def short : Fn := { fn with sig := { sig with borrow := [{ cap := ⟨.tt, .bytes ⟨ρ, (n.smul 8).sub (.lit 8), .ro, false, []⟩⟩, outFields := [] }] } }
example : short.check code = false := by decide
/-- A measure that does not decrease. -/
def noDecrease : Fn := { fn with loops := [{ head := 2, last := 5, vars := [2], meas := n }] }
example : noDecrease.check code = false := by decide
/-- The record claims a fact the code does not establish (`k ≥ 2` at the head). -/
def badInv : Fn := { fn with types := fn.types.map fun (j, S) =>
  if j == 2 then (j, { S with facts := .le (.lit 2) k :: S.facts }) else (j, S) }
example : badInv.check code = false := by decide
/-- `ldr x3, [x0, #8]!` (pre-index): reads one word past the buffer on the last trip. -/
def codePre : Code := ⟨0x1000#64, #[0xd2800002#32, 0xb40000a1#32, 0xf8408c03#32, 0x8b030042#32,
  0xf1000421#32, 0x54ffffa1#32, 0xaa0203e0#32, 0xd65f03c0#32]⟩
example : fn.check codePre = false := by decide
/-- `b.eq` in place of `b.ne`: the loop exits after one trip with `k` not 1, and the head type
    does not hold on the other path. -/
def codeEq : Code := ⟨0x1000#64, #[0xd2800002#32, 0xb40000a1#32, 0xf8408403#32, 0x8b030042#32,
  0xf1000421#32, 0x54ffffa0#32, 0xaa0203e0#32, 0xd65f03c0#32]⟩
example : fn.check codeEq = false := by decide
/-- `ret x1`: not a return through x30. -/
def codeRet : Code := ⟨0x1000#64, #[0xd2800002#32, 0xb40000a1#32, 0xf8408403#32, 0x8b030042#32,
  0xf1000421#32, 0x54ffffa1#32, 0xaa0203e0#32, 0xd65f0020#32]⟩
example : fn.check codeRet = false := by decide

#print axioms sum_meets

end TypedTests.A64Sum
