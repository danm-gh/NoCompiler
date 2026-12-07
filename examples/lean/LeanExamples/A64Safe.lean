import NoCompiler.Tactic.AArch64

/-!
# AArch64: safety by the tactic, with a residual goal closed by hand

**Proves**: the AArch64 `sum` (`examples/typed/a64/sum.s`) meets its signature (`A64.Meets`, total,
for every meaning of tokens), first from the certificate as the checker accepts it, then from an
edited certificate the checker accepts only with one entailment assumed, proved in Lean.

**The workflow** is RV64's (`AutoSafe`, `Residual`):
1. The certificate is a `Fn` record (`A64.Fn`: the type before each instruction, the loop and its
   measure), as `nocompiler typed --lean` exports it or as written by hand.
2. `nocompiler_safe fn` checks it one program point at a time (one kernel check each).
3. In `fn5` point 5 (`b.ne loop`, the back edge) is told to do no search (`.table [] [] oks5`
   decides only the listed goals; the list is what `.log` mode printed for the point, minus one
   goal), so the loop guard `1 ≤ k − 1` on the edge back to the head is no longer entailed.
4. That entailment is the residual `Query`, proved in Lean beforehand (`residuals_valid`, from the
   goals `nocompiler_obligations` leaves), and `nocompiler_safe fn5 assuming residuals using
   residuals_valid` checks the certificate with it as a lemma. (The `using` form checks with the
   closed proof; without it the proof is a variable in every per-point kernel check, which the
   kernel reduces far more slowly — too slowly for this record.)

Standard axioms only.
-/
namespace LeanExamples.A64Safe
open NoCompiler NoCompiler.A64
open NoCompiler.Typed (IExpr Constr Sig Var Query TokEnv)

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

/-- `sum(ρ, n)`: reads the `n` words at `ρ`, returns a word. -/
def sig : Sig where
  params := [0, 1]
  inRegs := [(0, ρ), (1, n)]
  borrow := [{ cap := ⟨.tt, .bytes ⟨ρ, n.smul 8, .ro, false, []⟩⟩, outFields := [] }]
  pre := .dvd 8 ρ
  outVars := [26]
  outRegs := [(0, .var 26)]

def entryTy : Ty := { regs := kept ++ [(0, ρ), (1, n)], facts := [.dvd 8 ρ] }
def x0At (j : Int) : IExpr := ((ρ.add (n.smul 8)).sub (k.smul 8)).add (.lit j)
def headTy : Ty :=
  { regs := kept ++ [(0, x0At 0), (1, k)], facts := [.dvd 8 ρ, .le (.lit 1) k, .le k n] }

/-- The certificate: the type before each instruction, the loop (head 2, measure `k`). -/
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

/-- `sum` meets its signature: the checker, point by point. -/
theorem sum_meets (T : TokEnv) : Meets code [(0x1000#64, 32)] 0x1000#64 T sig := by
  nocompiler_safe fn

/-- What point 5 still decides without search. -/
def oks5 : List Constr := [.dvd 8 ⟨0, [(1, 1)]⟩, .le ⟨-1, [(1, 2)]⟩ ⟨0, [(1, 0)]⟩,
  .le ⟨0, []⟩ ⟨0, [(1, 2)]⟩, .le ⟨0, [(1, 2)]⟩ ⟨0, [(1, 2)]⟩]

/-- The certificate, edited: no search at point 5. -/
def fn5 : Fn :=
  { fn with types := fn.types.map fun p =>
      (p.1, if p.1 = 5 then { p.2 with certs := .table [] [] oks5 } else p.2) }

theorem fn5_rejected : fn5.check code = false := by decide +kernel

/-- The residual: `1 ≤ k` and the branch's fact (`b.ne` after `subs x1, x1, #1`: the word
    `k − 1` is not zero, `2^64 ∤ k − 1`) give `1 ≤ k − 1`. -/
def residuals : List Query :=
  [⟨[.le (.lit 1) k, .not (.dvd (2 ^ 64) (k.sub (.lit 1)))], .le (.lit 1) (k.sub (.lit 1))⟩]

set_option nocompiler.autoResidual false in
/-- The residual, proved in Lean: `nocompiler_obligations` leaves it as goal `residual_0` in
    integer arithmetic (`∀ ι, 1 ≤ ι 2 ∧ ¬ (ι 2 − 1) % 2^64 = 0 → 1 ≤ ι 2 − 1`), closed here by
    hand (`nocompiler.autoResidual` off; with it on, `omega` closes it). -/
theorem residuals_valid : Query.AllValid residuals := by
  nocompiler_obligations
  case residual_0 =>
    intro ι ⟨h1, h2⟩
    have : ι 2 - 1 ≠ 0 := fun h => h2 (by rw [h]; rfl)
    omega

/-- `sum` meets its signature from the edited certificate and the proved residual. -/
theorem sum_meets' (T : TokEnv) : Meets code [(0x1000#64, 32)] 0x1000#64 T sig := by
  nocompiler_safe fn5 assuming residuals using residuals_valid

/-- The total meaning with the memory frame (`ISA.AArch64.Typed.MeetsTotal`), and the partial
    one, by the same tactic. -/
theorem sum_meetsF (T : TokEnv) : MeetsF code [(0x1000#64, 32)] 0x1000#64 T sig := by
  nocompiler_safe fn

theorem sum_meetsFP (T : TokEnv) : MeetsFP code [(0x1000#64, 32)] 0x1000#64 T sig := by
  nocompiler_safe fn5 assuming residuals using residuals_valid

end LeanExamples.A64Safe
