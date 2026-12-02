x# Error-bounded equivalence for floating-point code (design)

Status: design for review (phase 1). Nothing here is implemented in the checkers yet. A Lean
prototype of the core (section 6) is in `lean/NoCompiler/FP/` and `lean/RelTests/FpProto.lean`.

Today NoCompiler proves that a rewritten function computes **bit-exactly** the same results as
the original (relational.md). That is the right notion for integer code. For floating point it
is too strong: the rewrites that make FP code fast (reassociation, FMA contraction, vectorised
reductions, reciprocal estimates) change the last bits of results. This document defines
*error-bounded equivalence*: the FP outputs of the two functions differ by at most a stated
bound, and everything else is still bit-exact. It decides the specification, the theorem, the
proof method, the semantics it relies on, how it fits the existing checker, and the order of
the work.

The base of this design is the AArch64 relational checker of branch `a64-equiv`
(`lean/NoCompiler/Core/Equiv.lean`, `lean/NoCompiler/A64/Rel/`); this branch (`fp-equiv`, from
`support-arm` c3f1984) does not contain those files yet. Everything quoted from them is from
`a64-equiv` at 4441bf0.

## Decisions at a glance

| question | decision | section |
| --- | --- | --- |
| error measure | mixed: `|oL − oR| ≤ ε_abs + ε_rel·M`, `M` a magnitude expression over the inputs (e.g. `Σ|x_i·y_i|`); ULPs only as sugar | 1.1 |
| per output or norm | per output (componentwise); a vector output gets a bound per element | 1.1 |
| where it is written | an `approx` clause in the reference function's `#:` signature; FP inputs typed `f32(x)`/`f64(x)` | 1.2 |
| NaN, ±∞ | inputs finite by precondition; the checker proves that no NaN or ∞ arises on either side | 1.3 |
| signed zero, subnormals | compared by value (`+0 = −0`); subnormals modelled exactly (FZ = 0) | 1.3 |
| FPCR / FPSR | FPCR = 0 assumed at entry (upstream's model pins it); FPSR not compared | 1.4 |
| everything else | bit-exact, as today | 1.5 |
| theorem | `Core.PartialEquiv` with a new observation `ObsA.Rel`; `equiv_of_exec` reused unchanged | 2 |
| proof method | per path: the exact (rational) values of the two sides are equal by normal form; each side's rounding error is bounded by a forward error analysis evaluated in the kernel; untrusted tools only propose ranges, invariants and Farkas multipliers | 3 |
| number model | rationals (`Rat`, Lean core); no Mathlib, no new dependency | 4 |
| rounding lemma | to be proved of upstream's `roundDyadic` and the operations; assumed in the prototype | 4, 6 |
| first step | prove the rounding lemma (plan step 1) | 7 |

## 1. The specification

### 1.1 What error is allowed

**Absolute** (`|oL − oR| ≤ ε`) is meaningful only when the scale of the outputs is known; a
filter whose input is in volts and one in millivolts need different constants. **Relative**
(`|oL − oR| ≤ ε·|oL|`) is scale-free but fails exactly where FP code is interesting: when the
result is small compared with its summands (cancellation), the relative error of a reordered
sum is unbounded. A dot product of orthogonal vectors is the standard case. **ULPs** measure
the same thing as a relative bound with a floor at the subnormal spacing; they are the natural
unit for one rewritten operation, but they inherit the cancellation problem and do not compose
(an error of 1 ULP in an input of `a − b` is many ULPs of the result).

What rounding-error analysis actually yields is a **mixed** bound whose relative part is
measured against a magnitude of the computation, not of the result. For a sum of products,
recursive summation gives `|fl(Σ x_i y_i) − Σ x_i y_i| ≤ γ_n Σ |x_i y_i|`, with
`γ_n = nu/(1 − nu)` and `u` the unit roundoff (Higham, *Accuracy and Stability of Numerical
Algorithms*, §3.1); Jeannerod and Rump showed that `nu` alone suffices, without restriction
on `n` ([SIAM J. Matrix Anal. Appl. 2013](https://epubs.siam.org/doi/10.1137/120894488)). With
underflow, an absolute term is added: each operation contributes at most half the smallest
subnormal spacing, `η = 2^-150` for binary32. LAProof proves exactly such mixed bounds for dot
products with and without FMA, underflow included
([ARITH 2023](https://www.cs.princeton.edu/~appel/papers/LAProof.pdf)).

**Decision.** A bound has the form `ε_abs + ε_rel·M`, where `ε_abs`, `ε_rel` are rational
constants and `M` is an expression over the inputs' exact values: a constant, `|r_ref|` (the
reference's result, the relative case), or a magnitude such as `Σ|x_i·y_i|`. The mixed form
covers results near zero without a separate rule: when `M` is a magnitude of the summands,
cancellation in the result does not break the bound.

**Per output, not a norm.** Each FP output gets its own bound (componentwise). A max-norm bound
on a vector is the same thing with one expression for every element. ℓ1 and ℓ2 norms would
couple the outputs and need a square root (ℓ2); they are not needed for the target code (a
control loop or a network layer consumes elements, not norms) and are left out. A user who
wants an ℓ1 bound can add the elementwise bounds by hand.

**Input ranges.** A bound may depend on the inputs through `M`, and it may hold only on an input
range: the precondition (`where`) bounds the inputs' values. Ranges are needed in any case to
exclude overflow (1.3), and they turn a magnitude bound into a constant one when the user wants
a constant: under `|x_i| ≤ 1, |y_i| ≤ 1`, `Σ|x_i y_i| ≤ n`.

**ULPs as sugar.** `within k ulp` is accepted for a single output and translated to
`k·max(2^-24·|r_ref|, 2^-149)` (binary32: `ulp(r) > 2^-24·|r|` for normal `r`, and
`ulp(r) = 2^-149` for subnormal `r`, so the translation is at most `k·ulp(r_ref)`; the sum
`2^-24·|r| + 2^-150` would not be, just below a power of two). It is convenient for one
rewritten operation; for longer computations the checker will report that it
cannot bound the error relative to a result that may cancel, and the user should switch to a
magnitude.

### 1.2 How the user states it

The tolerance is a property of the reference function: whoever owns `dot4` decides how far a
replacement may drift. So it is written in the reference's `#:` signature, next to `in`/`out`.
The type checker ignores the new clauses (memory safety of FP code is unchanged, 5.4); the
relational checker reads them from the left (reference) function, the way it already reads the
signatures' entry facts (relational.md, "The precondition from the signature").

New syntax (an extension of syntax.md's grammar):

```
regty    ::= … | REG ':' ('f32' | 'f64') '(' NAME ')'      -- s0: f32(a): s0 holds a finite
                                                          --  binary32 whose exact value is a
field    ::= … | NUM ':' ('f32' | 'f64') '(' NAME ')'      -- one FP field of a capability
           | NUM ':' ('f32' | 'f64') '[' NUM ']' '(' NAME ')'  -- an array: NAME[0..n)
clause   ::= … | 'approx' target 'within' rexpr ['for' NAME '<' NUM]
target   ::= REG | NAME | NAME '[' expr ']'               -- an out register, an exit FP value
rexpr    ::= rational expressions: constants (2^-24, 1e-6), + − ·, |·|, max,
             'Σ' NAME '<' NUM '.' rexpr (ASCII: sum(i < n, …)), names of FP values
```

FP value names are rationals (the exact value of the bit pattern), not words: they live in a
separate sort, so the linear integer formulas of the type checker never see them. `where`
facts on them (`|a| ≤ 2^10`) use `rexpr` and are read only by the FP part of the relational
checker. An FP register typed `f32(a)` asserts finiteness: NaN and ±∞ have no exact value.

**Dot product of length 4** (scalar reference; a rewrite may use another order, pairwise
lanes, or an FMA chain):

```
#: fn dot4 [x, y, a, b]
#:   in     x0: int(x), x1: int(y)
#:   borrow x ↦ bytes[16] ro {0: f32[4](a)}, y ↦ bytes[16] ro {0: f32[4](b)}
#:   where  4 ∣ x, 4 ∣ y
#:   out    s0: f32(r)
#:   approx s0 within 2^-20 · Σ i < 4. |a[i]·b[i]| + 2^-140
```

The error analysis (`coef`, the prototype's recursion of section 6) gives, for the sequential
order against two lanes plus `faddp`, `((1+u)^4 + (1+u)^3 − 2)·Σ|a_i b_i| + (14 + O(u))·2^-150`,
about `7u = 2^-21.19` (`dot4_seq_pair` proves `(7·2^-24 + 2^-42)·Σ|a_i b_i| + 2^-145`). Against
an FMA chain, or another sequential order, it is `(1+u)^4 − 1` on each side, `8u + O(u²)`, just
above `2^-21` (checked in `RelTests/FpProto.lean`). So `2^-20` admits all three rewrites;
`2^-21` would admit only the pairwise one.

**Biquad filter step** (transposed direct form II; the state `z` is read and written):

```
#: fn biquad [x, z, b0, b1, b2, a1, a2, s1, s2, p]
#:   in     s0: f32(x), x0: int(p), x1: int(z)
#:   borrow p ↦ bytes[20] ro {0: f32(b0), 4: f32(b1), 8: f32(b2), 12: f32(a1), 16: f32(a2)}
#:   borrow z ↦ bytes[8] rw {0: f32(s1), 4: f32(s2)} -> {0: f32(t1), 4: f32(t2)}
#:   where  |x| ≤ 2^4, |s1| ≤ 2^6, |s2| ≤ 2^6, |b0| ≤ 2, …, |a2| ≤ 2
#:   out    s0: f32(y)
#:   approx s0    within 2^-22 · (|b0·x| + |s1|) + 2^-140
#:   approx t1    within 2^-20 · (|b1·x| + |a1|·(|b0·x| + |s1|) + |s2|) + 2^-140
#:   approx t2    within 2^-21 · (|b2·x| + |a2|·(|b0·x| + |s1|)) + 2^-140
```

`y = b0·x + s1` is one FMA on one side and `fmul; fadd` on the other (`3u + u²`, within
`2^-22 = 4u`). The new states depend on `y`, so their bounds include `|a_k|` times `y`'s error:
adding up both sides' roundings by hand gives about `8u` for `t1` and `7u` for `t2`, so `t1`
gets `2^-20` (`8u` plus second-order terms would not fit `2^-21`). The ranges keep every
intermediate value far from overflow. A per-call bound says nothing about the filter's behaviour over many calls;
that needs the filter's stability (section 2.2).

**MLP layer, 16×16, ReLU** (`out[j] = max(0, b[j] + Σ_i W[16j+i]·x[i])`):

```
#: fn layer [w, b, x, o, W, B, X]
#:   in     x0: int(w), x1: int(b), x2: int(x), x3: int(o)
#:   borrow w ↦ bytes[1024] ro {0: f32[256](W)}, b ↦ bytes[64] ro {0: f32[16](B)},
#:          x ↦ bytes[64] ro {0: f32[16](X)}
#:   borrow o ↦ bytes[64] rw -> {0: f32[16](Y)}
#:   where  …alignment and separation…, |X[i]| ≤ 2^8, |W[k]| ≤ 2^4, |B[j]| ≤ 2^8
#:   approx Y[j] within 2^-19 · (|B[j]| + Σ i < 16. |W[16j+i]·X[i]|) + 2^-135  for j < 16
```

A NEON rewrite accumulates four lanes with `fmla` and reduces with `faddp`: `coef` gives
about `6u` per output for it and `17u` for the scalar loop (the bias, then sixteen adds),
`23u ≈ 2^-19.5` in total, and about `51·2^-150` for the absolute part (these shapes and
coefficients are checked in `RelTests/FpProto.lean`: `layerScalar`, `layerVec`). ReLU (`fmax`
with 0) is 1-Lipschitz and adds nothing.

**PID step** (the rewrite computes `fl(1/dt)` once and multiplies by it instead of dividing):

```
#: fn pid [g, st, kp, ki, kd, dt, e, i0, ep]
#:   in     s0: f32(e), x0: int(g), x1: int(st)
#:   borrow g ↦ bytes[16] ro {0: f32(kp), 4: f32(ki), 8: f32(kd), 12: f32(dt)}
#:   borrow st ↦ bytes[8] rw {0: f32(i0), 4: f32(ep)} -> {0: f32(i1), 4: f32(ep1)}
#:   where  2^-12 ≤ dt ≤ 2^-4, |e| ≤ 2^4, |ep| ≤ 2^4, |i0| ≤ 2^8, 0 ≤ kp, ki, kd ≤ 2^4
#:   out    s0: f32(u)
#:   approx s0    within 2^-20 · (|kp·e| + |ki|·(|i0| + |e·dt|) + |kd·(e − ep)/dt|) + 2^-130
#:   approx i1    within 2^-22 · (|i0| + |e·dt|) + 2^-140
```

With the roundings erased, `(e − ep)/dt` and `(e − ep)·(1/dt)` are the same rational
function; the rewrite only adds the rounding of `1/dt` (the derivative term costs about `5u` on
the left and `6u` on the right, hence `2^-20 = 16u`). The rewrite must compute `fl(1/dt)`
itself: a version that takes `1/dt` from the caller has different inputs and is not a
replacement. If the rewrite computes the integrator with `fma(e, dt, i0)` instead of
`fl(i0 + fl(e·dt))`, its new value is within `3u + u²` (`i1`); if both compute it the same way, it is
bit-identical and the clause holds with error 0. `ep1 = e` is a copy, so `ep1` has no `approx`
clause: it stays bit-exact. A clamped output (`min(max(u, −m), m)`) is still within the bound
(clamping is 1-Lipschitz); an anti-windup branch that stops integrating when `u` saturates is not (1.6).

### 1.3 Special values

**NaN and ±∞.** Two options were compared.

* *Finite only*: the precondition makes the inputs finite (typing them `f32(x)` does), and the
  checker proves that no intermediate result on either side overflows or is invalid. The outputs
  are then finite and compared by value.
* *Same class*: both outputs are NaN, or both are the same infinity, or both are finite and
  close. This would admit code that propagates NaN on purpose. But the rewrites of interest do
  not preserve the class near overflow: `fl(a·b) + c` overflows to ∞ when `a·b` exceeds the
  largest float, while `fma(a, b, c)` may stay finite. So "same class" is false for FMA
  contraction unless the ranges exclude overflow anyway, and then it is the first option.

**Decision**: finite only. The ranges in the precondition must be tight enough for the checker
to prove that every intermediate stays below the overflow threshold; the error analysis needs
those ranges anyway. Code whose inputs may be NaN is outside this design. (LLVM's fast-math
flags `nnan`/`ninf` make the same assumption silently; here it is a precondition the caller
must meet.) A later variant could allow "if the reference's output is not finite, the rewrite's
output is unconstrained" (the semantics of `nnan` poison); it is not needed for the target
code.

**Signed zero.** Outputs are compared by exact value, so `+0` and `−0` are equal. A rewrite
changes the sign of a zero result easily: with `a = 2^-100`, `b = −2^-100`, `fma(a, b, +0)` is
`−0` (the product underflows to a negative zero) and `fl(fl(a·b) + 0)` is `+0`. If code
inside the function tests the sign bit (`copysign`, or a bit test of the register; `fcmp`
against `−0` is the same as against `+0`), the test's result is an integer and must be bit-exact; the checker treats it as a
discontinuity (1.6) and fails unless the precondition rules out zero. A caller that divides by
a returned zero must not rely on its sign; the theorem says so.

**Subnormals.** Modelled exactly (upstream's model has `FZ = 0`). Underflow contributes the
absolute term `η` per operation; the error analysis needs no special case.

### 1.4 Rounding mode, FPCR, FPSR

**FPCR** (rounding mode `RMode`, flush-to-zero `FZ`, default NaN `DN`, alternative handling
`AH`, trap enables). Upstream's model pins it to 0: reading FPCR gives 0, writing a non-zero
value is an exception (`Arm64/Trusted/ISA/Eval.lean`, the `FPCR` case of the system-register
move), and the arithmetic dispatchers `fp2Op`/`fp3Op` call the operations with `.RNE`. So every
run in the model is round-to-nearest-even, no flush, no default NaN. That is the architectural
reset value and the value a Linux process normally runs with. **Decision**: the equivalence assumes
FPCR = 0 at entry (it is not a hypothesis of the theorem, it is the model), and code that
writes FPCR is rejected (it has no step). The documentation of a result must say that it is
about FPCR = 0: a runtime that enables flush-to-zero for speed (some ML runtimes do) is outside
it.

**FPSR** (the cumulative exception flags IOC, DZC, OFC, UFC, IXC, IDC, and QC). Every rewrite of
interest changes IXC (an FMA is inexact where `fmul; fadd` was exact, or the reverse) and may
change UFC. **Decision**: the final FPSR is not compared, like the NZCV flags. Code that reads
FPSR inside the function (`mrs x0, fpsr`) puts its value into a general register; if that value
reaches an output, the bit-exact comparison of that output fails, so no special rule is needed.
A caller that tests the flags after the call (`fetestexcept`) is outside the theorem.

### 1.5 What stays bit-exact

Everything that is not a declared FP output: the integer result registers, the callee-saved
registers (x19–x29, sp, and now also the low 64 bits of v8–v15), the pc and status at the
return, and every byte of memory outside the stack zone and outside the FP output fields.
Memory FP outputs are the exit fields named in an `approx` clause (`t1`, `Y[j]`); their bytes
are related by value, all other bytes of the same capability are compared byte by byte.

A conversion from FP to integer inside the function (`fcvtzs`) produces an integer; when it
reaches an output it must be bit-exact, which a rewrite that changes the FP value near a
rounding boundary breaks. This is the discontinuity of 1.6.

### 1.6 Branches on FP values

Code branches on FP comparisons (`fcmp; b.gt`, `fcsel`, `fmax`). Near the threshold the two
sides may go different ways. The product program then has *mixed paths* (left takes the branch,
right does not), and on such a path the obligation is checked with both conditions as facts.
When the branch computes a continuous function (ReLU, clamp, `min`, `max`, `abs`), the two
branches agree at the threshold and the obligation holds: for ReLU, `x_L ≥ 0 > x_R` gives
`|x_L − 0| ≤ x_L − x_R ≤ ε`. When it does not (an integer decision, an anti-windup switch, a
`>` that selects different formulas), the difference on a mixed path is not small and the
checker reports the path. The user can then add a margin to the precondition (the inputs stay
`δ` away from the threshold) or accept that the function is not error-bounded equivalent. This
is the "discontinuity error" Rosa and Daisy quantify
([Darulova and Kuncak, TOPLAS 2017](https://dl.acm.org/doi/10.1145/3014426)).

## 2. The theorem

### 2.1 Statement

`Core.PartialEquiv` is already parametric in the observation (`obs : σ → σ → σ → Prop`), and
`Core.equiv_of_exec` (total equivalence from both sides' `Exec`) is proved for any `obs`. So
error-bounded equivalence is a new observation, not a new equivalence:

```lean
namespace NoCompiler.A64.Rel

/-- Where an FP output is: a lane of a vector register, or memory at an address computed from
    the entry state. -/
inductive FpLoc where
  | vreg (v : Fin 32) (lane : Nat)
  | mem (addr : Arm64.State → Word)

/-- One FP output and its allowed error, a function of the entry state (the inputs). -/
structure FpOut where
  loc   : FpLoc
  fmt   : Arm64.FpFormat              -- fpFormat32 or fpFormat64
  bound : Arm64.State → Rat           -- ε(s0) = ε_abs + ε_rel·M(s0)

/-- The exact value at an output, `none` unless finite (FP/Bits32.lean's `val32`, generalised). -/
def valAt (f : FpOut) (s : Arm64.State) : Option Rat

structure ObsA where
  base : Obs                          -- outs, zone: as today
  fp   : List FpOut

/-- What the caller of a call entered in `s0` can tell apart, up to the stated errors. -/
def ObsA.Rel (o : ObsA) (s0 sL sR : Arm64.State) : Prop :=
  sL.pc = sR.pc ∧ sL.status = sR.status ∧
  (∀ r ∈ o.base.outs ++ preservedRegs, reg sL r = reg sR r) ∧
  (∀ v ∈ preservedVRegs, vlow64 sL v = vlow64 sR v) ∧                 -- d8–d15
  (∀ x, ¬ (Spec.stackRegion s0 o.base.zone).mem x → (∀ f ∈ o.fp, ¬ f.covers s0 x) →
      mem sL x = mem sR x) ∧
  (∀ f ∈ o.fp, ∃ a b, valAt f sL = some a ∧ valAt f sR = some b ∧
      (a - b).abs ≤ f.bound s0)

def ApproxEquiv (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : Arm64.State → Prop) (o : ObsA) : Prop :=
  Core.PartialEquiv (A64.Step cL Perm.top) (A64.InD DL) (A64.Step cR Perm.top) (A64.InD DR)
    (fun s => s) (fun s => s.setPC eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s) o.Rel

/-- Soundness of the FP-aware checker. -/
theorem checkA_sound (h : checkA cL DL eL cR DR eR X = true) :
    ApproxEquiv cL DL eL cR DR eR (Pre X) (obsAOf X)

/-- Total error-bounded equivalence: `equiv_of_meets` with `o.Rel` for `o.Eq` (the same
    hypotheses, `hpe` an `ApproxEquiv`); the proof is `Core.equiv_of_exec`, as today. -/
theorem equiv_of_meets_approx … (hpe : ApproxEquiv cL DL eL cR DR eR pre o) … :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPC eR) sR) ∧ … ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPC eR) sR → o.Rel s sL sR)
```

`Obs`, `preservedRegs`, `RelEntry`, `Spec.stackRegion`, `A64.Step`, `Run` and `Meets` are the
existing definitions of `a64-equiv` (`A64/Rel/Spec.lean`, `A64/Spec.lean`, `A64/Sem.lean`).
New: `preservedVRegs` (v8–v15), `vlow64 s v` (the low 64 bits of `v`, AAPCS64's callee-saved
part), and `f.covers s0 x` (byte `x` is one of the 4 or 8 bytes of memory output `f`).

`ObsA.Rel o` with `o.fp = []` is `Obs.Eq o.base` plus the v8–v15 conjunct, a little stronger
than today's `Obs.Eq` (today no instruction of the relational profile writes d8–d15, so they are
equal anyway). The `∃ a b` conjunct includes finiteness of both outputs (1.3).
`bound` is a function of the entry state only: the expression of the `approx` clause evaluated
on the inputs' exact values. The trusted additions are `valAt`, `FpOut`, `ObsA.Rel` and
`ApproxEquiv`: definitions a reader checks, as `Obs.Eq` and `PartialEquiv` are now.

### 2.2 Composition

**Chains of rewrites.** `ApproxEquiv` for `L ~ M` (bound `ε1`) and `M ~ R` (bound `ε2`) give
`L ~ R` with `ε1 + ε2` by the triangle inequality, when `M` terminates (its `Meets`). This
matters when a pipeline of passes each proves its step.

**Sequencing and calls.** `g ∘ f` against `g' ∘ f'`:
`|g'(f'(x)) − g(f(x))| ≤ |g'(y') − g(y')| + |g(y') − g(y)|` with `y = f(x)`, `y' = f'(x)`. The
first term is `g ~ g'` at the input `y'`, which needs `y'` inside `g`'s precondition: `f`'s
output range widened by `f`'s error. The second term is the **sensitivity** of the reference
`g`, a unary property: `|g(y') − g(y)| ≤ K·|y' − y| + c`. In FP, `g` is not Lipschitz (rounding
is a step function), so the sensitivity is stated through `g`'s exact semantics `ĝ` and its
own rounding error `e_g`: `|g(y') − g(y)| ≤ |ĝ(y') − ĝ(y)| + 2e_g`. **Decision**: the checker
proves, per function, two unary facts besides the relational one: the exact denotation of each
FP output (as a term over the inputs) and each side's error against it (section 3). These are
exported as theorems (`accurate`: `|out − ĝ(in)| ≤ e`) and are what calls and sequencing use. A
callee called by both sides unchanged needs only its sensitivity; a callee rewritten too needs
its relational theorem. Both are call contracts in the callee's signature, like the safety
contracts of calls today (syntax.md, "Calls").

**Loops.** Errors accumulate. The accumulator invariant relates each side to a ghost exact value
(section 5.3). A per-call bound says nothing about many calls of a filter step or a control
loop: whether errors stay bounded over time is the stability of the closed loop, which is the
user's (or a control-theory tool's) business. What NoCompiler gives is the per-step bound and
sensitivity that such an argument consumes.

### 2.3 What a user can conclude

For an entry state satisfying both signatures' entry conditions (inputs finite, in the stated
ranges, FPCR = 0): both functions terminate without fault; every FP output is finite on both
sides and the two values differ by at most the stated bound; every integer output, every
callee-saved register and every byte of memory except the stack zone and the FP output fields
is bit-identical; FPSR and NZCV may differ; `+0` and `−0` are not distinguished. Replacing the
reference by the rewrite at a call therefore changes the caller's FP inputs by at most the bound
and nothing else.

## 3. The proof method

### 3.1 The approaches

**Interval and affine arithmetic over the `(1+δ)` model.** Each operation's result is modelled
as `fl(x ∘ y) = (x ∘ y)(1 + δ) + ε`, `|δ| ≤ u`, `|ε| ≤ η` (and `δ·ε = 0`; ε only for
underflow). Gappa propagates intervals for values and errors with rewriting hints and emits a
Coq proof ([Melquiond, ACM TOMS 2010](https://guillaume.melquiond.fr/doc/09-toms.pdf)); Rosa and
Daisy use affine arithmetic for value ranges and propagate error bounds forward
([Darulova and Kuncak 2017](https://dl.acm.org/doi/10.1145/3014426);
[Daisy, TACAS 2018](https://link.springer.com/chapter/10.1007/978-3-319-89960-2_15)). Daisy's
certificates are checked by FloVer, verified in Coq and HOL4
([Becker et al., FMCAD 2018](https://arxiv.org/pdf/1707.02115)). Soundness: each rule is a lemma
about one operation, so the method is sound if the rounding lemma is. Automation: full for
straight-line code; loops need invariants or unrolling. Scale: linear in the number of
operations (a 16×16 layer is 256 operations, milliseconds); a 1000-step loop is 1000× the body
if unrolled. Trust: in Lean, nothing beyond the kernel if the rules are proved. Weakness:
intervals lose correlations (`x − x`), so ranges of intermediate values can be loose. Affine
forms keep linear correlations at the price of one noise symbol per rounding: the forms grow
with the code (256 symbols for a layer, which is fine; tens of thousands for an unrolled
1000-step loop, which is why Rosa and Daisy summarise loops and Satire abstracts subterms).
Their soundness and trust are those of intervals.

**Symbolic first-order error terms (FPTaylor).** The rounded result is a function of the inputs
and all the `δ_k`; its first-order Taylor expansion in the `δ_k` gives the error as
`Σ_k |∂f/∂δ_k|·u` plus a second-order remainder bounded separately, and the first-order part is
maximised over the input box by global optimisation
([Solovyev et al., TOPLAS 2018](https://dl.acm.org/doi/10.1145/3230733)). Bounds are tighter
than interval methods, often by a large factor, because the maximisation sees the correlation
between terms. Soundness rests on the remainder bound and on the optimiser; the TOPLAS paper
describes checking results in HOL Light. Automation: full. Scale: global optimisation over 256
inputs is expensive; FPTaylor targets kernels of tens of operations. Satire scales the
first-order method to more than 200K operators by abstraction and incremental analysis, without
formal certificates ([Das et al., SC 2020](https://arxiv.org/pdf/2004.11960v3)). Trust in Lean:
the optimiser's result would have to be checked (interval branch-and-bound certificates), which
is a project of its own.

**Bit-level SMT.** `bv_decide` bit-blasts `BitVec` goals and checks an LRAT proof in Lean
([Lean 4.12 release notes](https://lean-lang.org/doc/reference/latest/releases/v4.12.0/)); the
FP theory of z3, cvc5 and Bitwuzla word-blasts IEEE operations (Bitwuzla through SymFPU,
[Niemetz and Preiner, CAV 2023](https://cs.stanford.edu/~preiner/publications/2023/NiemetzP-CAV23.pdf)),
and fp.lean does the same inside Lean ([opencompl/fp-lean](https://reservoir.lean-lang.org/@opencompl/fp-lean)).
Alive-FP verifies LLVM FP peephole rewrites this way, but only bit-exact ones
([Menendez et al., SAS 2016](https://people.cs.rutgers.edu/~santosh.nagarakatte/papers/alive-fp-sas16.pdf)).
Soundness: exact. Automation: full. Scale: bit-blasted multipliers make an error-bound query
expensive beyond a few operations; a 16×16 layer or a loop is out of reach. Trust:
`bv_decide`'s proofs use the axiom `Lean.ofReduceBool` (they trust the Lean compiler). The
relational checker accepts that in its default native mode (relational.md, "Native and kernel
proofs"), but a `--kernel` result does not have it, and the AArch64 adequacy test rejects it
(decisions.md, A64-17). An external SMT solver's answer is not a proof at all. Useful only for
single-operation facts that are not about magnitudes (e.g. that one instruction sequence is
bit-exact on a small domain), and kernel evaluation (`decide +kernel`) covers those on concrete
values.

**Certificates checked in Lean.** An untrusted tool finds what is hard to find (ranges, loop
invariants, the pairing of outputs, multipliers for linear inequalities), and a checker written
in Lean and proved sound re-checks it; the checker runs as `decide +kernel` (or `native_decide`) of
`check … = true`. This is how NoCompiler already works: Presburger refutations come in a table
found by the untrusted search and are checked by the kernel (relational.md, "What the kernel
runs"). It is also FloVer's architecture for Daisy, and VCFloat2 automates the `(1+δ)+ε` model
by Coq tactics over Flocq ([Appel and Kellison, CPP 2024](https://www.cs.princeton.edu/~appel/papers/vcfloat2.pdf)).
Soundness: the checker's soundness theorem plus the rounding lemma. Automation: as good as the
untrusted search. Scale: the check is linear in the code; the search may be slow. Trust: the
kernel and the definitions of section 2.1.

### 3.2 Decision

The checker is a forward error analysis in a magnitude domain, written in Lean, proved sound,
and evaluated by the kernel; untrusted tools supply only what the analysis cannot compute
itself. Per pair of paths that both reach the return:

1. **Same exact value.** Erase the roundings: each FP output of each side becomes a term over
   the inputs' exact values with exact `+ − × ÷` and FMA as `a·b + c`. Normalise both to
   polynomials (rational functions for division) over ℚ with the inputs as atoms, and compare.
   Reassociation, reordering, FMA contraction, distribution and `x/d = x·(1/d)` all
   preserve the exact value, so they pass this step syntactically. Subterms that
   are syntactically the same FP term on both sides (after the existing normalisation) are kept
   as atoms: their roundings are identical, and bit-exact parts of FP code thereby cost no error.
2. **Error of each side.** Bound `|fl-side − exact|` by structural recursion over the FP term,
   one rule per operation, with value ranges from the precondition and the path condition. The
   prototype's `coef` (section 6) is this recursion for sums of products and FMA.
3. **Within the tolerance.** Check `e_L + e_R ≤ bound`. Both sides are expressions over input
   magnitudes; the check compares them coefficientwise on the magnitude atoms (`|a_i·b_i|`), or,
   for a constant tolerance, after bounding the atoms by the ranges.
4. **No overflow, no invalid operation.** The ranges of step 2, widened by the errors, stay below
   the overflow threshold; divisors' ranges exclude 0; `fsqrt` arguments are non-negative.

Approximations that are not exact identities, such as a reciprocal estimate refined by Newton
steps (`frecpe; frecps; fmul`), enter step 1 as their own operation with a proved relative
error (the estimate is an architecturally defined table, so its error can be checked
exhaustively in the kernel; section 7, step 8).

Why not the others as the main method: SMT does not scale to magnitudes; FPTaylor's tighter
bounds need a verified global optimiser. FPTaylor (or Satire) is still useful as an untrusted
*oracle*: when the user's tolerance is tighter than the magnitude analysis gives, its bound
suggests which subterm ranges to supply as hints (as with Gappa's hints), and a tighter checked
rule (a range split) can follow later.

| | interval / affine | FPTaylor | SMT (`bv_decide`, FP theory) | certificate + Lean checker (chosen) |
| --- | --- | --- | --- | --- |
| soundness | rounding lemma + per-rule lemmas | remainder bound + optimiser | exact | rounding lemma + checker soundness |
| automation | full on straight-line code | full | full | full on straight-line code; loop invariants found by search |
| 16×16 layer | ms | slow (256-variable optimisation) | out of reach | one output's error recursion runs in the kernel without noticeable cost (prototype: `layerScalar`, `layerVec`); the whole check is not measured yet |
| 1000-step loop | unroll (affine: thousands of noise symbols) or an invariant | unroll: thousands of `δ_k` in the optimisation, impractical | out of reach | invariant with ghost rationals (5.3), no unrolling |
| trusted | kernel (in Lean) | optimiser, or a HOL Light check | `Lean.ofReduceBool` or the solver | kernel (plus the compiler in native mode) + definitions of 2.1 |
| tightness | loose on cancellation | tight | exact | as interval; FPTaylor as oracle for hints |

## 4. The semantics to rely on

### 4.1 Upstream's `Arm64/Trusted/ISA/Float.lean`

What it models (793 lines, vendored unmodified at code-verification 8c8d371):

* Formats: `FpFormat` with `expBits`, `fracBits`; `fpFormat32`, `fpFormat64`. Values are
  `BitVec fmt.width`.
* `unpackFp`: the architectural `FPUnpack` with FZ = 0, into `nan signaling`, `inf sign`,
  `zero sign`, `finite sign sig exp2` (value `±sig·2^exp2`, subnormals included).
* `roundDyadic fmt rm sign sig exp2 stickyIn`: rounds an exact dyadic `±(sig + sticky)·2^exp2`
  to the format under any of the five modes, with overflow to ∞ or the largest finite number
  by mode, subnormal results, tininess before rounding, and the flags UFC/OFC/IXC. Every
  arithmetic operation ends in it: `fpMul` rounds the exact product `sigA·sigB·2^(expA+expB)`,
  `fpDiv` a quotient shifted by `2·fracBits + 4` bits with a sticky remainder, `fpSqrt` an integer square
  root with sticky, `fpAdd`/`fpFma` go through `addFiniteDyadic`, which aligns the operands
  exactly up to a shift of `2·fracBits + 6` and folds farther bits into a sticky bit.
* NaN propagation as `FPProcessNaNs` with DN = 0 (first signalling NaN quietened, then the
  first quiet NaN), default NaN for invalid operations, IOC and DZC.
* Operations: add, sub, mul, nmul, div, sqrt, fma (`fmadd`/`fmsub`/`fnmadd`/`fnmsub` through
  `fp3Op`), min/max/minnm/maxnm, round-to-integral, conversions between formats, to and from
  integers and fixed point, compare (`fcmp`, `fccmp`), conditional select, immediates.
* State: 32 vector registers of 128 bits, `fpsr` (the modelled bits `0x0800009f`); FPCR is not
  state: reads give 0, non-zero writes are an exception.

What is missing for this design:

* **Vector FP arithmetic.** `fadd`/`fmul`/`fmla`/`fmls` on `.4s`/`.2d`, `faddp`, `fmaxnmv`,
  `frecpe`/`frecps`/`frsqrte`/`frsqrts`, vector conversions: the evaluator returns
  "vector FP not modeled in Arm64/Trusted/ISA" (`evalSimdThreeSameExt`, `evalSimdTwoRegMiscExt`,
  `simdAcrossLanes`). There is no AdvSIMD scalar class either (scalar `faddp`, `fmla` by
  element). These are exactly the instructions of vectorised rewrites, so this is the largest
  gap (plan step 5).
* FPCR modes: only RNE and FZ = DN = AH = 0 for arithmetic. Directed rounding appears only in
  `frint*` and the conversions that name it.
* FP16 and BF16: rejected.
* Nothing relates a bit pattern to a number: there is no value function and no lemma about
  `roundDyadic`. That is what this design adds (4.2).

### 4.2 A rational model and the rounding lemma

Every finite float is a dyadic rational, and the exact result of `+ − × ÷` and FMA on finite
floats is rational, so **ℚ suffices**; reals are needed only for `sqrt` (stated instead through
squares: `(r − e)² ≤ x ≤ (r + e)²`). Lean 4.35's core has `Rat` with `grind` instances for
ordered fields (`Init/Grind/Ordered/Rat.lean`), and the prototype's proofs use nothing else.

The libraries that exist were checked against the repository's rule (no dependencies,
`lean/lakefile.toml`) and toolchain (`v4.35.0`): by their lakefiles and manifests, and for the one
without dependencies by building it with v4.35.0:

| library | what | toolchain, dependencies | usable here |
| --- | --- | --- | --- |
| [FloatLib](https://github.com/lean-dojo/FloatLib) | arbitrary-precision formats, rounding theorems, error bounds | v4.36.0, Mathlib | no: newer toolchain, Mathlib |
| [Flean](https://github.com/MinusGix/flean) | formats, five rounding modes, error bounds (after Muller et al.'s Handbook) | v4.27.0-rc1, Mathlib | no: Mathlib, older toolchain |
| [FloatSpec](https://reservoir.lean-lang.org/@Beneficial-AI-Foundation/FloatSpec) | a port of Flocq | v4.34.0-rc2, cslib | no: dependency, pre-release toolchain |
| [IEEE754](https://github.com/Sparsa/IEEE754) | binary32/64 operations as decode → exact → round → encode, sign and NaN theorems | `stable` (floating), no dependencies; with v4.35.0 the build fails (`IEEE754/Theorems/F32/Codec.lean`, three tactic errors, at d021876) | no: does not build here, and its own encoding would have to be proved equal to upstream's |
| Mathlib `Data/FP/Basic.lean` | an experimental float type with round-to-nearest only | Mathlib; deprecated since 2026-10-02 with no replacement | no |
| [fp.lean](https://reservoir.lean-lang.org/@opencompl/fp-lean) | bit-blasted IEEE circuits | nightly | no: bit-blasting, an axiom on their TODO list |
| Lean core `Float.Model` | the logical model of `Float`/`Float32` (Lean 4.35, `Init/Data/Float/Model`) | core | no: its documentation says it is not meant to have lemmas; a third encoding |

None of them states its lemmas about upstream's `roundDyadic`, and a result about NoCompiler's
machine must be about the definitions the machine uses. Flocq ([Boldo and Melquiond, ARITH
2011](https://guillaume.melquiond.fr/doc/11-arith20-article.pdf)) and its use in CompCert
([Boldo et al., JAR 2015](https://guillaume.melquiond.fr/doc/14-jar.pdf)) show the shape of the
lemma to prove. **Decision**: prove it directly of upstream's functions, over `Rat`, in new
files under `lean/NoCompiler/FP/`.

The lemma, for round to nearest even (`u = 2^-(fracBits+1)`, `η = 2^(minExp2 − 1)`), in
pseudo-Lean:

```lean
-- x: the exact value; `sig·2^exp2` it, or with the sticky bit the open interval above it
theorem roundDyadic_near (fmt) (sign) (sig) (exp2) (st : Bool) (x : Rat)
    (hx : if st then sig·2^exp2 < |x| < (sig + 1)·2^exp2 else |x| = sig·2^exp2)
    (hsign : x has sign `sign`) (hbits : st → sig has at least fracBits + 3 bits)
    (hfin : the result is finite) :
    |val (roundDyadic fmt .RNE sign sig exp2 st).1 − x| ≤ u·|x| + η
```

The sticky case is needed: `addFiniteDyadic`, `fpDiv` and `fpSqrt` call `roundDyadic` with
`stickyIn = true`, meaning "the exact value lies strictly between `sig` and `sig + 1` units";
the condition `hbits` (enough bits below the rounding position) is what makes every value in
that interval round the same way, and the callers provide it.

Then comes one corollary per operation (`fpMul`, `fpAdd`, `fpSub`, `fpFma`, `fpDiv`; `fpSqrt`
through squares), plus the overflow condition (the result is finite when the exact value's
magnitude is below `(2 − 2^-p)·2^emax`). The proof has four parts:

1. `unpackFp` of a packed `(sign, biasedExp, frac)` gives back its fields (bit arithmetic on
   `Nat`: `packNat`, `unpackRaw`); about 200–300 lines.
2. The core of `roundDyadic`: `bits = log2 sig + 1`, the shift to the target precision, the
   round and sticky bits of `rshiftWithRoundSticky`, the RNE increment, the carry that bumps
   the exponent. The error is at most half an ulp, and half an ulp is at most `u·|x|` when not
   tiny and `η` when tiny. About 400–700 lines.
3. `addFiniteDyadic`'s sticky shortcut: when the exponents differ by more than `2·fracBits + 6`,
   the far operand is folded into a sticky bit; the lemma is that rounding is unchanged. This is
   the delicate part; about 300 lines.
4. The operation wrappers (NaN and special-case branches are excluded by finiteness); about
   200 lines.

Total about 1.5–2.5k lines, two to four weeks. The prototype tests the lemma's statement on
8,800 chosen operand combinations by kernel evaluation (section 6), which would catch a gross
mistake in the statement (a wrong `u` or `η`) but proves nothing; a wrong upstream
implementation would show up in the proof.

### 4.3 RISC-V F and D

NoCompiler's RISC-V machine is its own (`lean/NoCompiler/Isa.lean`: RV64IM, Zba, Zbb, no FP).
What F and D would need:

* State: `f0`–`f31` of 64 bits with NaN-boxing (a single-precision value is valid only if the
  upper 32 bits are all ones;
  [RISC-V D extension](https://docs.riscv.org/reference/isa/v20260120/unpriv/d-st-ext.html)),
  and `fcsr` with `frm` (dynamic rounding mode) and `fflags`
  ([F extension](https://docs.riscv.org/reference/isa/v20260120/unpriv/f-st-ext.html)).
* Instructions: `flw`/`fsw`/`fld`/`fsd`, `fadd`/`fsub`/`fmul`/`fdiv`/`fsqrt`,
  `fmadd`/`fmsub`/`fnmsub`/`fnmadd` (fused), `fsgnj*`, `fmin`/`fmax` (IEEE 754-2019
  minimumNumber/maximumNumber since version 2.2), `fcvt.*`, `fmv.*`, `feq`/`flt`/`fle`,
  `fclass`; each arithmetic instruction carries a static rounding mode or `dyn`.
* Differences from AArch64 that matter: a NaN result is always the canonical NaN `0x7fc00000`
  (no payload propagation); tininess is detected after rounding (changes UF only, not values);
  the rounding mode is per instruction, so a `dyn` instruction depends on `frm`, which must be
  pinned (RNE) by the precondition, and an instruction with a static non-RNE mode needs the
  directed-rounding version of the lemma (`u` doubles: the error is up to a whole ulp).
* Reuse: upstream's `roundDyadic`, `addFiniteDyadic` and the format-generic operations compute
  the right values for RISC-V too except NaN results and the UF flag. A RISC-V FP model can call
  them for finite results and wrap the NaN cases; the rounding lemma then serves both ISAs. This
  would make upstream's Float.lean part of the RISC-V trusted base, which should be stated in
  docs/isa/trust.md.
* The Sail RISC-V model does not help with proofs here: its FP operations are external calls
  into Berkeley SoftFloat (`model/core/softfloat_interface.sail` in
  [riscv/sail-riscv](https://github.com/riscv/sail-riscv)), so a Lean translation such as
  [sail-riscv-lean](https://github.com/opencompl/sail-riscv-lean) has no definitions for them.
  It can serve as a differential-testing reference.
* Effort: the machine (state, decoder, semantics) about 1–2k lines, the type checker's FP rules
  as A-11 did for AArch64, the relational symbolic step; about four to six weeks after the
  AArch64 work.

## 5. Fit with the existing checker

### 5.1 Symbolic execution

The relational checker's terms are built from the machine's own operations, so a symbolic step
builds exactly what an instruction computes (relational.md, "How the checker works"). FP
instructions extend the term language the same way: `fop32 add a b` stands for
`fpAdd32 a b` on words, `fma32 c a b` for `fpFma32 c a b`, loads of `s`/`d` registers give
32/64-bit words, `fmov` between register files is a bit copy. The per-instruction soundness
lemmas (`cov_*` in `A64/Rel/Main.lean`) get one case per FP class; the prototype proves the
corresponding facts for `fmadd`, `fmul` and `fadd` from upstream's `execInstWithSvc`
(`exec_fmadd`, `exec_fmul_fadd`), which is what a `cov_fpDataProc3` case needs.

The RISC-V relational checker (`Rel/Exec.lean`, `Rel/Check.lean`) does not change until RISC-V
has F and D (4.3); then its symbolic step gets the same FP terms, and the FP checker of 3.2,
which is ISA-independent (it sees terms over exact values), is shared.

Two kinds of comparison then happen at a return pair:

* Bit-exact outputs: as today (normal forms, `eqUnder`). FP terms take part as uninterpreted
  operations with their operands normalised, so identical FP computations still match.
* FP outputs (`ObsA.fp`): the pair of terms becomes an *approx obligation*, discharged by the
  FP checker of 3.2. Path conditions from FP comparisons (`fcmp` sets NZCV from `fpCmp`) become
  facts on exact values through a lemma (`fpLt32 a b = true → val a < val b`, for finite
  operands), so they are usable as ranges and on mixed paths (1.6).

### 5.2 Where error bounds live in certificates

A certificate (relational.md, "Certificates are annotations") gains:

* the FP outputs and their tolerances, copied from the reference's `approx` clauses by the
  driver (like the signature's entry facts are now): `Cert.fpouts : List FpOutSpec`;
* ghost rational variables of cuts: `Cut.gvars`;
* FP relations at cuts: `L s0 ≈ E within T` (`|val(L s0) − E| ≤ T`, `E`, `T` over ghosts and
  inputs), and rational facts `fact |E| ≤ S`;
* optional range hints for subterms (`range t ∈ [lo, hi]`), as Gappa takes hints;
* a table of Farkas certificates for the linear inequalities over ℚ that inductive steps need,
  found by an untrusted LP solver and checked by the kernel one entry per theorem (as the
  Presburger table is).

The error bounds of straight-line code are not in the certificate: the kernel computes them
(`coef`), so they cannot be wrong; the certificate only states the tolerance they must meet.

### 5.3 Loop invariants that carry an error bound

For the scalar dot-product loop `acc ← fl(acc + fl(x_k·y_k))` against an FMA loop
`acc ← fma(x_k, y_k, acc)`, the cut at the loop head carries ghost rationals `E` (the exact
partial sum), `S` (the partial magnitude `Σ_{j<k} |x_j y_j|`) and one error budget per side:

```
cut L .Lloop R .Lloop
  vars k
  ghost E S TL TR
  L s0 ≈ E within TL
  R s0 ≈ E within TR
  fact |E| ≤ S, 0 ≤ TL, 0 ≤ TR
  update E := E + x[k]·y[k];  S := S + |x[k]·y[k]|
  update TL := (1+u)·TL + u·S + (2u + u²)·|x[k]·y[k]| + (2+u)·η
  update TR := (1+u)·TR + u·S + u·|x[k]·y[k]| + η
```

One step of the check: with `Q = |x_k y_k|` an atom, the rounding lemma gives
`|p − x_k y_k| ≤ uQ + η` and `|a' − (a + p)| ≤ u|a + p| + η`; with the invariant,
`|a + p| ≤ S + TL + (1+u)Q + η`, and the new error is at most the `update` of `TL`. Every
inequality is linear in the atoms and ghosts (`u`, `η` are numerals), so a Farkas combination
proves it. This avoids the product `k·u·S` of the brief's form
`|acc_opt − acc_ref| ≤ c·i·u·Σ|x_k y_k|`, which is not linear in the ghosts `i` and `S`. At the
exit, a lemma proved once by induction closes the recurrence:
`TL_n ≤ ((1+u)^(n+1) − 1)·S_n + n·(2+u)(1+u)^n·η`, so the user's tolerance can still be written as
`c·n·u·Σ|x_k y_k| + …` and is checked against the closed form with `n` the loop bound from the
precondition.

Loops with different strides (left scalar, right four lanes per iteration) pair left iteration
`4m` with right iteration `m`; the right side keeps one ghost exact sum per lane, `E = Σ_j E_j`
is a linear fact, and the horizontal reduction after the loop is straight-line code (the
prototype's `dotPair` shape).

### 5.4 Interaction with the type checker

Memory safety of FP code is the same problem as for integer code, and the type checker already
handles it: SIMD/FP data processing is `pure`, results in general registers are unknown values,
FP loads and stores go through capabilities (decisions.md A64-17, audit A-11; syntax.md,
"SIMD/FP data processing"). The relational checker keeps relying on `Meets` for termination and
safety and does not reason about either. The new `f32`/`f64` annotations are invisible to the
type checker: for it a field `{0: f32[4](a)}` is sixteen bytes of a read-only capability.

Two type-checker items are needed by real FP kernels and are not there yet: saving and
restoring `d8`–`d15` (rejected today; compiled code with register pressure, such as a layer
kernel, uses them), and vector stores to the stack. Both are safety rules, independent of the
error analysis.

## 6. The prototype

Files (new; nothing existing changed):

* `lean/NoCompiler/FP/Err.lean`: the error analysis over ℚ, independent of any bit format.
* `lean/NoCompiler/FP/Bits32.lean`: the value function on upstream's binary32 bits and the
  instance for upstream's `fpMul32`, `fpAdd32`, `fpFma32`.
* `lean/RelTests/FpProto.lean`: kernel checks, the decoded instructions, the end-to-end theorem
  for `fmadd` against `fmul; fadd`.

Build: `lake build RelTests.FpProto`, about 60 s (most of it kernel evaluation of the
rounding-hypothesis grid). Axioms: `propext`, `Classical.choice`, `Quot.sound`, checked by
`#guard_msgs` on `#print axioms` of the three top theorems (`fmadd_vs_fmul_fadd`,
`dot4_seq_pair`, `approx_of_perm`), which depend on the others; no `sorry`, `native_decide`
or `bv_decide` anywhere in the files.

**What is proved.**

* `Ex.comp_sound`: for an expression built from `fl(x_i·y_i)`, `fl(a + b)`, `fma(x_i, y_i, c)`
  and exact inputs, every execution in which each operation satisfies the rounding model
  (`Near m x r : |r − x| ≤ u·|x| + η`) is within `α·Σ|summands| + β·η` of the exact value, where
  `(α, β) = coef u e` is computed by structural recursion (for `fl(a + b)`:
  `α = (1+u)·max(α_a, α_b) + u`, `β = (1+u)(β_a + β_b) + 1`).
* `Ex.approx_of_perm`: two expressions whose summands are a permutation of each other (any
  order, grouping, pairwise reduction, FMA contraction) have the same exact value, and any two
  such executions differ by at most `(α_L + α_R)·Σ|summands| + (β_L + β_R)·η`. This is steps 1–3
  of 3.2 for this expression class, with "same exact value" decided by `List.isPerm` of the
  leaves (a special case of the polynomial normal form).
* `approx32`, `approx32_le`: the same for upstream's binary32 functions run on bits (`run32`),
  given the rounding lemma and finite intermediate results.
* `dot4_seq_pair`: `((p0+p1)+p2)+p3` against `(p0+p2)+(p1+p3)` on binary32 bits:
  `|seq − pair| ≤ (7·2^-24 + 2^-42)·Σ|x_i y_i| + 2^-145`. The coefficients are computed and
  compared by the kernel (`decide +kernel`).
* `fma_mul_add`: `|fl(fl(a·b) + c) − fma(a, b, c)| ≤ (3u + u²)(|a·b| + |c|) + (3+u)·2^-150`.
* Coefficients of other shapes, by `decide +kernel` (with `approx_of_perm` they give the
  bounds quoted in 1.2): the sequential dot product against the FMA chain, `8u < α_L + α_R ≤
  8u + 2^-40`; one output of the 16×16 layer, scalar `α ≤ 17u + 2^-40`, four FMA lanes plus
  `faddp` `α ≤ 6u + 2^-42`, `β_L + β_R ≤ 52`, and the two have the same summands.
* `exec_fmadd`, `exec_fmul_fadd`: on every AArch64 state, upstream's `execInstWithSvc` (as
  `NoCompiler.A64.exec`, what `A64.Step` runs) of the decoded `fmadd s0, s1, s2, s3` writes
  `fpFma32 s3 s1 s2` to `s0`, and `fmul s4, s1, s2; fadd s0, s4, s3` writes
  `fpAdd32 (fpMul32 s1 s2) s3`. The instruction words (from `llvm-mc`) decode to these
  instructions (`decide +kernel`).
* `fmadd_vs_fmul_fadd`: the two instruction sequences, from any state whose `s1`–`s3` are
  finite with finite intermediates, leave `s0` values within the bound above.

**What is checked by evaluation, not proved.**

* The rewrites change bits: `fmul; fadd` of `a = b = 1 + 2^-23`, `c = −(1 + 2^-22)` gives `+0`,
  `fmadd` gives `2^-46`; for `x = (1, 2^-24, 2^-24, −1)`, `y = 1`, the sequential sum gives 0,
  the pairwise one `2^-24`. So bit-exact equivalence is false for both rewrites. With
  `a = 2^-100`, `b = −2^-100`, `fma(a, b, +0)` is `−0` and `fl(fl(a·b) + 0)` is `+0`.
* The rounding hypothesis `Rounding32` holds for `fpMul32` and `fpAdd32` on all 400 pairs and
  for `fpFma32` on all 8,000 triples of a 20-value grid (zeros, the smallest and largest
  subnormals, the smallest normal, neighbours of 1, ties, 1/3, −π, large and small powers of two,
  the largest finite number). This is a test of the hypothesis's statement, not a proof.

**What is assumed.** `Rounding32`, a hypothesis of every theorem that mentions bits: the rounding
lemma of 4.2 for `fpMul32`, `fpAdd32`, `fpFma32`. Finiteness of the intermediate results is a
hypothesis too (`Finite32`); in the design the checker proves it from ranges (3.2, step 4).

**What it showed.**

* ℚ in Lean core is enough: `grind` closes the linear steps once products are distributed
  (`simp only [Rat.mul_add, …]` first: grind's linear arithmetic treats `u·(a + b)` as an atom),
  and monotonicity of multiplication by a non-negative symbol is one core lemma
  (`Rat.mul_le_mul_of_nonneg_left`). `decide` on `Rat` needs `+kernel`.
* The kernel evaluates upstream's FP functions on concrete bits quickly (the 8,000 FMAs of the grid with their checks take under a
  minute), so exhaustive checks over small domains, such as the 2^8-entry table of
  a reciprocal estimate, are realistic.
* Upstream's AArch64 names clash with NoCompiler's RISC-V ones (`State`, `Instr`, `decode`);
  FP code must qualify them.

## 7. Implementation plan

Estimates are for one person familiar with the code base; they include tests and documentation.

| step | what | estimate | risk |
| --- | --- | --- | --- |
| 1 | **Rounding lemma** for upstream's `roundDyadic`, `fpMul`, `fpAdd`/`fpSub`, `fpFma`, `fpDiv`, binary32 and binary64, plus the overflow condition; `Rounding32` of the prototype becomes a theorem | 2–4 weeks | `addFiniteDyadic`'s sticky shortcut; bit arithmetic on `Nat` without Mathlib; a bug in upstream (would be reported upstream) |
| 2 | **Straight-line scalar FP in the A64 relational checker**: FP terms and symbolic steps for `fpDataProc1/2/3`, `fmov`, `fcmp`, `fcsel`, FP loads/stores; `ObsA`, `ApproxEquiv`, `equiv_of_meets_approx`; the FP checker (exact normal form over ℚ, magnitude-domain error rules for `+ − × ÷ fma min max abs neg`, bound comparison, overflow check) with its soundness proof | 4–6 weeks | normal-form size for deep compositions; kernel cost of large rationals (mitigation: round bounds up to short dyadics, which is sound) |
| 3 | **Specification syntax**: `f32(x)`/`f64(x)`, FP fields, `approx … within …` in the Rust parser and the certificate format; the driver copies tolerances into the certificate; error messages that name the output and the computed bound | 2–3 weeks | grammar collisions with the integer formulas (kept apart by the sort) |
| 4 | **Branches on FP values**: comparison facts as exact-value facts, mixed paths, ReLU and clamp; the report of a discontinuity | 2 weeks | path explosion on mixed paths (the block-level certificates of relational.md apply) |
| 5 | **Vector FP semantics**: lane-wise `fadd`/`fsub`/`fmul`/`fmla`/`fmls`/`faddp`/`fmaxnm`/`fcvt*` for `.2s`/`.4s`/`.2d`, defined in a NoCompiler file from upstream's scalar functions, validated by the AArch64 execution tester on a Raspberry Pi and a Jetson, offered upstream | 3–4 weeks | it enlarges the trusted base (docs/isa/trust.md must list it); a mismatch with hardware found late |
| 6 | **Loops**: ghost rationals and FP relations at cuts, the Farkas table, the recurrence-closing lemmas, loops of different strides; inference of the standard accumulator invariant in `nocompiler-rel` | 4–6 weeks | invariant inference for loops that are not reductions; Houdini-style dropping of facts per path |
| 7 | **Calls and composition**: `accurate` theorems, sensitivity contracts in signatures, the chain lemma | 2–3 weeks | contracts that are too weak to compose |
| 8 | **Reciprocal and square-root estimates**: bit-exact `frecpe`/`frsqrte` from Arm's pseudocode, their relative error checked exhaustively in the kernel, Newton steps (`frecps`/`frsqrts`) as fused operations | 2 weeks | the trusted-base question of step 5 |
| 9 | **RISC-V F/D** (4.3) | 4–6 weeks | NaN-boxing and `frm` in the type checker |
| 10 | Tighter bounds when needed: range splitting, an affine domain for value ranges, FPTaylor as an untrusted hint generator | open | — |

Steps 1–4 make scalar FP code (biquad, PID, FMA contraction, reassociation of scalar loops
unrolled into straight-line code) checkable: about 10–15 weeks. Steps 5–6 bring the vectorised
kernels (dot products, layers) that motivated this: another 7–10 weeks. Steps 7–9 follow.

**What to do first: step 1.** Everything else depends on the rounding lemma, it is independent
of the checker's design choices, it is the step with the most technical risk, and it may find
bugs in upstream's model before anything is built on it. The prototype's `Rounding32` names the
exact statement to prove, and its kernel checks are the regression tests. In parallel, the
syntax of step 3 can be settled on paper with the user, since it is the part the user sees.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM 2002, ch. 3
  (summation and inner products, the `γ_n` constants).
* C.-P. Jeannerod, S. M. Rump, [Improved error bounds for inner products in floating-point
  arithmetic](https://epubs.siam.org/doi/10.1137/120894488), SIAM J. Matrix Anal. Appl., 2013.
* A. Solovyev et al., [Rigorous Estimation of Floating-Point Round-Off Errors with Symbolic
  Taylor Expansions](https://dl.acm.org/doi/10.1145/3230733), ACM TOPLAS 41(1), 2018 (FPTaylor).
* G. Melquiond, [Certification of bounds on expressions involving rounded
  operators](https://guillaume.melquiond.fr/doc/09-toms.pdf), ACM TOMS, 2010 (Gappa).
* E. Darulova, V. Kuncak, [Towards a Compiler for Reals](https://dl.acm.org/doi/10.1145/3014426),
  ACM TOPLAS 39(2), 2017 (Rosa).
* E. Darulova et al., [Daisy – Framework for Analysis and Optimization of Numerical
  Programs](https://link.springer.com/chapter/10.1007/978-3-319-89960-2_15), TACAS 2018.
* H. Becker et al., [A Verified Certificate Checker for Finite-Precision Error Bounds in Coq and
  HOL4](https://arxiv.org/pdf/1707.02115), FMCAD 2018 (FloVer).
* H. Becker et al., [Icing: Supporting Fast-Math Style Optimizations in a Verified
  Compiler](https://link.springer.com/chapter/10.1007/978-3-030-25543-5_10), CAV 2019 (fast-math
  rewrites with error bounds in CakeML).
* A. Das et al., [An Abstraction-guided Approach to Scalable and Rigorous Floating-Point Error
  Analysis](https://arxiv.org/pdf/2004.11960v3), SC 2020 (Satire).
* A. W. Appel, A. E. Kellison, [VCFloat2: Floating-Point Error Analysis in
  Coq](https://www.cs.princeton.edu/~appel/papers/vcfloat2.pdf), CPP 2024.
* A. E. Kellison et al., [LAProof: A Library of Formal Proofs of Accuracy and Correctness for
  Linear Algebra Programs](https://www.cs.princeton.edu/~appel/papers/LAProof.pdf), ARITH 2023.
* A. E. Kellison, J. Hsu, [Numerical Fuzz: A Type System for Rounding Error
  Analysis](https://dl.acm.org/doi/10.1145/3656456), PLDI 2024.
* S. Boldo, G. Melquiond, [Flocq: A Unified Library for Proving Floating-point Algorithms in
  Coq](https://guillaume.melquiond.fr/doc/11-arith20-article.pdf), ARITH 2011.
* S. Boldo et al., [Verified Compilation of Floating-Point
  Computations](https://guillaume.melquiond.fr/doc/14-jar.pdf), JAR 2015 (CompCert).
* D. Menendez, S. Nagarakatte, A. Gupta, [Alive-FP: Automated Verification of Floating Point
  Based Peephole Optimizations in
  LLVM](https://people.cs.rutgers.edu/~santosh.nagarakatte/papers/alive-fp-sas16.pdf), SAS 2016.
* A. Niemetz, M. Preiner, [Bitwuzla](https://cs.stanford.edu/~preiner/publications/2023/NiemetzP-CAV23.pdf),
  CAV 2023.
* Lean 4.12.0 release notes, [`bv_decide`](https://lean-lang.org/doc/reference/latest/releases/v4.12.0/).
* RISC-V ISA manual: [F extension](https://docs.riscv.org/reference/isa/v20260120/unpriv/f-st-ext.html),
  [D extension](https://docs.riscv.org/reference/isa/v20260120/unpriv/d-st-ext.html).
* Arm, FPCR bit assignments, e.g. [Cortex-A72 TRM](http://infocenter.arm.com/help/topic/com.arm.doc.100095_0003_05_en/way1382990760439.html).
* Lean floating-point libraries checked: [FloatLib](https://github.com/lean-dojo/FloatLib),
  [Flean](https://github.com/MinusGix/flean),
  [FloatSpec](https://reservoir.lean-lang.org/@Beneficial-AI-Foundation/FloatSpec),
  [IEEE754](https://github.com/Sparsa/IEEE754),
  [fp.lean](https://reservoir.lean-lang.org/@opencompl/fp-lean).
