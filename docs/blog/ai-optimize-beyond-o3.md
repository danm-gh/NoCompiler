---
title: "Let AI Optimize Machine Code Beyond -O3, with Equivalence Proved in Lean 4"
published: false
tags: lean4, formalverification, riscv, compilers
---

What if an AI agent could take a binary that `clang -O3` already optimized, make it faster, and hand you a Lean 4 theorem saying the new code computes the same thing as the old one?

## 1. Why Optimize Beyond the Compiler?

LLVM and GCC are very sophisticated. Still, the machine code they emit with `-O3` is not necessarily optimal for a particular application or core. A general-purpose compiler has to balance compile time, runtime performance, and how broadly an optimization applies. It does not know the input ranges your caller guarantees, the invariants your math relies on, or which core you actually ship on.

That is why hand-written assembly survives in cryptography, DSP and embedded ML. However, hand-optimizing machine code is slow and error-prone, and almost nobody does it.

AI agents change that equation. An agent can propose instruction sequences, measure them and iterate, and it does not need a high-level language as its interface. **Machine code itself becomes a practical optimization target.**

However, there is an obvious problem. A rewrite that passes a million random tests can still be wrong on one input in {% katex inline %} 2^{64} {% endkatex %}. How do we trust it?

{% embed https://github.com/h5i-dev/NoCompiler %}

[NoCompiler](https://github.com/h5i-dev/NoCompiler) is an open-source typed RISC-V assembly framework whose type system is proved sound in Lean 4. On top of its memory-safety checker, it now has a **relational checker**: it proves that two machine-code functions, the compiler's and the agent's, are equivalent.

```mermaid
graph TD
    A["C source"] --> B["clang -O3"]
    B --> C["Original machine code"]
    C --> D["AI agent"]
    D --> E["Candidate machine code"]
    C --> F["NoCompiler relational checker"]
    E --> F
    F -->|"Counterexample"| D
    F -->|"Accepted"| G["Lean 4 theorem: equivalent"]
```

In this article I'll walk through what "equivalent" means for machine code, how the checker proves it without trusting the tools that search for the proof, and what happened when two models were asked to beat `-O3` on firmware kernels.

## 2. What Does "Equivalent" Mean for Machine Code?

### 2.1. Machine States and Finished Runs

NoCompiler reuses the RISC-V semantics of its memory-safety proof. A machine state is

{% katex %}
s = (pc, R, M, E, X)
{% endkatex %}

with registers {% katex inline %} R {% endkatex %}, byte memory {% katex inline %} M {% endkatex %}, an event trace {% katex inline %} E {% endkatex %} and an exit status {% katex inline %} X {% endkatex %}. A function occupies a code region {% katex inline %} D {% endkatex %}, and a state is *final* when it has left that region (the function returned) or the process exited:

{% katex %}
\mathrm{Final}_D(s) \iff s.pc \notin D \;\lor\; s.X \neq \mathrm{none}
{% endkatex %}

A finished run {% katex inline %} \mathrm{Run}(c, D, s, s') {% endkatex %} is the least relation where a final state runs to itself, and a state inside {% katex inline %} D {% endkatex %} that steps to {% katex inline %} s_1 {% endkatex %} runs wherever {% katex inline %} s_1 {% endkatex %} runs:

{% katex %}
\frac{\mathrm{Final}_D(s)}{\mathrm{Run}(c,D,s,s)}
\qquad
\frac{s.pc \in D \quad \mathrm{Step}(c,\top,s,s_1) \quad \mathrm{Run}(c,D,s_1,s')}{\mathrm{Run}(c,D,s,s')}
{% endkatex %}

Note what is *not* here: no termination requirement and no memory permission. Those are the type checker's job (Section 2.4).

### 2.2. What the Caller Can Observe

Two functions are interchangeable if no caller can tell them apart. An observation {% katex inline %} o = (\mathit{outs}, \mathit{zone}) {% endkatex %} names the result registers (e.g. `a0`) and how many stack bytes below the entry `sp` are scratch. Writing {% katex inline %} S_z(s_0) {% endkatex %} for those {% katex inline %} z {% endkatex %} bytes:

{% katex %}
\begin{aligned}
\mathrm{ObsEq}_o(s_0, s_L, s_R) \iff\ & s_L.pc = s_R.pc \;\land\; s_L.X = s_R.X \;\land\; s_L.E = s_R.E \\
&\land\ \forall r \in o.\mathit{outs}.\ s_L.R(r) = s_R.R(r) \\
&\land\ \forall x \notin S_{o.\mathit{zone}}(s_0).\ s_L.M(x) = s_R.M(x)
\end{aligned}
{% endkatex %}

Everything else may differ: scratch registers, dead stack frames, and of course the number of instructions executed. That last freedom is the whole point.

### 2.3. Partial Equivalence

Now the statement itself. Both functions start from **the same state**, with only the program counter changed, which is exactly what replacing one function with the other at a call site means:

{% katex %}
\begin{aligned}
\mathrm{PE}(c_L, c_R, \mathrm{Pre}, o) \iff\ \forall s\, s_L\, s_R.\ & s.pc = e_L \land \mathrm{RelEntry}(s) \land \mathrm{Pre}(s) \\
&\land \mathrm{Run}(c_L, D_L, s, s_L) \\
&\land \mathrm{Run}(c_R, D_R, s[pc := e_R], s_R) \\
&\Rightarrow \mathrm{ObsEq}_o(s, s_L, s_R)
\end{aligned}
{% endkatex %}

```mermaid
graph TD
    S["Entry state s (pc = eL)"] -->|"Run original cL"| L["Final state sL"]
    S -->|"set pc := eR"| S2["Same state, pc = eR"]
    S2 -->|"Run rewrite cR"| R["Final state sR"]
    L ---|"ObsEq: same results, same memory, same trace"| R
```

This is in Lean as `PartialEquiv` in `lean/NoCompiler/Rel/Spec.lean`, next to the machine model.

### 2.4. From Partial to Total: Reusing the Type Checker

Partial equivalence says nothing about runs that never finish. An AI-generated version could loop forever while scribbling over memory it does not own, and {% katex inline %} \mathrm{PE} {% endkatex %} would hold vacuously.

So the relational checker deliberately does not reason about termination or faults. NoCompiler's type checker already proves, for each function separately, a property `Meets`: the function terminates, never faults, touches only its capabilities and its stack, and returns as its signature says. Combining the two:

{% katex %}
\mathrm{Meets}(c_L) \;\land\; \mathrm{Meets}(c_R) \;\land\; \mathrm{PE}(c_L, c_R, \mathrm{Pre}, o) \;\Rightarrow\; \text{total equivalence}
{% endkatex %}

That is, from every admitted entry state both runs exist, both meet their specifications, and any two of them are observably equal (`Rel.equiv_of_meets`).

```mermaid
graph TD
    A["Type checker: Meets(cL)"] --> D["Total equivalence"]
    B["Type checker: Meets(cR)"] --> D
    C["Relational checker: PE(cL, cR, Pre, o)"] --> D
```

One more guard: a rewrite cannot "prove" itself equivalent by quietly demanding more of its caller. When the rewrite's signature asks no more than the original's, the equivalence holds on *every* input of the original (`sigWeaker_sound`, `equiv_of_sig_left`).

## 3. Preconditions: Where `-O3` Leaves Room

Most of the interesting rewrites are only correct under facts the compiler could not exploit. NoCompiler makes those facts explicit. For a register {% katex inline %} r {% endkatex %}:

{% katex %}
\begin{aligned}
\mathrm{Sext}_r(s) &\iff s.R(r) = \mathrm{sext}(s.R(r)) \\
\mathrm{InRange}_{r,l,u}(s) &\iff l \le \mathrm{toInt}(s.R(r)) \le u
\end{aligned}
{% endkatex %}

The first says an `int` argument arrives sign-extended, as the RV64 LP64 calling convention guarantees. Buffers become pairwise-disjoint regions and bounded input words:

{% katex %}
\mathrm{RegionsOk}_G(s) \iff \forall i \neq j.\ g_i(s) \cap g_j(s) = \emptyset
{% endkatex %}

The Rust front end derives these from the original function's signature, the same one the memory-safety checker reads.

### 3.1. A Running Example: TFLite Micro Requantization

TensorFlow Lite Micro rescales int32 accumulators with `MultiplyByQuantizedMultiplier`: a saturating, rounding, doubling high multiply followed by a rounding division by a power of two.

```c
static inline int32_t saturating_rounding_doubling_high_mul(int32_t a, int32_t b) {
  _Bool overflow = a == b && a == INT32_MIN;
  int64_t ab_64 = (int64_t)a * (int64_t)b;
  int32_t nudge = ab_64 >= 0 ? (1 << 30) : (1 - (1 << 30));
  int32_t ab_x2_high32 = (int32_t)((ab_64 + nudge) / (INT64_C(1) << 31));
  return overflow ? INT32_MAX : ab_x2_high32;
}
```

Clang 15 `-O3` compiles the whole function into **34 instructions with five conditional branches**. Both models independently found a **branchless 19-instruction** version. This one is by `gpt-6.2-sol`:

```asm
MultiplyByQuantizedMultiplier:
    # Prepare the clamp and Q31 nudge before the multiply for U74.
    max     a3, a2, zero
    lui     a7, 0x80000
    sllw    a0, a0, a3
    min     a2, zero, a2
    addiw   a7, a7, -1
    lui     a5, 0x40000
    li      a4, 1
    mul     a0, a0, a1
    neg     a2, a2
    add     a0, a0, a5
    sll     a4, a4, a2
    srai    a5, a0, 63
    # Extract the Q31 quotient and clamp the sole positive overflow.
    srai    a0, a0, 31
    addi    a6, a2, 1
    add     a4, a4, a5
    min     a0, a0, a7
    # Divide the doubled numerator by 2^(k+1), including k=0.
    sh1add  a0, a0, a4
    sra     a0, a0, a6
    ret
```

It computes the first rounding as an arithmetic shift of a biased product, clamps the single overflow case with `min`, and folds the second rounding into `sh1add` and `sra`. Notice `mul a0, a0, a1`: it multiplies `a1` **without sign-extending it first**. That is only correct because of the calling convention. So the precondition is

{% katex %}
\mathrm{Pre} = \mathrm{Sext}_{a_0} \land \mathrm{Sext}_{a_1} \land \mathrm{Sext}_{a_2} \land \mathrm{InRange}_{a_2,-31,31}
{% endkatex %}

and the command is:

```sh
nocompiler equiv prove requant_O3.s:MultiplyByQuantizedMultiplier \
    requant_branchless.s:MultiplyByQuantizedMultiplier \
    --outs a0 --bv --sext a0,a1,a2 --range a2:-31:31 --prove
```

## 4. How the Checker Proves It

### 4.1. Untrusted Search, Trusted Check

Proving equivalence of arbitrary machine code is undecidable, and asking an SMT solver about a whole optimized function usually times out. NoCompiler splits the work the same way its type checker does:

- **Untrusted, fast.** A Rust tool (`nocompiler-rel`) executes both functions symbolically, normalizes the arithmetic, sweeps with SMT solvers and proposes a *certificate*. It gives a verdict in 0.01–60 s, fast enough to sit inside the agent's loop.
- **Trusted, small.** Each Lean checker is a Boolean function proved to imply {% katex inline %} \mathrm{PE} {% endkatex %}. Evaluating it on the two images *is* the proof.

```mermaid
graph TD
    A["Agent / search / human"] -->|"rewrite cR"| B["Rust tool: symbolic execution, normal forms, SMT sweep"]
    B -->|"certificate (data)"| C["Lean checker (Boolean function)"]
    C -->|"evaluates to true"| D["Theorem: PE(cL, cR, Pre, o)"]
    B -->|"counterexample"| A
```

The SMT solvers only search. No theorem depends on them.

### 4.2. Branchy Code: Path Pairs and Bit-Vectors

For small loop-free kernels like the requantization, Lean enumerates the paths of each side with a symbolic explorer proved sound (`explore_sound`). Each finished path yields a pair {% katex inline %} (t, P) {% endkatex %}: the terms of the observed registers and the path condition, both over the entry registers.

The two sides agree if, whenever a path on the left and a path on the right are both taken from the same admissible entry state {% katex inline %} s {% endkatex %} (environment {% katex inline %} \rho_s {% endkatex %}), they compute the same results:

{% katex %}
\begin{aligned}
\mathrm{Agree}(\mathrm{Pre}, O_L, O_R) \iff\ & \forall s.\ \mathrm{Pre}(s) \Rightarrow
\forall (t_L, P_L) \in O_L,\ (t_R, P_R) \in O_R. \\
&\ P_L(\rho_s) \land P_R(\rho_s) \Rightarrow t_L(\rho_s) = t_R(\rho_s)
\end{aligned}
{% endkatex %}

The theorem `bv_equiv` then says:

{% katex %}
\mathrm{Agree}(\mathrm{Pre}, O_L, O_R) \;\Rightarrow\; \mathrm{PE}(c_L, c_R, \mathrm{Pre}, (\mathit{outs}, 0))
{% endkatex %}

Each path pair becomes one small bit-vector goal (`pair_i_j`), closed by `bv_decide`, instead of one big query about the whole function.

### 4.3. Loops: Path-Based Certificates

For loops, a certificate pairs *cut points* on both sides, each with a relational invariant: the value of every register on each side, written as a term over the entry registers and the cut's variables. A cut can also say which visit it is, so a loop unrolled twice can meet the original loop at every second iteration.

The checker walks the product program segment by segment and the soundness theorem is

{% katex %}
\mathrm{check}(c_L, c_R, X) = \mathit{true} \;\Rightarrow\; \mathrm{PE}(c_L, c_R, X.\mathrm{Pre}, X.\mathit{obs})
{% endkatex %}

The certificate {% katex inline %} X {% endkatex %} is untrusted. The Rust tool infers it by running both functions on shared random inputs, solving for affine relations over {% katex inline %} \mathbb{Z}/2^{64} {% endkatex %}, and letting Lean prune the facts that are not inductive.

### 4.4. Bit-Split Arithmetic and Rewrite Lemmas

Crypto kernels are the hardest case: a rewrite can split a 128-bit accumulator differently or pre-shift its operands so that no intermediate value of one program appears in the other. A third checker handles straight-line code like this with normal forms for bit-split arithmetic, where carries become telescoping overflow atoms.

When the normal forms are not enough, the gap becomes a **rewrite lemma**: a small bit-vector statement whose proof is a hypothesis of the soundness theorem. `bv_decide`, `omega`, a person or a language model can discharge it. In the experiments below, both models wrote the Lean proof for `fix16_lerp16` themselves, because it needs distributivity of the product.

## 5. Experiment: Beating `-O3` on Firmware Kernels

### 5.1. Setup

- **Kernels:** TensorFlow Lite Micro, libfixmath and ESP-DSP.
- **Producers:** Claude Sonnet 5.5 and `gpt-6.2-sol`. Both ran in the same harness (Codex CLI) with the same brief and sources, and had **30 minutes per function**.
- **Baseline:** clang 15 `-O3`, which is also the left side of every proof. For reference, the fastest clang 23 build with `-mtune` set to the modeled core is included.
- **Cost model:** llvm-mca cycles per call (RV64IM+Zba+Zbb), not hardware measurements.

### 5.2. Results

SiFive U74 (in-order), llvm-mca cycles per call. Lower is better.

| Function | clang 15 `-O3` | Sonnet 5.5 | `gpt-6.2-sol` | best clang 23 `-mtune` |
| --- | ---: | ---: | ---: | ---: |
| TFLM `MultiplyByQuantizedMultiplier` | 20.0 | 12.0 (−40%) | **11.0 (−45%)** | 18.0 (−10%) |
| TFLM `RoundingDivideByPOT` | 7.0 | **5.0 (−29%)** | **5.0 (−29%)** | 7.0 |
| libfixmath `fix16_mul` | 9.0 | 8.0 (−11%) | **7.0 (−22%)** | 9.0 |
| libfixmath `fix16_sadd` | 8.0 | 4.0 (−50%) | **3.0 (−62%)** | 7.0 (−12%) |
| libfixmath `fix16_lerp16` | 9.0 | 7.0 (−22%) | **5.0 (−44%)** | 8.0 (−11%) |
| ESP-DSP `dsps_dp_s8_ansi`, n=128 | 585 | 424 (−28%) | **377 (−36%)** | 404 (−31%) |

SiFive P670 (out-of-order):

| Function | clang 15 `-O3` | Sonnet 5.5 | `gpt-6.2-sol` | best clang 23 `-mtune` |
| --- | ---: | ---: | ---: | ---: |
| TFLM `MultiplyByQuantizedMultiplier` | 12.3 | **8.0 (−35%)** | **8.0 (−35%)** | 12.0 (−2%) |
| TFLM `RoundingDivideByPOT` | 5.0 | **3.0 (−40%)** | 4.0 (−20%) | 5.0 |
| libfixmath `fix16_mul` | **6.0** | **6.0 (±0%)** | **6.0 (±0%)** | **6.0** |
| libfixmath `fix16_sadd` | 3.1 | 3.0 (−1%) | **1.0 (−66%)** | 3.1 |
| libfixmath `fix16_lerp16` | 5.0 | 6.0 (+19%) | **4.0 (−20%)** | 5.0 |
| ESP-DSP `dsps_dp_s8_ansi`, n=128 | 148 | 147 (±0%) | **144 (−3%)** | 148 |

Every AI-written entry in these tables has a Lean 4 theorem. For the scalar kernels it is partial equivalence under the int32 calling convention. For `dsps_dp_s8_ansi` it is partial equivalence of a loop (Sonnet) and total equivalence (`gpt-6.2-sol`).

A few things stand out:

- **Gains depend on the core.** On the out-of-order P670 the hardware already hides much of what the rewrites remove, and Sonnet's `fix16_lerp16` is 19% *slower* there while faster on the U74.
- **Paths matter for branchy code.** The cycle counts are for one stated path. Clang's saturation shortcut in the requantization (15.0 cycles on the U74, 6.3–6.6 on the P670) is still faster than either branchless rewrite on that path.
- **Newer compilers close only part of the gap.** clang 23 with the right `-mtune` gains up to 31% on the dot product, but on most kernels it matches clang 15.

### 5.3. What Happens When the Rewrite Is Wrong?

`gpt-6.2-sol`'s fastest `fix16_lerp16` multiplies the endpoint difference by {% katex inline %} f \ll 48 {% endkatex %} and reads the result from `mulhu`. That is correct only for a fraction {% katex inline %} f < 2^{16} {% endkatex %}. Without that precondition the Rust checker immediately returns a counterexample:

{% katex %}
a = 0,\quad b = 1,\quad f = 2^{16} \quad\Rightarrow\quad \text{original} = 1,\ \ \text{rewrite} = 0
{% endkatex %}

The rewrite's Lean theorem carries {% katex inline %} f < 2^{16} {% endkatex %} as a precondition, so it is a true statement about a narrower contract, and you can see exactly what that contract is. This is the loop the agent lives in: propose, get a counterexample, fix or narrow, and only accepted rewrites become theorems.

## 6. What Is Trusted, and What Is Not Yet Done

- The checks are evaluated natively, so the theorems trust the Lean compiler in addition to the kernel (plus the standard axioms `propext`, `Classical.choice` and `Quot.sound`).
- For the bit-vector and DAG checkers, the precondition is a stated hypothesis. The Rust tool derives it from the signature, but a Lean lemma connecting the two is still in progress.
- Calls to unknown code, system calls and indirect jumps are rejected. Path enumeration grows with the product of both sides' path counts, so it suits small kernels.
- Cycle counts come from llvm-mca models, not hardware, and the model comparison covers six kernels with one run each. It shows what each model produced, not which model is better.

## 7. Conclusion

Not only compilers can optimize machine code: a language model can improve on `-O3`, *provided its output is proved equivalent*. NoCompiler is still early, and the next steps are broader instruction-set support, more automation, larger programs and real hardware. If you work on embedded systems, robotics, cryptography or performance-critical code, I would love your feedback.

Rather than asking whether we can trust AI-generated machine code, we should build systems that let us prove the properties we require of it.

- GitHub: https://github.com/h5i-dev/NoCompiler
- Website: https://nocompiler.dev/
- Paper: `docs/paper/nocompiler-equivalence-paper.pdf` in the repository
