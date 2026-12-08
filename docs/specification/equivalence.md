# Functional equivalence of two functions

The relational checker proves that two functions, an original (left) and a rewrite (right), compute the same thing. It works on the decoded machine code of the linked images, so it trusts neither the assembler, the compiler, nor the author of the rewrite. How the checker establishes the statement is in [relational-checker.md](../implementation/relational-checker.md); the commands are in [cli.md](../reference/cli.md); replacing functions inside a whole program is in [replacement.md](replacement.md).

## The statement

```lean
def PartialEquiv cL DL eL cR DR eR pre o : Prop :=
  ∀ s sL sR, s.pc = eL → RelEntry DL DR s → pre s →
    Run cL DL s sL → Run cR DR (s.setPc eR) sR → o.Eq s sL sR
```

Both sides start in the same state; only the pc differs. `Run c D s s'` is a finished run: it stays in the domain `D` (the function and everything it calls) and ends at the first state outside it. Two finished runs must agree on the return pc, the exit status, the system-call trace, the result registers `o.outs`, and all memory except the zone `o.zone` (dead stack bytes below the entry `sp`). Other registers and the instruction count may differ.

`PartialEquiv` says nothing about runs that do not finish. Total equivalence adds termination and safety, which come from the type checker, not from the relational checker:

| Theorem | Gives | From |
|---|---|---|
| `Rel.check_sound` | `PartialEquiv` | an accepted certificate |
| `Rel.equiv_of_typed` | total equivalence: both runs terminate, are memory safe, meet their signatures (callee-saved registers included) and agree | both signatures type-check, plus an accepted certificate |
| `Rel.equiv_of_typed_left` | the same, assuming only the left signature | the right signature asks no more than the left (`sigWeaker`) |

```mermaid
flowchart LR
  cert["certificate (untrusted)"] --> chk["Lean relational checker"]
  chk -->|check_sound| pe["PartialEquiv"]
  tyL["left signature type-checks"] --> tot["total equivalence"]
  tyR["right signature type-checks, or sigWeaker"] --> tot
  pe --> tot
```

## Trust

The statement and the machine model are trusted; everything that searches is not.

| Trusted | the definition of `PartialEquiv` and of each ISA's machine; the Lean kernel; in the default native mode also the Lean compiler (`native_decide`, `bv_decide`) |
|---|---|
| Untrusted | certificates, certificate inference (Rust and Lean), Presburger and linear-algebra searches, SMT solvers, lemma matching. A wrong certificate is rejected. |

`--kernel-only` replaces native evaluation by kernel reduction (standard axioms only, much slower). Every generated module prints its axioms, and the JSON verdict lists them ([trust.md](../trust.md)).

## RV64

Rejected:

- system calls; indirect jumps other than the return; calls out of the compared code (calls into it are followed);
- loads that partially overlap a store, or are at a distance from it the checker cannot decide (a certificate's `sep` ranges can show they miss);
- loops needing an alignment the inference does not find, or an invariant outside what the checker can express (affine relations over registers and stack slots, plus products with the loop counter).

## AArch64

The ISA comes from the ELF or `--target aarch64`; usage is the same. The statement additionally compares the AAPCS64 callee-saved registers (x19–x29, sp). For typed pairs every output register of the signature is observed, so a promised result cannot be hidden. `A64.Rel.equiv_of_sig` and `equiv_of_sig_left` give total and left-only equivalence. The checker is the ISA-generic one, with the AArch64 symbolic step proved against the vendored Arm model's evaluator.

- Flags N, Z, C, V are conditions, so `cmp; b.lt` meets `blt`; `csel` is a conditional term. A flag the checker cannot express is rejected when it is read.
- `bl` into the image is executed inline, so `-O0` code with helper calls can meet `-O2` code. Calls out of the image and `svc` are rejected.
- Vector registers (NEON) are held as lanes of 8, 16, 32 or 64 bits and recombined to the arrangement each instruction reads, so `ldr q` in 32-bit lanes meets scalar `ldr w`. Covered: loads and stores of d/q registers, `ld1`/`st1`/`ld1r`, bitwise and integer lane arithmetic, widening multiplies and adds, across-lane sums, lane moves, shifts, `SDOT`/`UDOT`. Not covered: saturating, rounding, narrowing, pairwise and permute operations, table lookups, `ld2`–`ld4`. Vector registers are not carried across cuts, so a loop with a vector accumulator is rejected.
- Floating point: an FP operation is an uninterpreted function of its operands' bits (FPCR = 0). Equal operations on equal operands give equal results, so pairs with the same FP operations and different integer code are proved bit for bit; reordering, contraction (`fmadd` for `fmul` + `fadd`) or swapped operands are rejected. FPSR, half precision and vector FP are not modelled.

For bounded loops that the checker cannot cut, `A64.Rel.exec_of_loop` lets a hand proof use an invariant indexed by the number of iterations left, relating vector lanes, registers and memory of both sides; `Rel.exec_of_common_reach` interleaves common steps with checked regions when both images reach the same state.

## ARMv7E-M / Thumb-2 (experimental)

Equivalence goes through the same generic relational checker (`Armv7em.Rel.check`, `check_sound`), loops included, with 32-bit wraparound. It is ABI-level function equivalence: APSR (N, Z, C, V, Q) and the memory access trace are not observed. Floating-point and system instructions are refused; DSP instructions need the DSP profile. The ISA model is described in [isa.md](../implementation/isa.md).
