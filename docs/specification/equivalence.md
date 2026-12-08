# Functional equivalence of two functions

The relational checker proves that two functions, an original and a rewrite, compute the same
thing. It works on decoded machine code from the linked ELFs and trusts neither the assembler,
the compiler, nor the author of the rewrite. The statement (`Rel/Spec/Equiv.lean`) is:

```lean
def PartialEquiv cL DL eL cR DR eR pre o : Prop :=
  ∀ s sL sR, s.pc = eL → RelEntry DL DR s → pre s →
    Run cL DL s sL → Run cR DR (s.setPc eR) sR → o.Eq s sL sR
```

Both sides start in the same state (only the pc differs). Finished runs must agree on the return
pc, exit status, trace, the result registers `o.outs`, and all memory except the `o.zone` dead
stack bytes below the entry `sp`. Other registers and the instruction count may differ.

| | |
|---|---|
| Trusted | `Rel/Spec/Equiv.lean`, the Lean kernel; with the default `native_decide` also the Lean compiler |
| Untrusted | certificates, inference (Lean and Rust), Presburger / linear-algebra searches, SMT solvers, lemma matching. A wrong certificate is rejected. |
| Partial | `Rel.check_sound`: an accepted certificate gives `PartialEquiv` |
| Total | `Rel.equiv_of_typed`: both signatures type-check, so both runs terminate and meet their specs (incl. callee-saved registers) |
| Left-only | `Rel.equiv_of_typed_left`: if the right signature asks no more (`sigWeaker`), only the left one is assumed |

The type checker, not the relational checker, supplies termination and safety. `--kernel` replaces `native_decide` with `decide +kernel` (standard axioms only, much slower).
Each generated module ends with `#print axioms`, and the JSON verdict lists them.

How the checker establishes it: [implementation/relational-checker.md](../implementation/relational-checker.md).
Commands and options: [reference/cli.md](../reference/cli.md#equivalence-equiv-prove-options). Whole-program replacement:
[replacement.md](replacement.md).

## Limits

Rejected on RV64:
- system calls; indirect jumps other than the return; calls out of the region (calls into it are
  followed);
- loads that partially overlap a store, or are at a symbolic distance from it unless the path
  shows they miss (e.g. from a certificate's `sep` ranges);
- loops needing a ratio other than 1:1, 2:1, 1:2, or an invariant not affine in registers and
  stack slots;
- against `-O0`, loops that read an array between their own stack stores.

## AArch64

The target comes from the ELF or `--target aarch64`; usage is the same. The statement
(`A64/Rel/Spec.lean`) additionally compares the AAPCS64 callee-saved registers (x19–x29, sp). For
typed pairs, every signature output register is added to `outs`, so a promised result cannot be
hidden. `A64.Rel.equiv_of_sig` and `equiv_of_sig_left` give total and left-only equivalence.

The checker is the generic one in `Rel/Gen/`, with the AArch64 symbolic step proved against
upstream's evaluator (`A64/Rel/Sound*.lean`). Inference runs in Lean only. Certificates name
registers `x0`..`x30`, `sp`. Differences from RV64:

- Flags N, Z, C, V are conditions, so `cmp; b.lt` meets `blt`; `csel` is a conditional term. A
  flag the checker cannot express is rejected when read.
- `adc`/`sbc` and flag-setting forms are covered (V unknown after them); 32-bit `extr` is not.
- `bl` into the image is executed inline, so `-O0` with helper calls can meet `-O2`. Calls out of
  the image and `svc` are rejected.
- The default zone is the larger stack frame.
- The shared-graph checker (`A64/Rel/Dag*.lean`) handles straight-line code and in-image calls,
  but no SIMD, FP or one-operand ops (`clz`, `rev`). There is no `--bv`.
- Not expressible: an unrolled loop with a remainder loop; two calls to a callee known only by
  its signature. Kernel proofs of large pairs can exceed 12 GB; use the native proof.

### Vector registers (NEON) and dot product (`A64/Rel/Vec*.lean`)

The symbolic state holds the 32 vector registers as lanes of 8, 16, 32 or 64 bits. Lanes are
recombined to the arrangement each instruction reads, so `ldr q` in 32-bit lanes meets scalar
`ldr w`, and `smull`/`smlal` meet `ldrsh`/`madd`.
Covered: d/q loads and stores, s-register stores, `ld1`/`st1`, `ld1r`; bitwise ops, `add`, `sub`, `mul`, `mla`, `mls`;
widening `saddl`/`smull`/`smlal`-style ops and unsigned forms; `addv`, `saddlv`, `uaddlv`; `dup`,
`ins`, `umov`, `smov`, `fmov`; `shl`, `ushr`, `sshr`, `ushll`/`sshll`; one `movi` form; `SDOT`/`UDOT`
(assembled with `+dotprod`).

Not covered: saturating, rounding, narrowing, pairwise and permute ops, table lookups,
`ld2`–`ld4`, s-register loads. Vector registers are not observed and cuts do not carry
them, so a loop with a vector accumulator is rejected. Straight-line kernels and loops that
rebuild vector state each iteration work. Examples: `examples/rel/a64/neon`.


### Floating point (`A64/Rel/SoundFp.lean`)

An FP operation is an uninterpreted function of its operands' bits, interpreted by upstream's
semantics with FPCR 0. The checker only knows that the same operation on equal operands gives
equal results. So pairs with the same FP operations and different integer code are checked bit
for bit. Reordering, contraction (`fmadd` for `fmul` + `fadd`) or swapped operands are rejected.
Covered: scalar single/double arithmetic, fused multiply-add, `fabs`, `fneg`, `fsqrt`, `fcvt`,
`fcmp`/`fcmpe`, `fcsel`, and conversions to and from integers. FPSR is not modelled. Half
precision and vector FP are not covered. Example: `examples/rel/a64/neon/fp.c`.


## Composing verified replacement regions

`NoCompiler.Rel.Compose` provides Lean rules for interleaving common steps and checked
replacement regions. Each region proves that both images safely reach the same complete
machine state. The caller supplies a common derivation, including the legal starting states,
control flow outside the changed regions, and the facts required by each region. The rule
then yields safe reachability on both images. The CLI still checks individual proof targets.

For bounded AArch64 loops, `NoCompiler.A64.Rel.exec_of_loop` accepts an invariant
indexed by the number of iterations remaining. The invariant can relate vector
lanes, general-purpose registers and memory at the two concrete boundaries.
Prove one iteration of each image with its own actual exit state and establish
the invariant with the count decremented. At count zero, the invariant must
establish that both states have left their respective domains. The theorem
then produces permission-checked executions through the complete loop.
`examples/rel/a64/neon/LoopCarry.lean` shows the rule with exact SIMD add
opcodes carrying V0 across a cut, with only V0 and V2 constrained to agree.


## ARMv7E-M Thumb-2 (Cortex-M4/M7)

`safe image-proof` accepts linked (`ET_EXEC`) `EM_ARM` images that the loader classifies as T32 with an
ARMv7-M/ARMv7E-M `.ARM.attributes` architecture and splits the range into 16/32-bit
instructions as the Lean fetch does. `NoCompiler.Armv7em.CallProof.thumbTarget` is the
`Core.CallTarget` adapter (AAPCS 8-byte `sp`, Thumb bit in `lr`, no `EXC_RETURN`, return
target `lr & ~1` outside the callee); everything else is the shared interface. On the
clang/lld Cortex-M4 and Cortex-M7 ELFs in `fixtures/armv7em`:

* `lean/RelTests/Armv7emTyped.lean`: the Thumb-2 typed checker accepts `copy_pair` (base
  profile) and `sat_add`/`mac16` (DSP profile) on both images, `Fn.check_sound` lifts each
  acceptance to `Meets`, and the negative cases are rejected.
* `lean/RelTests/Armv7emLoop.lean`: loops. `sum_words` (read-only borrow) and `fill_words`
  (read-write borrow, IT-block `bxeq lr` return) are checked with a declared loop invariant and
  measure on both images (the M4 build pads the loop head with a `nop`, so its record differs)
  and lifted to `Meets`; negative cases cover short and read-only borrows, missing alignment,
  missing or non-decreasing measures and a too-weak invariant.
* `lean/RelTests/Armv7emCall.lean`: `reset`'s `bl copy_pair` composed with
  `checkedCallReturn`, with the callee proved under its loans; negative contract checks.
* `lean/RelTests/Armv7emEquiv.lean`: the M4 (`ldrd`/`strd`) and M7 (interleaved `ldr`/`str`)
  compilations of `init_pair` end in the same state (`Core.equiv_of_exec`).

Floating-point and system instructions decode to `fpUnsupported`/`sysUnsupported` and are
refused; DSP instructions need `Profile.withDsp`. Open: the typed checker treats `movt` as
producing an unknown word, so `reset`, which builds the global buffer addresses with
`movw`/`movt`, is covered by the call proof above and not by `Prog.check`. Equivalence goes
through the shared relational checker (`Armv7em.Rel.check`, `check_sound`), loops included
(`sum_words` and `fill_words` in `Armv7emEquiv`); `lean/RelTests/Armv7emWrap/` tests the 32-bit
wraparound. The equivalence is ABI-level function equivalence: APSR (N, Z, C, V, Q) and the
access trace are not observed ([what is compared](../implementation/isa/armv7em.md#what-relational-equivalence-means-abi-level-function-equivalence)).
The back end is experimental (no FPU):
see [docs/implementation/isa/armv7em.md](../implementation/isa/armv7em.md).
