# Functional equivalence of two functions (the relational checker)

The relational checker proves that two functions, an original and a rewrite, compute the same
thing. It works on decoded machine code from the linked ELFs and trusts neither the assembler,
the compiler, nor the author of the rewrite. The statement (`Rel/Spec.lean`) is:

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
| Trusted | `Rel/Spec.lean`, the Lean kernel; with the default `native_decide` also the Lean compiler |
| Untrusted | certificates, inference (Lean and Rust), Presburger / linear-algebra searches, SMT solvers, lemma matching. A wrong certificate is rejected. |
| Partial | `Rel.check_sound`: an accepted certificate gives `PartialEquiv` |
| Total | `Rel.equiv_of_typed`: both signatures type-check, so both runs terminate and meet their specs (incl. callee-saved registers) |
| Left-only | `Rel.equiv_of_typed_left`: if the right signature asks no more (`sigWeaker`), only the left one is assumed |

The type checker, not the relational checker, supplies termination and safety. `--kernel` replaces `native_decide` with `decide +kernel` (standard axioms only, much slower).
Each generated module ends with `#print axioms`, and the JSON verdict lists them.

## Usage

```sh
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_endptr.s            # verdict
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_endptr.s --prove    # theorems
nocompiler equiv prove examples/rel/copysum_l.s examples/rel/copysum_r.s \
    --cert examples/rel/copysum.rel --prove                                    # given certificate
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_wrong.s             # why not equal
```

With `--prove` the module states `partial_equiv`. If both files carry signatures the type
checker accepts, it also states `total_equiv`, and `total_equiv_left` when `sigWeaker` holds.

| option | meaning |
|---|---|
| `LEFT.s[:fn] RIGHT.s[:fn]` | the two functions |
| `--outs a0,a1` | result registers (default `a0`; `''` for `void`) |
| `--zone N` | dead stack bytes (default: the larger signature `stack`) |
| `--pre TERM` | extra entry facts |
| `--cert FILE`, `--infer lean` | use this certificate; infer in Lean instead of Rust |
| `--kernel` | kernel-only proofs |
| `--dag`, `--no-dag`, `--region REG:OFF:LEN[:ro]`, `--lemmas FILE.lem` | straight-line checker: force / skip; regions; rewrite lemmas |
| `--bv`, `--sext REGS`, `--range r:lo:hi` | loop-free branch checker; C `int` arguments; signed ranges |
| `--target aarch64` | force the target (otherwise from the ELF) |
| `--keep DIR`, `--mem`, `--timeout`, … | keep generated files; limits (`REL_MEM` 4G, …) |

Other subcommands: `nocompiler equiv cert to-text|to-lean|explain FILE` (notation documented in
`crates/nocompiler-rel/src/relcert.rs`) and `nocompiler equiv link FILE.s[:fn] DIR`. Output
contracts: [cli.md](cli.md).

## How it works

The driver (`crates/nocompiler-rel/src/prove.rs`) assembles and links both sides and runs `lake`
under the memory cap. Straight-line pairs go to the shared-graph checker (untyped pairs always,
typed ones with `--dag` or above 64 instructions each); `--bv` selects the branch checker;
everything else goes to the general path checker.

### General path checker (`Rel/Check.lean`)

A **certificate** says which program points of the two functions correspond (cuts) and what
holds between their states there. With one, the check is local and takes seconds. A rewriter
should emit it with the rewrite.

```
# excerpt of examples/rel/copysum.rel
cut L .LBB0_1 R .LBB0_1         # label, label+offset, or 0x… address
  vars k sum                    # the cut's variables
  L a0 = a0 + 8*a2 - 8*k        # a0 alone is its entry value
  L a2 = k
  L free a4                     # value does not matter here
  R a0 = a0 + 8*a2 - 8*k        # registers not given keep their entry value
  R a2 = k
  fact k != 0                   # proved on arrival, assumed after
```

Other lines: `pre`, `slot` (a stack slot's value), `uni` (a fact from the type), `k 2 1` (visits
per side, for unrolled loops). On rejection, the reasons come back in the same notation, and
`cert.txt` holds the certificate tried.

The checker runs every left path from the entry or a cut to a return or a cut, then the right
side under that path's conditions. Paired ends must both return with equal results and memory, or
both reach one cut and establish its invariant. Symbolic terms are compared after normalisation
(linear forms mod 2^64, congruence, loads through stores). Path conditions are refuted by the type
checker's Presburger procedure. Searches run beforehand and leave tables the kernel re-checks.
Stack slots in the invariant let `-O0` code meet register-allocated code. With six or more
conditional branches, the driver first tries block-level cuts (`Rel/Refine.lean`) to avoid `2^n`
paths.

### Certificate inference

Without `--cert`, the Rust inferrer runs both functions on random inputs. A run with differing
results is reported as a counterexample. Cuts go at loop heads with visit ratios 1:1, 2:1 or 1:2.
Registers are solved as affine terms mod 2^64, and candidate facts are kept if true in every
sample. Lean (`pickCert`) then drops non-inductive facts and keeps the first certificate the
checker accepts. `--infer lean` uses `Rel/Infer.lean` instead.

### Straight-line code: the shared graph (`Rel/Dag*.lean`)

Loop-free pairs without conditional branches (e.g. Fiat-Crypto field arithmetic) need no cuts.
Both sides run into one graph of linear forms mod 2^64, with carries as atoms (`dag_sound`). The
precondition (regions, separation, input ranges) comes from the left `#:` signature
([syntax.md](syntax.md)). An input range is a `where` fact `0 ≤ f ≤ M` on a field `{k: int(f)}`.
For typed pairs, `dag_equiv_of_typed` gives total equivalence (JSON `"safe": true`); otherwise the
result is partial with `"safe": false`.

Facts the normal forms cannot reach (often products of shifted operands) can be stated as
**rewrite lemmas** (`--lemmas`, example `examples/rel/lemmas/preshift13.lem`):

```
(lemma mul_pre13
  (vars x y) (when (< x 2^58) (< y 2^57))
  (lhs (mul (* 64 x) (* 128 y))) (rhs (* 8192 (mul x y)))
  (proof lean preshift13.lean mul_pre13))
```

Each lemma is proved by the named Lean theorem, else `bv_decide`, else `omega`. If one stays
open, the verdict is `"accept (checker)"` (no theorem) and `NAME.slots.lean` holds the `sorry`
slots to fill. `nocompiler-rel check` is an untrusted Rust version of this checker (with SMT
sweeping via z3 and Bitwuzla) for millisecond verdicts while rewriting.

### Loop-free code with branches (`--bv`, `Rel/BvEquiv.lean`)

Example flags: `--outs a0 --bv --sext a0,a1,a2 --range a2:-31:31`. Each side's paths are enumerated symbolically; paths may not store or loop. Every pair of paths
whose conditions can hold together must agree on the outputs; each pair is one `bv_decide`
theorem (`bv_equiv`). `--sext` and `--range` become part of the precondition. RV64 only.

## Replacement proofs (`verify`)

`nocompiler verify` asks for a kernel-mode RV64 replacement proof and succeeds only with a
theorem, `RelCheck.verified_replacement`. Assuming only the original's entry condition and
signature, it gives:
- the candidate's precondition holds (via `sigWeaker_sound`);
- both runs finish and all finished runs agree (via `equiv_of_typed_left`);
- the candidate runs under the original's permissions and meets the original's postcondition.

The proof is about the decoded words of the selected symbols in the linked ELFs. The CLI hashes
those bytes and re-checks them before reporting success; an ELF changed later must be compared by
digest. Relinking, deployment and the loader are out of scope.

Requirements: two typed RV64 leaf functions with total signatures, and a certificate that
inference finds. The candidate may change input bindings and pure constraints if `sigWeaker`
holds; capabilities, outputs and stack size must match. A larger replacement can fail the
code-range check. `not-established` means either a real difference or a search limit.

## Limits

Rejected on RV64:
- system calls; indirect jumps other than the return; calls out of the region (calls into it are
  followed);
- loads that partially overlap a store, or are at a symbolic distance from it;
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
Covered: d/q loads and stores, `ld1`/`st1`; bitwise ops, `add`, `sub`, `mul`, `mla`, `mls`;
widening `saddl`/`smull`/`smlal`-style ops and unsigned forms; `addv`, `saddlv`, `uaddlv`; `dup`,
`ins`, `umov`, `smov`, `fmov`; `shl`, `ushr`, `sshr`, `ushll`/`sshll`; one `movi` form; `SDOT`/`UDOT`
(assembled with `+dotprod`).

Not covered: saturating, rounding, narrowing, pairwise and permute ops, table lookups,
`ld2`–`ld4`, s-register loads/stores. Vector registers are not observed and cuts do not carry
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

## Tests

`crates/nocompiler-rel/tests/` (`fiat.sh`, `tflm.sh`, `a64*.sh`, `rust-checks.sh`; `FIAT_LEAN=1`,
`TFLM_LEAN=1` add theorems) and `lean/RelTests/` (RV64 cases from `lean/scripts/relcases.py`,
`A64Basic.lean`).
