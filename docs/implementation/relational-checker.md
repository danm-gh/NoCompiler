# The relational checker

How equivalence of two functions is established. The statements are in [equivalence.md](../specification/equivalence.md); the commands in [cli.md](../reference/cli.md).

The design rule: everything that searches is untrusted and only proposes; a Lean checker that is proved sound decides. A proposal that is wrong is rejected, never believed.

```mermaid
flowchart LR
  pair["two linked functions"] --> route{"route"}
  route -->|"straight-line"| dag["shared-graph checker"]
  route -->|"loop-free with branches (--bv)"| bv["path-pair bv_decide"]
  route -->|"otherwise"| inf["certificate inference (Rust or Lean, untrusted)"]
  inf --> cert["certificate: cuts + invariants"]
  cert --> path["general path checker (Lean, proved sound)"]
  types["typed checker: per-point types"] -.->|"unary facts, checked against the type"| path
  hand["hand-proved lemmas and goals"] -.-> path
  hand -.-> dag
  dag --> thm["PartialEquiv / total equivalence"]
  bv --> thm
  path --> thm
```

Straight-line pairs go to the shared-graph checker (untyped pairs always, typed ones with `--dag` or above 64 instructions each); `--bv` selects the branch checker; `--no-dag` forces the path checker; everything else goes to the path checker.

## Certificates and the path checker

A certificate says which program points of the two functions correspond (cuts) and what holds between their states there:

```
cut L .LBB0_1 R .LBB0_1         # label, label+offset, or 0x… address
  vars k sum                    # the cut's variables
  L a0 = a0 + 8*a2 - 8*k        # a0 alone is its entry value
  L a2 = k
  L free a4                     # value does not matter here
  R a0 = a0 + 8*a2 - 8*k        # registers not given keep their entry value
  R a2 = k
  fact k != 0                   # proved on arrival, assumed after
```

Other lines: `pre` (entry facts), `sep A, LA, B, LB` (the byte ranges `[A, A+LA)` and `[B, B+LB)` neither wrap nor overlap; a precondition of the theorem like `pre`, which lets a load pass a store at a symbolic distance), `slot` (a stack slot's value), `uni` (a fact about one side, from its type), `k 2 1` (visits per side, for unrolled loops). On rejection the reasons come back in the same notation.

`use L t1, …` lines are nonlinear lemma hints. The arithmetic is linear, so a product of two unknowns is an opaque atom, and a row-major bound such as `p·D + oc < P·D` from `p < P` and `oc < D` is out of reach. A hint names a lemma proved once in Lean and its terms; when a condition stays open and a hint's conclusion mentions one of its products, the checker proves the hint's premises under the path and retries with the conclusions as facts. A wrong hint is just not used.

| hint | premises | conclusions |
|---|---|---|
| `use mulLe a, b, c, d, B, D` | `a ≤ b`, `c ≤ d`, `b ≤ B`, `d ≤ D` | `a·c ≤ b·d` |
| `use rowMajor a, b, c, d, B, D` | `a < b`, `c < d`, `b ≤ B`, `d ≤ D` | `a·d + c < b·d` |
| `use mulBound a, b, A, B` | `a ≤ A`, `b ≤ B` | `a·b ≤ A·B` |

Comparisons are unsigned; the constant bounds' product must be below 2^64, so nothing overflows. The Rust inferrer proposes `rowMajor` hints at cuts with two strict bounds on their variables.

The checker runs every left path from the entry or a cut to a return or a cut, then the right side under that path's conditions. Paired ends must both return with equal results and memory, or both reach the same cut and establish its invariant. Symbolic terms are compared after normalisation: linear forms mod 2^64 (products of atoms are atoms with ordered operands, so `(i + 1)·k` and `i·k + k` meet), congruence, loads resolved through stores when the footprints are provably disjoint. Path conditions are decided by the Presburger procedure of the type checker, which produces certificates the Lean side re-checks; searches run beforehand and leave tables Lean re-checks. Stack slots in the invariant let `-O0` code meet register-allocated code. With many conditional branches, block-level cuts avoid an exponential number of paths.

Non-linear facts are decided without leaving the kernel-checkable route by an extended query that adds proved facts for atoms the linear encoding leaves opaque: shifts as quotients by powers of two, the range of 32-bit operations and of products of 32-bit values, masks as remainders, case splits on `ite`, zero tests of `or`/`xor`. A shift by a variable amount the path bounds to few values is split into one case per value (`decSplit_sound`).

## Certificate inference

Two interchangeable proposers, selected with `--infer rust|lean`; the same Lean check decides whatever either proposes.

- **Rust** runs both functions on random inputs, places cuts at loop latches with visit ratios taken from the sampled visit counts (k:1 for unrolled loops), solves each register as an affine term mod 2^64 (and degree-2 terms of a counter and an argument register), and keeps candidate facts that hold in every sample. A sampled discrepancy is diagnostic evidence only. When it proposes nothing, the report gives an `inference_failure.code` (`unsupported_cfg`, `different_loop_structures`, `unsupported_sampling`, `sampling_fuel_exhausted`, `insufficient_usable_samples`, `no_loop_cut_alignment`).
- **Lean** proposes cuts at loop heads and latches from a fixed list of ratios filtered by how the segments end, prunes non-inductive facts (Houdini), and keeps the first certificate the checker accepts.

Callees reached by direct calls and tail calls are run as part of the function: their code is added to the domain, so the theorem speaks of runs that include them.

## Type-guided facts

When both sides are typed, the typed checker's per-point types supply facts the symbolic state cannot derive: loop-invariant index ranges at cuts, values loaded from capabilities, and `where` relations between inputs. Candidates are generated from the type at a cut (address links between a pointer register and its capability, no-wrap of a capability, separation of an exclusive capability from the others), and each is kept only if the type entails it by one Presburger query (`uniCheck_sound` on RV64, `TyView.entails` on the shared view for AArch64 and Thumb-2). The facts then join the path, so a load through a store into a different capability resolves. Soundness rests on the typed checker's per-point invariant: the type at a pc holds at every reachable state there (`equiv_of_sigU` on AArch64 and Thumb-2). Width matters: on Thumb-2 an address link holds modulo 2^32, which a 64-bit fact cannot state, so it is dropped.

## Straight-line code: the shared graph

Loop-free pairs without conditional branches (for example Fiat-Crypto field arithmetic) need no cuts. Both sides run into one graph of linear forms mod 2^64, with carries as atoms (`dag_sound`). The precondition (regions, separation, input ranges) comes from the left `#:` signature; an input range is a `where` fact `0 ≤ f ≤ M` on a field. For typed pairs `dag_equiv_of_typed` gives total equivalence (`"safe": true`); otherwise the result is partial.

## Loop-free code with branches (`--bv`)

Each side's paths are enumerated symbolically; paths may not store or loop. Every pair of paths whose conditions can hold together must agree on the outputs, one `bv_decide` theorem per pair (`bv_equiv`). `--sext` and `--range` become part of the precondition. RV64 only.

## Hand-supplied lemmas and goals

One lemma file (`--lemmas FILE`) holds both kinds of hand-supplied facts:

- **rewrite lemmas** `(lemma …)` for the shared graph: equalities the normal forms cannot reach, typically products of shifted operands;
- **goals** `(goal …)` for the path checker: a condition the checker cannot decide (or decides too slowly), stated as literals no environment satisfies.

```
(lemma mul_pre13
  (vars x y) (when (< x 2^58) (< y 2^57))
  (lhs (mul (* 64 x) (* 128 y))) (rhs (* 8192 (mul x y)))
  (proof lean preshift13.lean mul_pre13))
```

```lean
abbrev HandGoal (e : List (Tm × Bool)) : Prop := ∀ ρ : Env, (∀ q ∈ e, q.1.B ρ = q.2) → False
```

Each is proved by the Lean theorem the file names, else `bv_decide` (native mode only), else `omega`, else not at all. A named proof is checked against the statement (`theorem hg_NAME_ok : HandGoal hg_NAME := @PROOF`), so it counts only if it proves exactly that goal. If one stays open, the verdict is `accept (checker)`: the checker accepts assuming it, and there is no theorem; the run writes `sorry` slots to fill.

`prove` collects goals as it goes: the condition left open on a rejection, and conditions still undecided after `--goal-secs N` seconds. With `--goal-rounds N` it assumes an open goal and checks again, so one run collects them all into `goals.lem`. A proved goal also acts as a fact: on a path that contains all but one of its literals, the negation of the last joins the path, so a hand-proved bound feeds the checker's own arithmetic. Hand proofs may be partial or written for any goal; they never replace the comparison of the two functions with a specification of one.

`nocompiler-rel check` is an untrusted Rust version of the checker (with SMT sweeping through z3 and Bitwuzla) for millisecond verdicts while rewriting; it never yields a theorem.

## Linked code ranges and slices

`nocompiler typed image-proof program.elf --start 0x1000 --end 0x1020 --namespace NS -o NS.lean` exports a virtual address range of an RV64 or AArch64 ELF as literal instruction words with kernel-checked decoding and one step lemma per instruction. `binds` checks that the same words sit at the same addresses in a larger image; `slice` then lifts a theorem about the range to the containing image and domain without restating it (`Slice.rv64Exec`, `Slice.a64Exec`; `Slice.ofSegments` decides from the layout so large images with gaps are cheap). A changed word, a misplaced range or a domain outside the containing one makes the check false. RV64 ranges with compressed instructions use the byte-addressed mixed-width model.

The image export also gives reusable facts about linked code: both edges of a conditional branch, the effective address of an `auipc`-relative load with its read-only literal data, the target and return address of a direct call, and argument-register writes. A proof about one linked layout can thus be replayed against another layout of the same code by supplying the address correspondence; callee entry permissions and return behaviour stay separate obligations.

Calls compose through one interface, `Core.CallTarget`, with a thin adapter per ISA (step relation, pc, link register, stack and link alignment). `Core.CallContract` records target, return address, callee domain, argument registers, frame size and the loans delegated to the callee; `checkedCallReturn` runs the callee proof under the loans alone and resumes the caller at the checked return address (`reach_of_call` per ISA).
