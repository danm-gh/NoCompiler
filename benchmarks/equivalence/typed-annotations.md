# Typed F3 mode: annotated files

Typed mode is a separate F3 mode, run only on request (`run_f3.py --modes typed`). It reruns a pair
on annotated copies of the corpus files, with the same flags as automatic mode. Its results are
reported as **typed (annotations supplied)** and never mixed with automatic or assisted numbers.
User decision of 2026-12-06 13:25:

1. Only annotations the typed checker checks: `#: fn` signatures, `#: inv` at loop heads, and
   `#: join` at join points. There are no unchecked specifications.
2. Results are a separate mode, labelled as annotated.
3. This file lists every annotated file, with the reason for each annotation.

## How a copy is made

- `corpus/<isa>/<group>/typed/<file>` is a copy of `corpus/<isa>/<group>/<file>`. It is made in
  two steps:
  - `tools/typed_copy.py labels SRC DST` renames numeric local labels (`1:`, `1b`, `2f`) to
    `.L<function>_<n>`, because the typed frontend reads only named labels;
  - the annotations are added as `#:` comment lines.
- `tools/typed_copy.py same SRC DST` checks that the copy assembles to the same `.text` bytes as
  the original. Every copy listed here passes this check, so the checked code is exactly the
  corpus code.
- `nocompiler safe check DST` must report `checked` for every annotated function.
- A pair runs in typed mode when both of its functions have a signature in the copy.
- A signature states the pair's manifest precondition and nothing more:
  - a pointer argument and its buffer become a `borrow … ↦ bytes[…] ro|rw`;
  - `count:N` becomes `where n ≤ N`;
  - `u64` becomes `u64(…)` or `int(…)`;
  - a buffer's bytes not wrapping past `2^64` is stated as `where ρ + 8n < 2^64`. A bytes
    capability allows `base + len = 2^64`, and the automatic certificates assume
    `x0 <=u x0 + 8*x1`, which the signature must then give. For fuse, the two buffers' disjointness
    (`ρ + 8n ≤ σ ∨ σ + 8n ≤ ρ`) is stated the same way. Both are facts of the pair's manifest
    (non-wrapping, separate buffers), not new assumptions.
- The relational theorem's entry facts are re-checked against these signatures (`sigPreOk2`), so
  a signature cannot assume more than the theorem states.

## Files

### corpus/a64/c1-loops/typed/loops.s

The copy passes `same`: 656 bytes of `.text`.

| function | annotations | reason |
|---|---|---|
| sum_l | signature; `inv` at the loop head (index k, 0 ≤ k ≤ n) | left side of rotate, endptr, unroll2, unroll4 |
| rotate_r | signature; `inv` (0 ≤ k < n) | right side of rotate |
| unroll4_r | signature; `inv` at both loops; `join` at the remainder entry (two predecessors) | right side of unroll4 |
| licm_l, licm_r | signature (pointer, count, c); `inv` (remaining count k) | licm |
| ivsr_l, ivsr_r | signature (`u64` count, multiplier); `inv` | ivsr |
| gauss_l, gauss_r | signature (`u64` count ≤ 200); `inv` in gauss_l (gauss_r has no loop) | gauss |
| fuse_l, fuse_r, fuse_bad | signature (two read-only buffers); `inv` at each loop | fuse, fission, fuse-bad (semantic negative) |

Not annotated:
- **endptr_r**: the loop's variable can only be fixed through the pointer (`x0 = ρ + 8k`), and
  the AArch64 frontend does not support `with` hints yet ("'with' hints are not supported for
  AArch64 yet").
- **bound_bad**: it reads one element past the buffer (`b.lo` on `n < k`), so the typed checker
  correctly rejects it. A semantic negative with no typed version.
- **unroll2_r**: the unroll2 pair's precondition `x1 % 2 == 0` belongs to the pair, not to
  either function. A signature with `2 ∣ n` would also turn the unroll2-nopre negative into a
  pair over even n only. Left out.

## Results (typed, annotations supplied)

c1-loops, native then kernel, 600 s limit, same binary and flags as automatic. Measured on
rel/tg-cut-facts 38cfbd6a (merged as #138). These numbers are **typed mode with annotations
supplied** and are not part of the automatic or assisted F3 totals.

| pair | typed native | typed kernel | automatic native |
|---|---|---|---|
| rotate | theorem-native, 20.9 s, 2.1 GiB | theorem-kernel, 29.2 s, 2.7 GiB | theorem-native, 2.6 s |
| licm | theorem-native, 21.6 s, 2.1 GiB | theorem-kernel, 23.4 s, 2.4 GiB | theorem-native |
| unroll4 | rejected-differ, 18.0 s | – | rejected-differ |
| ivsr | rejected-differ, 11.6 s | – | rejected-differ |
| gauss | timeout | – | timeout |
| fuse | timeout | – | timeout |
| fission | timeout | – | rejected-differ, 590.7 s |
| fuse-bad (negative) | timeout | – | timeout |

- No pair moves from failing to proved: the failures are not missing unary facts. unroll4 is a
  4:1 loop with a remainder loop (needs loop-invariant reuse, milestone 4); ivsr is nonlinear
  (`k·c` against a running sum); gauss, fuse and fission time out in inference.
- Typed mode is slower: typed pairs skip the DAG checker and the inference tries the types'
  candidate facts at the cuts.
- The peak memory of the typed timeouts (63 MiB) is not meaningful: the Lean process was not
  measured by the wrapper's `time`.
- No semantic negative is accepted.
