# Type-guided relational checking: measurements

Design: docs/implementation/relational-checker.md (branch rel/type-guided). Each improvement reports the same pairs
before and after: proof outcome, explored paths, unary facts, wall time, peak memory.

## Milestone 2: typed cut facts on Rel.Gen (AArch64)

What changed: for a pair where both sides are typed leaf functions, when `A64.Rel.infer` finds no
certificate, `A64.Rel.inferT` tries the cut choices again. The cuts assume the unary facts that
the typed checker's point types entail at their pcs: bounds, alignment, and relations between
registers. Facts that the check does not need are dropped. The checker is `Gen.checkWithU`, which
is `checkWithChecks` with D's cut-facts hook. The theorem is `A64.Rel.equiv_of_sigU[_left]`. Its
hypotheses are the same as `equiv_of_sig`: the facts are discharged by `uniFrom_of_typed`, using
the typed checker's per-point invariant at every reachable state of a leaf function
(`A64/Rel/SigPre.lean`). Untyped pairs and RV64 are unchanged. `--no-sty` turns the new
behaviour off.

### Repository pairs (check mode, no `--prove`)

Before is the same binary with `--no-sty`. Paths are summed over the certificate's segments.

| pair | before | after | paths before/after | unary facts | wall s before/after | peak MiB |
|---|---|---|---|---|---|---|
| a64 sumalign_l ~ sumalign_r | reject | **accept** | 10 / 4 | 1 | 1.6 / 2.3 | 915 / 915 |
| a64 sum ~ sum_idx | accept | accept | 4 / 4 | 0 | 1.8 / 1.2 | 917 / 915 |
| a64 sum ~ sum_wrong | reject | reject | 7 / 7 | 0 | 1.6 / 3.5 | 914 / 916 |
| a64 pair_sum ~ pair_spill | reject | reject | 8 / 8 | – | 1.4 / 1.2 | 889 / 889 |
| a64 calls_O0 ~ calls_O2 | accept | accept | – | – | 1.8 / 1.6 | 1855 / 1855 |
| a64 replace_dbl | invalid input | invalid input | – | – | 0.0 / 0.0 | – |
| RV64 (12 pairs: sum~endptr/spill/wrong, alias, copysum, sumalign, replace_*, zone) | – | same verdicts | same | same | ±0.1 s, except sumalign | same |

RV64 sumalign is accepted with 38 unary facts both on main (ca3d3b02) and after this change. With
`--no-sty` it is rejected, because that flag also turns off RV64's existing typed cut facts.
diamonds_l ~ diamonds_r is left out: it times out at 900 s both before and after (2^16 real paths,
not a typing question).

Cost: a typed pair that is rejected now also runs the retry with unary facts. a64 sum ~ sum_wrong
takes 1.9 s more.

With `--prove` (native), a64 sumalign is proved `total-left` in 4.3 s wall, 1.9 GiB peak. The
uni_ok, leafL and leafR checks are each one `native_decide`. Standard axioms plus `native_decide`
only. With `--kernel`, it is proved `total-left` with standard axioms only (propext,
Classical.choice, Quot.sound): 14.9 s in the kernel, 17.3 s wall, 3.0 GiB peak. The refutation
table comes from `withTableU`.

### Regression cases (tests/negative/cases.toml)

- `a64-prove-sumalign-typed` (positive): proved `total-left`.
- `a64-prove-sumalign-noalign` (semantic negative): neither signature has `8 ∣ ρ`, and the pair is
  rejected.
- `a64-prove-sumalign-noalign-left` (semantic negative): only the right signature has the
  constraint. The result is `total`, which covers the inputs both signatures admit, and never
  `total-left`.

### F3 subset-small

`run_f3.py --subset subset-small.txt` was run twice: with main's binary (ca3d3b02) and with this
branch. There are 51 runs, and every one has the same status and verdict: 21 proved, 2
checker-accepted, 28 unknown. Total wall time is 109.6 s before and 105.8 s after; maximum peak
memory is 2687 MiB in both. The corpus is untyped, so the new path never runs.

### Limits

- Leaf functions only: no call, tail call or system call. The point step for calls needs the
  callee contract (`Core.CallProof`).
- The F3 corpus is untyped, so automatic and assisted numbers cannot change. The typed F3 mode
  (annotated files, `typed-annotations.md`) is the next step.
