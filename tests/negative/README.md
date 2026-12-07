# Negative tests

`cases.toml` lists inputs that NoCompiler must reject, with positive controls, and the runner
`nocompiler-negatives` (crate `crates/nocompiler-negatives`) checks them. CI runs it in the `rel-tests`
job, part of `core` (step "Negative tests"), after `lake build RelTests`; the TypedTests
modules are built by the `lean-tests` job.

```
cargo build --release -p nocompiler-cli -p nocompiler-rel -p nocompiler-typed -p nocompiler-negatives
target/release/nocompiler-negatives            # all cases
target/release/nocompiler-negatives --only zone  # cases whose id contains "zone"
target/release/nocompiler-negatives --list       # labels and descriptions only
```

## Labels (plan v4 §6.5)

| Label | Meaning | CI fails when |
|---|---|---|
| `semantic-negative` | not equivalent / not safe / not bound: must always be rejected | it is accepted |
| `unsupported` | rejected today; may be accepted once proved sound | never (acceptance is printed as progress: review and relabel it `positive`) |
| `positive` | the control of a family: must be accepted | it is rejected or times out (otherwise a broken setup would make every negative pass) |
| `pending` | planned (plan §4, reviews), not runnable yet; `blocked_on` says what for | — |

A `semantic-negative` that is accepted today because of a known bug with a fix in flight carries
`xfail = "why; which PR fixes it"`: it is printed as `XFAIL`, and once rejected CI fails until the
fixing PR removes the `xfail`. A timeout counts as a rejection (and is printed).

## A case

```toml
[[case]]
id = "zone-prove-out-of-bounds"          # unique
label = "semantic-negative"
plan = "§4 composition: an observably equal but out-of-bounds candidate"   # optional
what = "f ~ oob f′: equal observations, but the candidate is not memory safe"
cwd = "."                                 # optional, relative to the repository root
run = ["{bin}/nocompiler-rel", "prove", "tests/negative/zone-toy/fl.s", "tests/negative/zone-toy/oob.s"]
accept_exit = 0                           # optional; the exit code that means accepted (default 0)
accept_json = { verdict = "accept", typed = true }   # optional; fields of the last JSON line
timeout = 300                             # optional, seconds
```

`{bin}` is the directory of the release binaries. A Lean case names a `RelTests`/`TypedTests`
module whose kernel `example`s state the rejections (`… = false := by decide +kernel`):
`lean = "RelTests.CallProofNegative"`; CI's `lake build` builds it (`--lean` builds it here too).

Fixtures live under `tests/negative/<family>/` (small sources; a binary fixture gets a build
script and a `SHA256SUMS` entry), or are existing examples referenced in place.

## Adding cases with a PR

Every milestone PR of every stream adds the negatives it makes runnable:

1. Put the fixtures under `tests/negative/<family>/` and the entries in `cases.toml` (a family gets
   a `positive` control with its first negative).
2. Turn the matching `pending` entry into a runnable one, or add a new `pending` entry for a
   negative you know of but cannot run yet.
3. A soundness fix that rejects a wrongly accepted case removes its `xfail` (or adds the case).
4. Run `nocompiler-negatives` (or `--only <family>`) and say in the PR body which cases changed.

## Sources of the seed cases

* `identity/`: the replacement negatives of `crates/nocompiler-rel/tests/verify.sh` (same seds).
* `zone-toy/`: `lean/RelTests/WalkZoneToy/{fl,fr,p}.s` and the typed / `prove` cases of
  `crates/nocompiler-rel/tests/walk-neg.sh` at tag `archive/2026-12-06/person/tests-p1`; the
  walker (`walk-gen`) and kernel (`RelTests/WalkNeg.lean`) cases are `pending` until P1-A.
* AArch64 rel: `crates/nocompiler-rel/tests/a64.sh` pairs in `examples/rel/a64`.
* Thumb image proofs: `crates/nocompiler-cli/tests/skeleton.rs` ranges of `fixtures/armv7em`,
  including D's mid-instruction start (`fix/thumb-image-boundaries`).
* Typed safety negatives (`tests/typed/corpus/**/neg_*.s`) stay with the typed corpus runner.
