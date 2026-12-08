# TFLM person detection (RV64): requant replaced by a faster candidate

`examples/deploy/person-orig.elf` is TensorFlow Lite Micro's person detection test, a static RV64GC
Linux `ET_EXEC` (1,000,336 bytes, sha256 `915a88eb…`). Its requantization step
`tflite::micro::MultiplyByQuantizedMultiplier` (GCC, 140 bytes at `0x8dbf4`) is replaced in the
file by a branchless 76-byte candidate (`examples/rel/requant_fast.s`), padded with `nop`s to the
140 bytes (`examples/rel/requant_fast_pad.s`). Every byte outside those 140 is unchanged.

## The theorem

`Person.L4FastFull.person_l4_fast_full` (axioms: see below): for coupled Linux handoffs of the
original and the patched file (same auxiliary vector and floating-point registers, system calls
answered by a fixed environment), both code images are loaded, and every run of the original from
its initial state is matched by the candidate's from its own (`Core.TotalRefine`). The results are
equal but for memory in the 140 replaced bytes and the registers a1–a7 where they are still dead.
The statement compares the original with the candidate (never with a functional specification).

It is built from:
- the region: `Person.RqFastL4Region.region_equiv`, the standard pipeline (`nocompiler-rel prove
  … --kernel`, Stage2 split into `RqFastL4{Defs,Tab,Rel}`) with the 12 goals the path checker leaves
  proved by `bv_decide` (`RqGoals`, one tactic `rq_bv` in `RqBv` for all twelve, toolkit `RqTk`;
  named in `examples/rel/goals/requant_fast.lem`);
- the dead registers: a dead map `K` (the tool's, `nocompiler equiv l4 … --dead-regs a1,…,a7`),
  with jumps `J` and call sites `C`;
- the files: `Orig` (person-orig embedded as a tree of 8-byte leaves, read by the kernel only
  where a check needs it), `Parsed` (the ELF headers parse to `Orig.elfL`), `L4FastImg` (the
  patched file, the two images equal outside the region, the initial states);
- `L4Fast.person_l4_fast` (every hypothesis open) and `L4FastFull.person_l4_fast_full`.

The scans of the two images are hypotheses **checked by the tool** (`nocompiler equiv l4`'s Rust
precheck), the same trust as the tool that produced `K`, `J` and `C`, as H-bind in
benchmarks/optimization/unzip. They are closed Boolean checks over finite ranges:
- the CFI scan of the text: no static successor lands in requant's region;
- requant's 35 words;
- the call sites `C`;
- no `ecall` in the region;
- the region's exits and the return sites of `C` keep the observed registers;
- no pc of `K` is an `ecall`;
- `K`'s scans of the original outside the region and of the candidate's region.

The opt-in library `PersonScan` checks them all in the kernel for person's `K` (1,025 pcs), `J`
(22) and `C` (18): `PersonScan.Final.person_l4_fast_full_kernel` is the theorem without them.
It is built from `Cfi`, `Hyps`, `Dead`, `Checks` and `Final`. `Addr` (the address-taken scan behind
H-call) is not used by the theorem.

| hypothesis | class |
| --- | --- |
| H-safe, H-term: the original's run has no fault and terminates | original-program obligation |
| H-dyn: dynamic jumps and `ecall`s outside requant do not land strictly inside it | original-program obligation |
| H-call, H-callsp: requant is entered dynamically only from its 18 call sites, `sp` 16-aligned there | original-program obligation |
| H-sp, H-miss-rest: the stack stays above requant's code; no other load reads it | original-program obligation |
| H-sysmiss: no system call reads requant's code | original-program obligation |
| H-deadjump: at 22 indirect jumps and returns the target keeps the registers dead | original-program obligation |
| H-pre: at every entry of requant, `x`, `m` ∈ int32, `s` ∈ [−31, 31] | input precondition |
| the image scans (9, above) | checked by the tool; by the kernel in `PersonScan` |
| `EnvLocal E linuxFoot`: the kernel's answer depends only on the call's registers, trace and footprint | environment |

The hypotheses' exact Lean statements are audited in `statements.toml` here (below).

## Building

Files in `lean/` (libraries `PersonProof` and `PersonScan`, not default targets):

```
cd lean && lake build PersonProof     # the theorem; under a minute
cd lean && lake build PersonScan      # optional: the image scans by the kernel, ~13 min
```

Build one module at a time if memory is short: a `lake build` of a module rebuilds its outdated
dependencies in parallel. Every `PersonProof` module takes seconds (the region's path check
`RqFastL4Rel` ~1 s by `native_decide`; ~25 min in the kernel). `PersonScan`, on one core, each
module under 8 GB: `Addr` ~7 min, `Cfi` ~3 min, `Dead` ~2 min.

`examples/rel/goals/requant_fast.lean` (the hand goals for `--lemmas … --lean-check`) imports the
goal module: build it first (`lake build Person.RqGoals`). These goals use `bv_decide`, so
`--kernel` does not accept them.

## Axioms

Besides the standard ones (`propext`, `Classical.choice`, `Quot.sound`), the theorem trusts the Lean
compiler. On Lean v4.35 this shows as per-call axioms, which replace `Lean.ofReduceBool`:
- `bv_decide` in the 12 requant goals (`Person.RqGoals.<goal>._native.bv_decide.ax_…`): the SAT
  certificates are checked by compiled code;
- `native_decide` in the region's checks (`Person.RqFastL4.<check>._native.native_decide.ax_…`:
  the path check `rel_ok`, the table `tab_ok`, the typed checks and the certificate checks of
  `RqFastL4Region`, under `nocompiler.native`).

`native_decide` runs the compiled definition. Where a definition has `@[implemented_by]` or
`@[extern]` (or is `opaque`, `partial` or `unsafe`), the compiled code is not the definition: for
example `refutesSMT` calls an SMT solver. `Person.NativeGuard` (`#native_guard`) walks every
constant the region's theorems reach and fails if one outside Lean's core is such a definition (it
finds none of 6,618). It also checks a negative.

## Checks outside CI

CI builds neither this library nor its audit (the default targets and `lake build RelTests` do not
include it). Run locally:
- `cargo run --release -p nocompiler-audit -- statements --file benchmarks/optimization/person/statements.toml`
  after `lake build PersonProof` (the audit runs Lean on the built module);
- the kernel negatives are `example`s in `Orig` and `L4FastImg` (a patch one byte off, the images'
  words swapped, a fetch inside the region), and in `PersonScan.Hyps` and `PersonScan.Addr`
  (a call site off by one word).
