# Replacing several regions of one program (`Rel/ReplaceMixedMulti`)

This generalizes the table-free in-place replacement of `Rel/ReplaceMixed` (`refineM`,
docs/implementation/replacement-notes.md §13–15) from one replaced region to several. The program and the theorem
shapes are the same; only the region becomes a list.

## Statement

`refineMM` (total refinement) and `prefixMM` (prefixes, no termination) take:

- `gs : List (Seg E imgL imgR Z)`: one **segment certificate** per replaced region;
- `Z`: the zone covering every replaced code byte. In an ELF instance it is the union of the
  patched address ranges.

A segment certificate `Seg` has four parts:

- the region's domain `D`, the same on both sides;
- its entry `e`;
- an entry condition `Pre`;
- the segment property `matchR`, from a running state at `e` satisfying `Pre`: each finished run
  of the original inside `D` is matched by the candidate's run from any state equal but for memory
  in `Z`, and the ends are again equal but for memory in `Z`.

`refineMM` gets the original's runs from H-safe and H-term. `prefixMM` has no H-term and takes,
per region, `Seg.Total`: the original's run inside `D` exists (`typedSeg_total`, `Seg.ofEq_total`).

The hypotheses are A's single-region hypotheses, per region where they name a region:

| hypothesis | multi-region form |
|---|---|
| region disjointness | `Disjoint`: any two regions have equal or disjoint domains |
| equal fetches | outside `unionD gs` (= `gs.flatMap D`) |
| H-cfi | A's `CfiHyp` for each region (`CfiHyps`) |
| H-entry | `Pre` at each reached entry (`EntryHyps`); for a typed region this is A's `EntryHypM` |
| H-miss | A's `MissHypM` with `D := unionD gs` |
| H-safe, H-term, H-sys | unchanged |

The relation at segment boundaries is `InvMM`: the left state is reached, the two states are equal
but for memory in `Z`, and **every** region is entered only at its entry (`AtEntry` for each
region).

## Why the certificate is abstract

The simulation never looks inside a region. It needs only the segment property, so any check that
establishes it can supply a region.

- `typedSeg` builds the certificate of a typed region from A's `regionChecks` and `regionSegM`.
  Both sides are typed, the rel certificate observes every register, and the candidate reads no
  memory.
- A region of another kind needs only its own `Seg`: for example, a candidate that reads memory
  outside `Z`, or a region checked by a different rel route. The multi-region theorem does not
  change.

`refineMM_one` checks that one `typedSeg` gives `refineM`'s statement shape.

## Region exits into another region

With one region, a region run ends outside the region, so `AtEntry` holds trivially at its end.
With several, a run of region `g` may end directly inside region `h`. Two cases:

- `h`'s domain is disjoint from `g`'s. Every step of `g`'s run starts inside `g`, hence outside
  `h`. A's `CfiHyp` for `h` constrains every step from a reached state outside `h`, including steps
  from inside another region. So the end state is at `h`'s entry (`atEntry_end`).
- `h` has the same domain as `g`: the end state is outside it.

Disjointness is therefore needed only up to equality: a region listed twice is harmless.

## Acceptance test: person, requant and ConvPerChannel at once (removed)

`RelTests/PersonMulti` (removed 2026-12-07: its ConvPerChannel certificate was a parameter, and
`refineMM` has generic tests in `RelTests/MixedMulti*`) patched person-orig twice: requant by
candidate B2, and ConvPerChannel (1,948 B at 0x8d3e8) by arbitrary candidate bytes `cb` of that
length. The person proofs are now in `benchmarks/optimization/person` (library `PersonProof`).

It kernel-checked, for every `cb`:

- B2's words are bound in the twice-patched image (`bindF_congr`: the fetches at requant's words
  read no byte of ConvPerChannel).
- The images fetch the same outside both regions. Only one fetch straddles ConvPerChannel's start,
  at 0x8d3e6. It is the upper half of a `jal`, whose low bits mark a 48-bit-or-longer encoding.
  `fetchG` rejects it after reading two bytes (`fetchG_congr2`), on both sides.
- The two regions are disjoint.
- The processes start equal but for memory in the union of the two patched ranges (`byte_patch`
  twice, `patch_size`).

requant's certificate is `typedSeg` from its kernel-checked region checks. ConvPerChannel's is a
parameter `conv : Seg …` whose domain is `[(0x8d3e8, 1948)]`.

**Open: no ConvPerChannel certificate exists yet.**

Two obstacles beyond the certificate itself (2026-12-06):

- **ConvPerChannel is not a leaf.** It calls requant at 6 sites (`jalr` at 0x8d628, 0x8d808,
  0x8d8cc, 0x8d9b8, 0x8da60, 0x8db10). `regionChecks` requires a leaf region (`callees` empty).
  The segment model also requires that a region is entered only at its entry, and every return
  from requant re-enters ConvPerChannel partway. A certificate for it needs regions with calls
  out and returns back in: the region run summarizes each call by the callee's contract (here,
  requant, itself replaced).
- **The earlier candidate is not in place.** `person-pair-dot.elf` replaces ConvPerChannel's
  1,948 B by 3,152 B plus a 188-B helper (docs/implementation/replacement-notes.md §12). That candidate needs the
  layout of §12, not in-place patching. An in-place candidate must fit in 1,948 B.

The certificate itself:

- The pair-dot candidate needs k:1 loop alignment with unroll-and-jam and packed arithmetic, which
  the rel inference does not do yet (docs/implementation/type-guided.md §8.6).
- A memory-reading candidate is covered by `typedSegRd`. `regionChecks`'s `memFree` only says
  that no entry capability constrains memory contents. Byte capabilities, which let the candidate
  read its tensors, are allowed. What `typedSeg` excludes is any readable byte at all (`noFpR`).
  It needs that only to move the candidate's run from the left entry state to the related one,
  whose memory differs in `Z` (`run_congrZ`).
- `regionSegRd`/`typedSegRd` replace `noFpR` by a read condition: every byte the candidate's typed
  permission at the entry can read lies outside `Z`. The condition depends on the entry registers,
  so it is part of the entry condition `typedPreRd`, and hence of the region's H-entry.
- Test `RelTests/MemReadRegion`: two loads from a borrowed 16-byte buffer, swapped in the
  candidate (`examples/rel/memread_{l,r}.s`). `noFpR` fails there, `typedSegRd` applies, and
  `refineMM` gives the total refinement for one such region.
- `typedPreRd_of_noFp`: a memory-free candidate meets it for every `Z`, so `typedSegRd` covers
  every region `typedSeg` covers.

Once such a certificate exists, it is passed as `conv`, with no change to the theorem.

## Memory-reading candidates (`memFree`, `noFpR`)

`regionChecks` needs `fnR.sig.memFree`. That only excludes entry capabilities that constrain
memory contents, so a candidate that reads its borrowed tensors passes it. What excludes reading
candidates is `noFpR` (no readable byte at all), which `typedSeg` and the generated single-region
`Elf.l4` (`noFp_ok`) need.

`typedSegRd` drops `noFpR`. Its entry condition `typedPreRd` is `typedPre` plus the read
condition: for the signature witness `a`, every byte the candidate's permission can read misses
`Z`. In a multi-region instance this splits as:

- `typedPre` is the region's H-entry, from the single-region instance's checks (`Hyps.entry`);
- the read condition is one more input contract per region (**H-rd**): at every reached entry,
  for every `a` that satisfies the signature's precondition, the candidate's readable bytes miss
  the replaced code bytes `Z`. It says that the region's pointer arguments never point into
  replaced code. It is checkable on a run like H-miss.
- `typedPreRd_of_noFp`: when `noFpR` holds, the read condition holds for every `Z`, so H-rd is not
  needed.

What the generator needs for it: the single-region instance must not require `noFp_ok` when the
candidate reads memory (its `Elf.l4` is `refineM`, which needs `noFpR`). The multi-region generator only imports
`Region`, `RegionOk`, `Elf` (the fetch and binding lemmas), `Cfi` and `Hyps`. Then `seg<k>` is
`typedSegRd` and `Main` takes H-rd for that region.

## Generating a multi-region L4 instance

The entry is `equiv prove ORIG.elf C1.s,C2.s --function F1,F2` (old spelling `verify`):

```
nocompiler equiv prove ORIG.elf C1.s,C2.s --function F1,F2 [--region-proof F1=Module.theorem]
    [--name NAME] [--lean DIR] [--keep DIR] [--overwrite]
```

The candidates are given in the order of the functions. No separate subcommand exists. The
modules are built unless the command is `equiv export`. With more than one
function, or one function with `--region-proof`, the command calls `l4multi::MultiSpec::generate` (crates/nocompiler-rel/src/l4multi.rs,
templates `l4multi/*.lean.in`) and prints its report: the theorem `L4Gen.<NAME>.Main.l4_contracts`,
and per region its module, range, call sites, prechecks and proof (`checker` or the theorem), with
`scope` and `assumptions` as in [replacement.md](../specification/replacement.md#6-cli). The
library form of a region is `START:END:CAND.s[:FN]` or `FUNC:CAND.s[:FN]`, optionally followed by
`@Module.theorem`. The generator:

1. Sorts the regions and rejects overlapping ones and regions outside the executable segment.
2. Runs the single-region generation (`l4gen::L4Args::generate`, in process) once per region (docs/implementation/replacement-notes.md §18). Region `k` becomes
   the single-region instance `L4Gen.<NAME>R<k>` over the same original file. It proves the
   region pair, the region checks, and the strict CFI scan, and supplies H-cfi and H-entry for
   that region. Both are statements about the original only, so they hold unchanged in the
   multi-region instance.
3. Writes `L4Gen.<NAME>.Elf`:
   - the candidate file is the original patched once per region (`elf<k> = patchElf elf<k-1> …`);
   - each candidate's words are bound in the patched image;
   - the images fetch the same outside the union of the regions. The fetch that straddles a
     region's start is decided on concrete bytes, unless it lies in another region;
   - the regions are disjoint;
   - the processes start equal but for memory in the union `Z` (`byte_patch` once per patch).
   `Elf.l4` is `refineMM` over `[seg1, …, segn]`. `seg<k>` is `typedSeg` from region `k`'s checks,
   or `Seg.ofEq` of the region's hand-written equivalence (below).
4. Writes `L4Gen.<NAME>.Main`. `l4_contracts` takes, per region, the input contracts H-dyn, H-call
   and H-callsp. Once for the file, it takes H-safe, H-term, H-sp and H-miss-rest over the union
   of the regions, H-sysmiss, and `EnvLocal`.

The multi-region modules import each region's `Hyps`, not its `Addr`. The address-taken scan
only supports H-call, which stays an input contract. A conservative address-taken precheck
therefore does not block the multi-region theorem: with `force` it is passed through, and the
report lists each region's prechecks. A failing CFI precheck still fails the build, because `Cfi`
is imported.

**Example.** `examples/l4gen/caller2.elf`: `_start` calls `inc3` and `mul5`, and both are
replaced (`inc3_fast.s`, `mul5_fast.s`; adjacent regions). `inc3` uses the hand-written
equivalence `L4Gen.Caller2Hand.Inc3.eq`, `mul5` the checks:

```
nocompiler equiv prove examples/l4gen/caller2.elf \
    examples/l4gen/inc3_fast.s,examples/l4gen/mul5_fast.s --function inc3,mul5 \
    --name Caller2 --region-proof inc3=L4Gen.Caller2Hand.Inc3.eq --overwrite
```

`L4Gen.Caller2.Main.l4_contracts` builds with the standard axioms only. The command above
regenerates it. Without `--region-proof`, both regions use the checks.

## Hand-proved regions (`RegionEq`, `Rel/RegionHand`)

The simulation needs from a region only its segment certificate `Seg`: domain, entry, entry
condition and `matchR`. The original's run in the region need not exist in the certificate: the
total refinement gets it from H-safe and H-term. Only the prefix refinement needs it (`Seg.Total`).
A region can therefore come from any proof of its equivalence.

`RegionEq cL cR D e P` is that equivalence on the fixed-width machine, the statement `regionSeg`
proves from the checks. From an entry state satisfying `P Z`:
- the original's run in `D` exists;
- each of its finished runs is matched by the candidate's run from a state equal but for memory
  in `Z`.
It mentions only the two codes, not the images or the ELF files. `Seg.ofEq` makes the segment
certificate in any images that bind the two codes (`bindB`). Its entry condition is `eqPre D P Z`.
For `P = sigPre fnL T`, this is `typedPre`, the conclusion of the region's H-entry. The sources of
`RegionEq`:
- the checks: `regionEq_typed` (memory-free candidate), `regionEq_typedRd` (`P = sigPreRd`, the
  candidate's readable bytes outside `Z`);
- a hand-written Lean proof. For straight-line regions, `RegionHand.regionEq_straight` reduces it
  to computing both runs symbolically to the same end state (`straight`, rewritten one step at a
  time by `straight_bind`). `L4Gen.Caller2Hand.Inc3.eq` proves `inc3`
  (`addi a0,a0,1; addi a0,a0,2; ret` against `addi a0,a0,3; nop; ret`) this way, without the
  checkers.

The generator takes the hand theorem as `--region-proof FUNC=Module.theorem`. Its type is
`∀ T, RegionEq codeL codeR (regionDL fnL []) fnL.entry (sigPre fnL T)`, over the region instance's
`L4Gen.<NAME>R<k>.R`. The proof is written against the modules of a first generation.

**Limit.** The region instance `L4Gen.<NAME>R<k>` still runs the region's checks: its `Elf`
imports `RegionOk`. A region whose checks fail therefore needs the single-region generator to emit
`Region`, `Elf`, `Cfi` and `Hyps` without `RegionOk` when a region proof is given (A,
`--region-proof` of `equiv prove`). The multi-region side uses only `R.codeL`, `R.codeR`,
`R.fnL`, the `Elf` fetch and bind lemmas, `Cfi` and `Hyps` of a hand region.

**person: not yet.** Requant (B2) passes every check of the single-region instance. The second
region must be a leaf function that passes the strict CFI scan (below). For one of them,
`tflite::micro::AlignSizeUp` (20 B at 0x87db4, candidate `examples/rel/alignsizeup_reassoc.s`):
- `prove` accepts the pair, typed;
- the Lean typed check `fnL.check codeL` was false for both sides, which use `remu`;
- the cause: with a divisor not provably positive, the Rust checker kept the representatives'
  facts in its hint, while Lean's `Fn.arith2Div` falls through to a fresh word without them.
  The Rust checker now drops them too (`check.rs`, `ROp::Remu | ROp::Divu`).
- The person instance was not rebuilt after the fix: person-specific work is stopped. Multi-region
  work continues on the small examples (`examples/l4gen`).
The other leaf candidates that pass the scan are trivial (two instructions) or
`exp_on_negative_values` (868 B, fixed-point arithmetic).

**Which person functions the strict CFI scan admits.** The scan quantifies over every 2-aligned pc
of the text. The upper half of a 4-byte instruction, read as a compressed instruction, can be a
`c.j`/`c.beqz`/`c.bnez` into the region:
- `TfLiteIntArrayGetSizeInBytes` fails from 0x88016 (inside `addi a1, a1, -784`);
- `RuntimePaddingType` and `MultiplyByQuantizedMultiplier(long, int, int)` (from 0x8dd8e) fail
  the same way.
Of 910 person functions of 8–4,000 B, 70 consist of 4-byte instructions and pass the scan.
Admitting the others needs an instruction-boundary scan: static successors of boundaries are
boundaries. It also needs an input contract that dynamic jumps land on boundaries.
