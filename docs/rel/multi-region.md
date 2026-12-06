# Replacing several regions of one program (`Rel/ReplaceMixedMulti`)

This generalizes the table-free in-place replacement of `Rel/ReplaceMixed` (`refineM`,
docs/rel/replacement.md §13–15) from one replaced region to several. The program and the theorem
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
- the segment property, from a running state at `e` satisfying `Pre`:
  - `total`: the original's run inside `D` exists;
  - `matchR`: each finished run of the original inside `D` is matched by the candidate's run from
    any state equal but for memory in `Z`, and the ends are again equal but for memory in `Z`.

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

## Acceptance test: person, requant and ConvPerChannel at once (`RelTests/PersonMulti`)

The candidate file is person-orig patched twice: requant by B2 (as `RelTests/PersonL4`), and
ConvPerChannel (1,948 B at 0x8d3e8) by arbitrary candidate bytes `cb` of that length.

Kernel-checked for every `cb`:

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

- The pair-dot candidate needs k:1 loop alignment with unroll-and-jam and packed arithmetic, which
  the rel inference does not do yet (docs/rel/type-guided.md §8.6).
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
