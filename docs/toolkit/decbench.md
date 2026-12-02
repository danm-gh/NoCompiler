# DecBench

[DecBench](https://decbench.com) is a third-party decompiler benchmark: it
builds real projects with DWARF, strips them, decompiles the stripped copy, and
scores the C against the source on three axes. Unlike
`docs/toolkit/scorecard.md`, we chose none of the corpus, metrics or thresholds.

**Summary:** on zlib, the one project runnable here, nocompiler scores **23.4
union vs angr's 37.0**: behind on structure and types, level on recompilation.
It returns more functions than angr and runs 13x faster (not DecBench metrics).
Measured 2026-09-13 against DecBench `5818d67`; a second run from cache gave an
identical scoreboard.

## The plugin interface

DecBench accepts a plugin backend, an LLM-agent backend, or an external
submission (its `docs/decompilers.md`). We use a plugin:

```python
@register_decompiler("nocompiler")
class NoCompilerDecompiler(Decompiler):
    def is_available(self) -> bool: ...
    def get_version(self) -> str | None: ...
    def decompile_binary(self, binary_path, functions=None, output_dir=None,
                         function_names=None, progress_path=None
                         ) -> DecompilationResult: ...
```

- Returns one `FunctionDecompilation` per function: at minimum C text and the
  address **in ELF file space** (to line up with DWARF ground truth).
- `function_names` is really the set of DWARF `low_pc` addresses; the driver
  relabels results to DWARF names afterwards.
- `progress_path` is a checkpoint sink for slow backends.
- Variable lists (with ABI argument positions) and line maps are optional;
  without them type_match parses types from the C.

Ours is `scripts/toolkit/decbench_nocompiler.py`. It runs
`nocompiler decompile <binary> all --json` once per binary and splits the
output, paying whole-image analysis once (5s for 158 functions of zlib's
`example`). It is out-of-tree, so **the DecBench checkout is untouched**;
`scripts/toolkit/decbench_run.py` imports it before consulting the registry.

## What it needs, and what this machine has

| Requirement | State here |
| --- | --- |
| Python >= 3.10 with the `decbench` package | 3.12, installed in a venv from a copy of the checkout |
| angr, pyjoern, cfgutils, pyelftools, lief, scipy | pip, all resolved |
| Joern (the source and decompiled CFG parser) | 1.8 GB, downloaded by pyjoern on first use |
| A JDK for Joern | OpenJDK 21 |
| gcc for the corpus and for the recompile metric | gcc 13.3, aarch64 |
| Ghidra, IDA, Binary Ninja for their columns | see below |

- **Ghidra 12.1.3 is installed but its decompiler fails** ("Could not find
  decompiler executable"): it ships only `os/linux_x86_64/decompile` and
  `os/win_x86_64`, and this host is aarch64. Only a source build would fix it.
- **IDA and Binary Ninja are not installed** (commercial).

So angr is the only like-for-like peer.

## What was measured

- **Corpus:** `zlib` 1.2.13 (`projects/sailr/zlib.toml`), built by DecBench's
  pipeline with `gcc -g -fno-builtin -save-temps=obj -O0`. Seven binaries:
  `example`, `example64`, `examplesh`, `libz.so.1.2.13`, `minigzip`,
  `minigzip64`, `minigzipsh`.
- **Functions:** 780 slots (DWARF `low_pc` of functions zlib's own TUs define,
  per binary; shared functions count once per binary, as DecBench does). 779
  scored: two `libz.so` addresses share a DWARF name and merge.
- **O0 only** (DecBench's `unoptimized` dataset).
- **aarch64.** The published leaderboard is x86-64; the TOMLs name plain `gcc`,
  so the corpus follows the host. **Not comparable to published numbers.**
- **Input:** a `strip --strip-all` copy.
- **Versions:** nocompiler 0.1.0 at `523515a`, angr 9.3.4, DecBench `5818d67`
  (`cache_version` ged 4, byte_match 7, type_match 6).

## Results

Percent of functions perfect per metric (higher is better). DecBench scores
over returned functions: 779 for nocompiler, 759 for angr. Counting angr's 20
missing as zeros gives 36.1 union; ordering unchanged.

| | Union | Structure (GED) | Types | Recompile |
| --- | --- | --- | --- | --- |
| angr 9.3.4 | **37.0** | **34.6** | **10.2** | **0.66** |
| nocompiler 0.1.0 | 23.4 | 22.9 | 5.6 | 0.64 |

Distributions (GED: lower is better; others: 1.0 is perfect):

| | GED mean | GED median | Types mean | Recompile mean | Functions that recompiled |
| --- | --- | --- | --- | --- | --- |
| angr | 9.2 | 3 | 0.50 | 0.175 | 88.5% |
| nocompiler | 21.1 | 13 | 0.10 | 0.181 | 96.1% |

Both land five recompile-perfect functions out of ~780.

**Recompile is not correctness.** byte_match compares assembly shape (Jaccard,
linker operands normalized), so code that drops every call argument (defect 3)
still scores. At run time the
`cargo test --release -p nocompiler-decomp --test roundtrip` gate reported over
a thousand calls disagreeing with the interpreter; it is now at zero, so
re-measure before reading this column. Nobody in the field exceeds 3.0 on
recompile; that reflects strictness on perfect matches.

Not scored by DecBench:

| | Functions returned | Wall time for all seven binaries |
| --- | --- | --- |
| nocompiler | 780 / 780 | 21s |
| angr | 760 / 780 | 278s |

### Against what the roadmap asked for

`ROADMAP-toolkit.md` M6 requires beating Ghidra's published unoptimized score
(32.2 union, 29.3 structure); G12 requires holding union and recompile per
dataset release over release. **M6 is not met.** angr falls from 45.7 published
to 37.0 here; the same 0.81 ratio would put Ghidra near 26, still ahead
(inference, not measured). This run is the first G12 baseline.

### Against the published leaderboard

Published: x86-64, 34,406 unoptimized functions. Ours: aarch64, 779 functions.
angr appears twice as the only bridge.

| | Corpus | Union | Structure | Types | Recompile |
| --- | --- | --- | --- | --- | --- |
| Hex-Rays (IDA 9.2) | published, x86-64, 34,406 fns | 47.9 | 45.7 | 8.7 | 0.8 |
| kuna 1.121 | published, x86-64 | 46.8 | 44.8 | 8.1 | 3.0 |
| angr 9.2.223 | published, x86-64 | 45.7 | 41.2 | 12.1 | 0.6 |
| Ghidra 12.1 | published, x86-64 | 32.2 | 29.3 | 7.7 | 0.2 |
| Binary Ninja 5.3 | published, x86-64 | 28.9 | 24.0 | 10.4 | 0.2 |
| r2dec (r2-6.0.8) | published, x86-64 | 22.1 | 21.5 | 2.3 | 0.1 |
| dewolf v2026.7.11 | published, x86-64 | 4.4 | 4.5 | 0.1 | 0.0 |
| --- | --- | --- | --- | --- | --- |
| **angr 9.3.4** | **ours, aarch64, zlib O0, 779 fns** | **37.0** | **34.6** | **10.2** | **0.66** |
| **nocompiler 0.1.0** | **ours, aarch64, zlib O0, 779 fns** | **23.4** | **22.9** | **5.6** | **0.64** |

nocompiler reaches 63% of angr's union on the same binaries; that is not a
leaderboard position. A comparable number needs x86-64 (no cross toolchain
here) or a sample-set submission.

Omitted: Codex, Claude Code, Fission, Glaurung, Manifold, Ventris (marked
`sample_set_only`). Codex and Claude Code score 0.2 on the full set, but from
`site/data/samples.json` over the 243 functions each attempted they score 56.8
and 56.2 union, vs 38.6 for Hex-Rays over its 500. Quote both or neither.

### The three defects that cost the most

**1. Structuring (most of the gap).** 1,545 gotos over 780 functions (1.98 per
function) vs angr's 433 (0.57).

| nocompiler functions | count | GED-perfect | mean GED |
| --- | --- | --- | --- |
| no goto | 475 | 36.2% | 10.6 |
| 1-2 gotos | 175 | 2.9% | 18.4 |
| 3 or more gotos | 124 | 0.0% | 65.1 |

Goto-free functions beat angr's 34.6% overall. At that rate over all 774
scored functions GED would be ~36, not 22.9. The scorecard's fixture goto rate
(0.00 to 0.24 per function) is optimistic against 1.98 on real O0 code.

**2. Locals had no name, offset or type.** 444 of libz's 768 ground-truth
variables (58%) are locals; DecBench matches them by stack offset (given
`VariableInfo`) or name. The run's JSON gave only a local count, so 596 of 764
scored functions got exactly 0. Parameters: 410 over libz's 151 functions, 308
bare `uint64_t`, vs angr's 317 with `unsigned int`, `long long` and pointer
types. Parameters produce all 43 perfect functions.

*Fixed since, not re-measured:* the JSON carries each variable's name, type,
size, role and machine home; the adapter emits ABI-positioned `VariableInfo`
for parameters and stack offsets for locals where known.

**3. PLT calls lose arguments and return value.** 295 of 780 functions contain
an argument-less `name_plt()` call; libz has 194 such sites, and **30 of 47
distinct callees were decompiled with a full signature in the same run** (the
PLT hop is only because the library is PIC). The result is read from
`__clobbered()`. In `all` mode (what the benchmark runs) the assignment
vanishes and a never-assigned variable is read; by name it emits
`v0 = sub_5f0();`. On `compress2`:

```c
/* nocompiler */   deflateInit__plt();
             v13 = (uint32_t)v0;          /* v0 is never assigned */

/* angr */   i = deflateInit_(&v4, a4, "1.2.13", 112, &v4);
```

```bash
printf '#include <string.h>\nint f(const char*s){return strlen(s)>3;}\n%s\n' \
  'int main(int c,char**v){return f(v[0]);}' > /tmp/p.c
gcc -g -O0 -fno-builtin /tmp/p.c -o /tmp/p
./target/release/nocompiler decompile /tmp/p f     # v0 = (uint64_t)(sub_5f0());
./target/release/nocompiler decompile /tmp/p all   # strlen_plt();  and v0 never assigned
```

No GED cost, but recompiled code is wrong, and it violates
`docs/toolkit/design/decompiling.md` (nothing dropped silently).

*Fixed since, not re-measured:* a stub whose target is in the same image
borrows its signature (`deflateInit_` gets all eight arguments and its return
value); otherwise the call passes the argument registers the site prepared,
through a cast.

### Re-measured 2026-09-14, and what did not move

Three re-runs after fixing an inverted signed comparison, a 32-bit `lea` naming
an unwritten value, missing stack arguments and argument widths (`roundtrip`
gate: 39 failing functions to zero; fixture gotos: 8,898 to 7,284).

**Headline unchanged:** 23.4 union, 22.9 GED, 5.6 type_match, 0.6 byte_match,
182 of 779 perfect.

- **GED identical:** mean 21.61111111111111, median 13.0, 177 of 774 perfect.
  The goto reductions were in optimized builds; zlib O0 was unaffected.
- **type_match moved below the headline** (dereferenced arguments typed as
  pointers instead of `uint64_t`):

| | perfect | mean | median |
| --- | --- | --- | --- |
| before | 43 of 764 | 0.1872 | 0.0586 |
| after | 43 of 764 | 0.2055 | 0.1000 |

`adler32_z` is now `(uint64_t, uint8_t *, uint64_t)` vs the source's
`(uLong, const Bytef *, z_size_t)`: two of three right, but perfect needs all.

**M6 is insensitive to incremental work**; reaching 32.2 needs whole functions
exactly right. Report mean and median beside the percentage in future runs.

### What this run does not say

- **One project:** 779 of DecBench's 94,575 functions.
- **O0 only.** Not run on `optimized` (O2, no inlining), `inlined` (O2) or
  `large`, where the field collapses (nobody above 2% union on `large`).
- **aarch64 only**; **angr the only peer.**
- **Published numbers are a 2026-08-29 snapshot** from the checkout's
  `site/data/aggregates.json`.

## How to reproduce from a clean checkout

```bash
# 1. Copy the checkout (`pip install -e` writes egg-info into the source tree).
cp -a ~/Ref/decbench /tmp/decbench-work

# 2. A virtualenv with DecBench in it.
python3 -m venv /tmp/decbench-venv
/tmp/decbench-venv/bin/pip install -e /tmp/decbench-work

# 3. Build nocompiler.
cargo build --release

# 4. Build the corpus on first run (needs network), decompile, evaluate.
DECBENCH_REPO=/tmp/decbench-work DECBENCH_VENV=/tmp/decbench-venv \
  scripts/toolkit/decbench.sh /tmp/decbench-nocompiler zlib O0 nocompiler,angr
```

- First CFG metric downloads Joern (1.8 GB). Budget ~1 hour per project per
  optimization level, mostly Joern parsing and graph edit distance.
- Results are cached; `DECBENCH_REDO=nocompiler` re-decompiles after a rebuild.
- The driver chdirs into the results tree so Joern's `workspace/` stays out of
  this repository.

The driver is `scripts/toolkit/decbench_run.py`, not DecBench's
`scripts/run_benchmark.py`, whose `decompile_one.py` subprocess sees only
in-tree backends (and which runs the whole corpus). Ours does the same steps at
one project's scale (strip, decompile by DWARF address, relabel, evaluate,
aggregate) via DecBench's library, so the metrics are DecBench's code.

## What it would take to be scored by DecBench itself

1. Fix the defects above, structuring first.
2. Submit to the 250-function sample set: download the eval kit, decompile,
   mail back the zip.
3. Upstream the backend as `decbench/decompilers/raw/nocompiler_raw.py` (a
   rename and an import; `variable_info` in
   scripts/toolkit/decbench_nocompiler.py already fills `VariableInfo`).

DecBench's `AGENTS.md` refuses autonomous contributions: a person must own and
send steps 2 and 3. Nothing has been sent.

## The corpus as fixtures, separately from the score

`ROADMAP-toolkit.md` M12: the 39 projects, built at several optimization levels
**with DWARF retained**, are function-boundary ground truth for the G4 gate.

`scripts/toolkit/decbench-fixtures.sh` builds them from the DecBench TOML
recipes with gcc alone (no venv, `decbench`, angr, Joern or JDK), leaving the
checkout read-only.

```bash
scripts/toolkit/decbench-fixtures.sh --list          # the recipes the checkout has
scripts/toolkit/decbench-fixtures.sh zlib bzip2      # named projects
scripts/toolkit/decbench-fixtures.sh --all           # everything that builds here
```

- Builds live in `~/.cache/nocompiler/decbench` (override: `DECBENCH_FIXTURES`).
- Only `fixtures/build/decbench/manifest.tsv` (gitignored) is written in-repo:
  per binary, the unstripped image, a stripped copy, and a TSV of DWARF function
  bounds from `readelf`.
- The manifest is rebuilt from the whole cache, so projects accumulate and
  deleting a cache directory removes one.
- Recipes needing autotools bootstrap, a sysroot or a missing dependency are
  skipped, with a log under `~/.cache/nocompiler/decbench/log/`.

The consumer is `scripts/toolkit/boundary-gate.sh` (G4); method and numbers in
[`docs/toolkit/boundaries.md`](boundaries.md). That score is independent of the
decompiler score here.
