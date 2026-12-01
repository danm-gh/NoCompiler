# Benchmarks

nocompiler against rizin on the same binaries, with the command behind every
number so it can be rerun. Headline figures are in [`scorecard.md`](scorecard.md);
this file is the method, the full tables, and the regression budget.

Ground rules: each tool gets the invocation its own documentation recommends;
where the jobs differ, the table says so; rows nocompiler loses stay in (see
[What nocompiler loses](#what-nocompiler-loses)).

## The run

Measured 2026-09-14T10:22:38, load average 5.4, 5.7, 5.7 at the end of the run.
Machine: Linux 6.6.87.2-microsoft-standard-WSL2 #1 SMP PREEMPT_DYNAMIC Thu Jun  5 18:31:42 UTC 2025 aarch64, 10 cores.
Fastest of 3 runs per binary.
Measured once rather than 3: `libstdc++.so.6`, `libcrypto.so.3`.

- `nocompiler`: nocompiler 0.1.0 (target/release/nocompiler, sha256 6525025002f44172)
- `rizin`: rizin 0.8.2 @ linux-arm-64, package: 0.8.2 (RizinOrg)
- Ghidra: not measured, no GHIDRA_INSTALL_DIR. Its headless analyzer works on this architecture; its decompiler ships x86-64 only, so a decompiler comparison is not available on an aarch64 host either way.

Notes on the run:

- rizin (and `rz-bin`) is the distribution package `rizin 0.8.2-1 arm64` from
  `download.opensuse.org/repositories/home:/RizinOrg/xUbuntu_24.04`.
- The nocompiler hash identifies the exact binary measured; the harness measures
  a copy taken at the start because the workspace was being rebuilt by other
  agents. It was built from a tree with uncommitted changes in `crates/`, so the
  numbers describe that tree, not a commit.
- The machine was busy (load ~6 on 10 cores from four other agents). Every number
  is the **fastest** run, not the mean, and both tools were measured interleaved
  per binary. Absolute times are upper bounds; trust one significant figure of a
  ratio, not two.

## What each tool was asked to do

| job | nocompiler | rizin |
| --- | --- | --- |
| **load**: parse the container, report what is in it, analyze no code | `nocompiler info <file> --json` | `rz-bin -I <file>` |
| **recover**: find the functions and nothing else | `nocompiler funcs <file> --json` | `rizin -N -q -c 'aa; aflj' <file>` |
| **analyze**: the tool's own full analysis, then list the functions | `nocompiler stats <file> --json`, timed; the list from a separate untimed `nocompiler funcs` | `rizin -N -q -A -c aflj <file>` |

- `rz-bin` is rizin's tool for inspecting a container without analysis.
- `rizin -A` runs `aaa` ("analyze all referenced code"). `-N` ignores the user's
  `rizinrc`, `-q` quits after the command, `aflj` lists functions as JSON.
- `aaa` does more than nocompiler (autonaming, variable and signature recovery,
  value search), so rizin's `aa` ("analyze all (fcns + bbs)") is also measured as
  rizin's **cost floor**. It is not a fair capability comparison: symbol-less
  function discovery lives in what `aaa` adds, so `aa` finds two functions on a
  stripped binary. The headline comparison is `rizin -A` vs `nocompiler stats`.
- `nocompiler stats` rather than `funcs` is timed for analyze, because nocompiler's
  analysis is lazy and `funcs` does not force cross references or strings, which
  `aaa` computes.

## How the counts are scored

Every count is split against a symbol table read by `readelf`, never by nocompiler:

- **recall**: share of `FUNC` symbols found at the exact entry address.
- **missed (n within 16 bytes)**: the n are entries placed a few bytes off, a
  boundary disagreement rather than a function never found.
- **unnamed (n inside a named function)**: entries no `FUNC` symbol names; the n
  fall inside a named function (a split, not an invention).
- **not in code**: entries in a section that never becomes executable. Needs no
  symbol table, so it is the only meaningful false-positive count on a stripped
  shared library.

Applied identically to every tool:

- Entries outside the file's allocated address range are dropped (Ghidra puts
  imports in a synthetic block past the image).
- Entries in `.plt`, `.plt.sec`, `.plt.got`, `.iplt` and `.mplt` are dropped from
  both the tool's list and the oracle; import thunks have no `FUNC` symbol.

### Oracle strength

- **`symtab of unstripped twin`** (strongest): the fixture was stripped from a
  binary still in the repo, same addresses, every name.
- **`symtab`**: the same table read from the binary itself.
- **`dynsym only`** (weakest; all system binaries): only exports are named, so
  recall covers exports only and most "unnamed" entries are real static
  functions. `ls` and `objdump` define just six and two functions, so their
  recall is almost vacuous.

## The numbers

`aa` (middle table) is rizin's cost floor, not a usable setting for stripped binaries.

### Wall time and peak memory

| binary | size | nocompiler load | nocompiler analyze | nocompiler peak | rizin load | rizin analyze | rizin peak |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `hello.a64.O2` | 71K | 0.00s | 0.00s | 5 MB | 0.02s | 0.05s | 24 MB |
| `hello.a64.O2.stripped` | 66K | 0.00s | 0.00s | 5 MB | 0.01s | 0.04s | 23 MB |
| `hello.static.a64` | 624K | 0.00s | 0.05s | 17 MB | 0.02s | 7.13s | 58 MB |
| `hello.static.a64.stripped` | 525K | 0.00s | 0.06s | 16 MB | 0.02s | 3.94s | 55 MB |
| `hello.go` | 1603K | 0.00s | 0.06s | 15 MB | 0.03s | 3.67s | 105 MB |
| `hello.go.stripped` | 1043K | 0.00s | 0.05s | 14 MB | 0.02s | 6.96s | 68 MB |
| `cpp-hierarchy.a64.O2.rtti` | 82K | 0.00s | 0.00s | 5 MB | 0.02s | 0.06s | 24 MB |
| `cpp-hierarchy.a64.O2.rtti.stripped` | 64K | 0.00s | 0.00s | 5 MB | 0.02s | 0.04s | 23 MB |
| `panicky` | 4469K | 0.08s | 0.14s | 56 MB | 0.02s | 5.12s | 136 MB |
| `driver.x64.O2` | 6K | 0.00s | 0.00s | 5 MB | 0.02s | 0.06s | 22 MB |
| `ls` | 194K | 0.00s | 0.02s | 12 MB | 0.02s | 0.91s | 35 MB |
| `objdump` | 393K | 0.00s | 0.03s | 16 MB | 0.02s | 0.62s | 52 MB |
| `bash` | 1506K | 0.00s | 0.11s | 33 MB | 0.03s | 9.81s | 142 MB |
| `libc.so.6` | 1682K | 0.00s | 0.14s | 43 MB | 0.04s | 12.25s | 153 MB |
| `libstdc++.so.6` | 2571K | 0.01s | 0.23s | 48 MB | 0.18s | 756.84s | 239 MB |
| `libcrypto.so.3` | 4554K | 0.01s | 0.24s | 53 MB | 0.08s | 65.55s | 452 MB |

### Function recovery alone, without the rest of a full analysis

| binary | named | nocompiler time | nocompiler found | nocompiler recall | nocompiler not in code | rizin time | rizin found | rizin recall | rizin not in code |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `hello.a64.O2` | 10 | 0.00s | 11 | 100.0% | 0 | 0.03s | 12 | 80.0% | 0 |
| `hello.a64.O2.stripped` | 10 | 0.00s | 10 | 100.0% | 0 | 0.03s | 5 | 30.0% | 0 |
| `hello.static.a64` | 913 | 0.05s | 917 | 99.6% | 0 | 2.69s | 952 | 95.3% | 0 |
| `hello.static.a64.stripped` | 913 | 0.06s | 915 | 99.5% | 0 | 0.08s | 2 | 0.1% | 0 |
| `hello.go` | 1300 | 0.05s | 1312 | 100.0% | 0 | 1.97s | 1305 | 99.2% | 0 |
| `hello.go.stripped` | 1300 | 0.05s | 1311 | 99.9% | 0 | 0.13s | 2 | 0.1% | 0 |
| `cpp-hierarchy.a64.O2.rtti` | 39 | 0.00s | 39 | 100.0% | 0 | 0.04s | 39 | 100.0% | 0 |
| `cpp-hierarchy.a64.O2.rtti.stripped` | 39 | 0.00s | 39 | 100.0% | 0 | 0.03s | 2 | 5.1% | 0 |
| `panicky` | 645 | 0.12s | 645 | 100.0% | 0 | 1.11s | 647 | 99.7% | 0 |
| `driver.x64.O2` | 40 | 0.00s | 40 | 100.0% | 0 | 0.04s | 40 | 100.0% | 0 |
| `ls` | 6 | 0.02s | 195 | 100.0% | 0 | 0.05s | 11 | 100.0% | 0 |
| `objdump` | 2 | 0.03s | 317 | 100.0% | 0 | 0.08s | 7 | 100.0% | 0 |
| `bash` | 1671 | 0.11s | 2299 | 100.0% | 0 | 2.69s | 1827 | 75.7% | 0 |
| `libc.so.6` | 2249 | 0.13s | 3497 | 99.9% | 0 | 2.88s | 2470 | 95.5% | 0 |
| `libstdc++.so.6` | 3917 | 0.23s | 4676 | 100.0% | 0 | 5.55s | 4274 | 68.8% | 0 |
| `libcrypto.so.3` | 5363 | 0.25s | 10690 | 100.0% | 0 | 5.34s | 5754 | 94.4% | 0 |

### Functions found by the full analysis, against the symbol table

| binary | oracle | named | nocompiler found | nocompiler recall | nocompiler missed | nocompiler unnamed | nocompiler not in code | rizin found | rizin recall | rizin missed | rizin unnamed | rizin not in code |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `hello.a64.O2` | symtab | 10 | 11 | 100.0% | 0 | 1 (1 inside a named function) | 0 | 12 | 80.0% | 2 (2 within 16 bytes) | 4 (1 inside a named function) | 0 |
| `hello.a64.O2.stripped` | symtab of unstripped twin | 10 | 10 | 100.0% | 0 | 0 | 0 | 10 | 60.0% | 4 (3 within 16 bytes) | 4 (1 inside a named function) | 0 |
| `hello.static.a64` | symtab | 913 | 917 | 99.6% | 4 (1 within 16 bytes) | 8 (8 inside a named function) | 0 | 970 | 96.5% | 32 (32 within 16 bytes) | 89 (85 inside a named function) | 2 |
| `hello.static.a64.stripped` | symtab of unstripped twin | 913 | 915 | 99.5% | 5 (1 within 16 bytes) | 7 (7 inside a named function) | 0 | 822 | 78.9% | 193 (47 within 16 bytes) | 102 (98 inside a named function) | 1 |
| `hello.go` | symtab | 1300 | 1312 | 100.0% | 0 | 12 (12 inside a named function) | 0 | 1367 | 99.9% | 2 (1 within 16 bytes) | 69 (69 inside a named function) | 0 |
| `hello.go.stripped` | symtab of unstripped twin | 1300 | 1311 | 99.9% | 1 | 12 (12 inside a named function) | 0 | 1352 | 98.7% | 17 (4 within 16 bytes) | 69 (69 inside a named function) | 0 |
| `cpp-hierarchy.a64.O2.rtti` | symtab | 39 | 39 | 100.0% | 0 | 0 | 0 | 39 | 100.0% | 0 | 0 | 0 |
| `cpp-hierarchy.a64.O2.rtti.stripped` | symtab of unstripped twin | 39 | 39 | 100.0% | 0 | 0 | 0 | 2 | 5.1% | 37 | 0 | 0 |
| `panicky` | symtab | 645 | 645 | 100.0% | 0 | 0 | 0 | 718 | 99.7% | 2 (2 within 16 bytes) | 75 (72 inside a named function) | 0 |
| `driver.x64.O2` | symtab | 40 | 40 | 100.0% | 0 | 0 | 0 | 40 | 100.0% | 0 | 0 | 0 |
| `ls` | dynsym only | 6 | 195 | 100.0% | 0 | 189 | 0 | 202 | 100.0% | 0 | 196 | 0 |
| `objdump` | dynsym only | 2 | 317 | 100.0% | 0 | 315 | 0 | 316 | 100.0% | 0 | 314 | 3 |
| `bash` | dynsym only | 1671 | 2299 | 100.0% | 0 | 628 | 0 | 2495 | 82.6% | 291 (291 within 16 bytes) | 1115 (475 inside a named function) | 1 |
| `libc.so.6` | dynsym only | 2249 | 3497 | 99.9% | 2 (2 within 16 bytes) | 1250 (3 inside a named function) | 0 | 3512 | 96.3% | 84 (84 within 16 bytes) | 1347 (132 inside a named function) | 8 |
| `libstdc++.so.6` | dynsym only | 3917 | 4676 | 100.0% | 0 | 759 | 0 | 18392 | 71.7% | 1108 (1108 within 16 bytes) | 15583 (1523 inside a named function) | 13260 |
| `libcrypto.so.3` | dynsym only | 5363 | 10690 | 100.0% | 0 | 5327 | 0 | 11451 | 97.5% | 133 (133 within 16 bytes) | 6221 (428 inside a named function) | 429 |

Where nocompiler's time is above timer resolution, full analysis is **21x to
3,291x** faster than `rizin -A` (the top end is `libstdc++`, below), and peak
memory is **2.4x to 8.6x** smaller. Against `objdump` nocompiler uses about 10x
more memory (see the scorecard): `objdump` streams, while nocompiler and rizin
both keep a program model in memory.

## What each tool found that the other did not

`scripts/toolkit/compare_tools.py --explain` prints the set difference with the
symbol name at each address.

### rizin's exclusive entries are almost never at a symbol

On `hello.static.a64.stripped`, rizin reports 101 entries nocompiler does not, and
**one** is at a symbol. nocompiler reports 194 rizin does not, and **189** are
named functions. Same shape on every fixture with a complete symbol table.

Most of it is a four-byte offset. On aarch64, `_init` begins with a `nop`:

```
0000000000400250 <_init>:
  400250:  d503201f   nop
  400254:  a9bf7bfd   stp  x29, x30, [sp, #-16]!
```

rizin's entry is `0x400254`, one instruction late. On `bash` all 291 of rizin's
missed entries are of this kind.

### Where the gap is real: evidence rizin does not read

On `cpp-hierarchy.a64.O2.rtti.stripped` nocompiler finds all 39 functions;
`rizin -A` and `-AA` both find 2. All of nocompiler's come from `.eh_frame` FDEs:

```
$ nocompiler funcs fixtures/build/cpp-hierarchy.a64.O2.rtti.stripped --json | ...
38 ('.eh_frame FDE',)
 1 ('.eh_frame FDE', 'entry point')
```

Stripping keeps the exception tables, which give function boundaries. rizin does
not read them and relies on recursive descent from the entry point, which fails
under virtual dispatch. A design difference, and the largest recall gap in the table.

### `libstdc++`, which is the outlier in every column

`rizin -A` takes **12 minutes 37 seconds** on `libstdc++.so.6` and reports 18,392
functions (nocompiler: 0.23 s, 4,676). **13,260 of rizin's entries are in sections
that never become executable**: executable sections begin at `0x9c7c0`, but rizin
reports functions at `0x3fc8`, `0x4000` and `0x4004`, inside the dynamic symbol
and string tables.

rizin's `aa` takes 5.55 s and reports 4,274, none outside executable memory, so
both the time and the bogus entries come from what `aaa` adds, consistent with a
prelude scan over the whole image. One run, one version, one binary: a lead, not
a verdict. The evidence is in the run's JSON.

### Where nocompiler's extra entries come from

nocompiler reports more functions than the oracle names on system binaries (1,250
on `libc`, 5,327 on `libcrypto`), but those are `dynsym only` rows, where static
functions are unnamed by definition. nocompiler's **not in code** count is **0 on
every binary**. Where the oracle is complete, its unnamed entries are 8 or fewer
and all fall inside a named function.

## What nocompiler loses

The load row on `panicky`: `nocompiler info` takes 0.08s and 56 MB, `rz-bin -I`
0.02s and 19 MB. The cause is DWARF, not file size:

```
$ /usr/bin/time -f '%e s %M KB' nocompiler info fixtures/build/panicky
0.08 s 51332 KB
$ objcopy --strip-debug panicky panicky.nodebug
$ /usr/bin/time -f '%e s %M KB' nocompiler info panicky.nodebug
0.00 s 5376 KB
```

`panicky` is a 4.5 MB Rust binary with 1.8 MB of `.debug_str` and 1 MB of
`.debug_info`. `nocompiler info` parses debug information it does not need,
costing 0.08 s and 46 MB; `libcrypto.so.3` (4.5 MB, no DWARF) loads in 0.01s.
`rz-bin -I` skips DWARF unless asked. This is a nocompiler defect, not fixed here.

## The regression budget

[`scripts/toolkit/bench-budget.json`](../../scripts/toolkit/bench-budget.json),
checked by [`scripts/toolkit/check-bench-budget.py`](../../scripts/toolkit/check-bench-budget.py).
Ceilings only come down and floors only rise.

- **Deterministic half (checked everywhere):** recall and the unnamed count.
  Same bytes in, same numbers out on any machine, thread count or profile. Any
  difference from the recorded value fails, in either direction; moving it takes
  `--update` and a commit.
- **Cost half (recording machine, release build only):** wall time and peak
  memory ceilings. `--no-timing` skips them on other machines. Headroom over the
  recorded measurement (`TIME_HEADROOM`, `MEMORY_HEADROOM` in
  scripts/toolkit/check-bench-budget.py) is 2x on wall time (busy machine) and
  1.15x on peak memory. To ask "did this get slower", compare against
  `measured_seconds`, recorded beside each ceiling. Improvements are reported, not
  failed; lower ceilings with `--update` when a change intends it.
- **Speedup floor against rizin**, capped at 10x however large the measured ratio,
  so a future rizin fix to `libstdc++` does not fail our gate.
- Entries for system libraries are `portable: false`; runners check only the
  fixtures built from this repo's sources.

```
scripts/toolkit/check-bench-budget.py target/bench-tools.json                       # G8
scripts/toolkit/check-bench-budget.py target/bench-tools.json --portable-only --no-timing
scripts/toolkit/check-bench-budget.py target/bench-tools.json --update              # move it
```

## What CI does, and what it deliberately does not

- **No benchmark runs in CI.** Timings on shared runners cannot be compared with
  the ceilings in `bench-budget.json` or with each other.
- The `recall` job in [`.github/workflows/ci.yaml`](../../.github/workflows/ci.yaml)
  runs the deterministic half (recall and unnamed count) on every push, one run
  per binary, using only this repository's build. It takes seconds.
- The rizin comparison is run by hand on the machine above. (It was briefly a
  weekly CI job; that was a mistake, as its numbers were not comparable.)
- Ghidra is not installed on runners (400 MB plus a JDK).
  `scripts/toolkit/compare-tools.sh` uses it if `GHIDRA_INSTALL_DIR` is set.
- **The `recall` job has not been run**, since GitHub Actions cannot be exercised
  from this machine. Unverified: that `build-fixtures.sh` produces the same
  fixtures there, and that a release build plus fixture build fits the job's time
  budget.

## Rerunning this

```
cargo build --release
scripts/toolkit/compare-tools.sh                                      # the default corpus
scripts/toolkit/compare_tools.py --markdown target/bench-tools.json   # the tables above
scripts/toolkit/compare_tools.py --explain  target/bench-tools.json   # the differences
scripts/toolkit/check-bench-budget.py target/bench-tools.json
```

rizin comes from the distribution package. Set `GHIDRA_INSTALL_DIR` to add Ghidra;
[`compare-ghidra.sh`](../../scripts/toolkit/compare-ghidra.sh) compares function
recovery against it on its own. The two largest libraries were measured once
because one `rizin -A` on `libstdc++` takes ~12.5 minutes.

## What this does not measure

- **Ghidra**, by decision: its headless analyzer runs on aarch64, but its
  decompiler is x86-64 only. The earlier function-recovery comparison against
  Ghidra 12.1.3 is in [`scorecard.md`](scorecard.md).
- **rizin features nocompiler lacks** (debugger, hex editor, shell). nocompiler's
  `asm`, `repl` and `batch` are not measured either. The columns cover only the
  overlap.
- **Decompiler output quality**: see [DecBench](decbench.md), where nocompiler
  currently loses.
- **Anything but ELF on aarch64 and x86-64.**
- **A cold page cache.** All runs are warm, which favours the tool that reads
  less of the file: nocompiler, which memory-maps the image.
