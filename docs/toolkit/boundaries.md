# G4: function boundaries against DWARF

G4 in `ROADMAP-toolkit.md` is function boundary precision and recall against
DWARF ground truth. `scripts/toolkit/boundary-gate.sh` measures it over 95,697
ground-truth functions in 592 binaries from 16 real projects at three
optimization levels.

```bash
cargo build --release
scripts/toolkit/decbench-fixtures.sh --all     # optional but this is where the corpus is
scripts/toolkit/boundary-gate.sh
```

With no corpus it skips and says so. It exits non-zero only when a floor is
missed. A full run takes 48 seconds.

## Method

- **Oracle:** `readelf --debug-dump=info`. Every DWARF `DW_TAG_subprogram` with
  `low_pc` and `high_pc` is a ground-truth function, read from the
  **unstripped** binary. nocompiler runs on a copy without debug info.
- **Two modes:**

  | mode | what is removed | what it measures |
  | --- | --- | --- |
  | `stripped` | `strip --strip-all`: symbols and every `.debug_*` | reading `.eh_frame` |
  | `blind` | also `.eh_frame` and `.eh_frame_hdr` | boundary *recovery* |

  `strip --strip-all` keeps `.eh_frame`, which has an FDE with exact start and
  length per function, so `stripped` only tests the `.eh_frame` reader. `blind`
  is the real recovery test, and matches Windows binaries without unwind data,
  firmware, static blobs and hardened binaries.
- **Precision scope:** runtime code with no DWARF (PLT thunks, `_init`,
  `_fini`, linked C runtime) is out of scope. The precision denominator is
  reported functions **inside a byte range DWARF covers**; a function starting
  inside a ground-truth body is a split and counts as a false positive. The
  unscoped count is printed as `reported`.
- **`exact`:** fraction of ground-truth functions where both start and size
  match.
- **Start matching is exact-address:** one instruction late scores zero, which
  is stricter than some published F1 numbers.

## The corpus

The gate uses whichever corpora are present.

- **`fixtures/build`** (`scripts/toolkit/build-fixtures.sh`): a few C files at
  two optimization levels plus the C++ and Go fixtures. 1,447 ground-truth
  functions, 1,299 of them in the Go binary. Too small and lopsided to conclude
  from.
- **DecBench** (`scripts/toolkit/decbench-fixtures.sh`): 16 upstream projects at
  O0, O2 and O2-noinline with DWARF kept; 94,250 ground-truth functions in 585
  binaries.

`decbench-fixtures.sh` reads each project's recipe from the DecBench TOML,
fetches and builds it in `~/.cache/nocompiler/decbench` (552 MB for these 16),
and writes `fixtures/build/decbench/manifest.tsv` (gitignored with the rest of
`fixtures/build`). It writes nothing inside the DecBench checkout and needs no
DecBench Python package, virtualenv, angr or Joern (unlike
`scripts/toolkit/decbench.sh`).

```bash
scripts/toolkit/decbench-fixtures.sh --list          # the 39 recipes
scripts/toolkit/decbench-fixtures.sh zlib bzip2      # named projects
scripts/toolkit/decbench-fixtures.sh --all           # everything that builds here
DECBENCH_OPTS=O0,O2 scripts/toolkit/decbench-fixtures.sh zlib
```

16 of 39 build here; the rest need an autotools bootstrap, a sysroot, or a
missing dependency. Each failure names its log under
`~/.cache/nocompiler/decbench/log/` and is skipped. The manifest is rebuilt from
the whole cache each run, so adding a project extends the corpus.

## The numbers

Measured 2026-09-14, aarch64, gcc 13.3, nocompiler at `03d0db8` plus the working
tree. 592 binaries, 95,697 ground-truth functions.

### stripped: `.eh_frame` present

| | bins | truth | recall | prec | exact |
| --- | --- | --- | --- | --- | --- |
| all projects O0 | 198 | 34,614 | 1.000 | 1.000 | 0.997 |
| all projects O2 | 198 | 24,758 | 1.000 | 1.000 | 0.922 |
| all projects O2-noinline | 195 | 35,026 | 1.000 | 1.000 | 0.959 |
| **TOTAL** | **592** | **95,697** | **1.000** | **1.000** | **0.953** |

This shows the `.eh_frame` reader is correct, not boundary recovery. `exact` is
the informative column: at O2 (0.922) function ends are still misjudged even
with the start given.

### blind: `.eh_frame` removed

| | bins | truth | scope | reported | recall | prec | F1 | exact |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| all O0 | 198 | 34,614 | 34,449 | 49,803 | 0.985 | 0.990 | 0.987 | 0.982 |
| all O2 | 198 | 24,758 | 19,068 | 34,442 | 0.683 | 0.887 | 0.772 | 0.600 |
| all O2-noinline | 195 | 35,026 | 23,366 | 38,940 | 0.599 | 0.899 | 0.719 | 0.528 |
| **TOTAL** | **592** | **95,697** | **78,194** | **124,496** | **0.766** | **0.937** | **0.843** | **0.706** |

Per project, all three levels, largest first:

| project | bins | truth | recall | prec | exact |
| --- | --- | --- | --- | --- | --- |
| coreutils | 327 | 46,650 | 0.716 | 0.934 | 0.652 |
| shadow | 120 | 13,402 | 0.683 | 0.881 | 0.669 |
| bash | 21 | 8,257 | 0.963 | 0.994 | 0.916 |
| iproute2 | 6 | 5,053 | 0.865 | 0.985 | 0.813 |
| e2fsprogs | 3 | 5,040 | 0.950 | 0.990 | 0.930 |
| tar | 3 | 3,591 | 0.794 | 0.920 | 0.742 |
| diffutils | 12 | 2,294 | 0.759 | 0.901 | 0.667 |
| zlib | 21 | 2,195 | 0.777 | 0.929 | 0.749 |
| findutils | 3 | 1,912 | 0.745 | 0.901 | 0.701 |
| libedit | 3 | 1,528 | 0.897 | 0.974 | 0.873 |
| fixtures | 7 | 1,447 | 0.964 | 0.991 | 0.240 |
| grep | 3 | 1,291 | 0.739 | 0.931 | 0.686 |
| kmod | 3 | 1,132 | 0.793 | 0.929 | 0.777 |
| cronie | 9 | 578 | 0.905 | 0.885 | 0.894 |
| sysvinit | 42 | 542 | 0.367 | 0.713 | 0.358 |
| gzip | 3 | 469 | 0.768 | 0.876 | 0.642 |
| bzip2 | 6 | 316 | 0.737 | 0.866 | 0.642 |

Observations:

1. **Optimization costs a third of recall, and inlining is not the cause.**
   O2-noinline (0.599) scores below plain O2 (0.683), so the loss comes from
   ordinary optimized code generation, not inlined bodies.
2. **Precision holds up better than recall** (0.937 blind vs 1.000 stripped):
   without unwind tables nocompiler misses functions rather than inventing them.
3. **The project predicts the score, not its size.** Single large binaries with
   dense call graphs (`bash`, `e2fsprogs`) score high; many small binaries with
   table-reached or unreached functions (`coreutils`) score low.
4. **Worst case: small static binaries.** In `sysvinit` (0.367),
   `readbootlog` and `fstab-decode` return nothing against three or four
   ground-truth functions each.
5. **Local fixtures are not representative.** `fixtures` (0.964 recall, 0.240
   exact) is dominated by the Go binary's own metadata; `fixtures O2` scores
   0.075 blind on 53 functions, a small-denominator artifact. 98.5% of the
   ground truth comes from DecBench.

## Floors

Set slightly under the measured run as regression detectors, not targets;
raise a floor in the commit that moves the number.

| floor | value | measured |
| --- | --- | --- |
| stripped recall | 0.99 | 1.000 |
| stripped exact | 0.70 | 0.953 |
| blind recall | 0.75 | 0.766 |
| blind precision | 0.90 | 0.937 |

`BOUNDARY_FLOOR=0` disables the check, for partial-corpus runs whose totals are
not comparable.

## Limitations

- **aarch64 only.** Not measured on x86-64, where the discovery heuristics
  differ.
- **16 of 39 DecBench projects.** Recipes needing autotools bootstrap or missing
  dependencies were skipped.
- **coreutils is 49% of the ground truth**, so TOTAL is weighted towards it;
  read the per-project table before quoting one number.
- **No comparison with other tools** (e.g. Ghidra, rizin) yet.
