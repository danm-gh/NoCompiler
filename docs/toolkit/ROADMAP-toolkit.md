# Roadmap

> **A historical milestone record, not a description of the code.** Milestones, scopes and "will"
> sentences below are plans unless the text says they shipped. What exists now: [MANUAL.md](MANUAL.md)
> (the commands and their options, `nocompiler --help`) and the code itself. Commands named here that
> `nocompiler --help` does not list (e.g. `nocompiler bundle`, `nocompiler ptx`) do not exist.
>
> **2026-11-23 restart.** The project now centres on typed RISC-V assembly ([../ROADMAP.md](../ROADMAP.md)).
> The verifier scopes below (PTX, RV32 firmware, the old RISC-V profile), `experiment/` and the proof
> commands were removed from the tree. They remain in git history before commit e21a7662. Links to
> them below are kept as plain text.

Status: in progress, 2026-09-13. Scope authority for nocompiler: what gets built, in what order, and
what is refused.

**Repositioning (2026-11-03).** nocompiler became *assembly-level formal verification with Lean 4*.
The verifier (scopes P, V0, F, R) is the product; the toolkit (M0-M12: loaders, decoders, IR,
decompiler, differ, annotation log) is development infrastructure for it. The verifier wins when the
two compete for effort. No toolkit output is an input to any proof. Sections below predate this.

## Where it stands

| Part | State |
| --- | --- |
| workspace, guards, fixtures, CI | built (M0) |
| ELF, PE and COFF, Mach-O, raw | built (M1) |
| AArch64 decoder | built, objdump parity over 395K fixture instructions, 99.67% decoded |
| x86-64 decoder | built, llvm-objdump parity over 4,760 instructions, 100% decoded |
| SLEIGH runtime and compiler | not started (M2) |
| i386, ARM32 and Thumb-2 decoders | not started (M2) |
| functions, CFG, xrefs, strings, jump tables, no-return | built and parallel (M3) |
| IR, lifters, interpreter, SSA, dataflow | built for AArch64 and x86-64, gated against real execution (M4) |
| stack promotion, ABI model, algebraic rules | built (M4) |
| decompiler to pseudo-C | built, output gated on compiling (M6) |
| type model, DWARF, PDB | not started (M5) |
| demanglers | Itanium, Rust both schemes, MSVC names (M5) |
| annotation log, content anchors, git merge | built (M7) |
| CLI with JSON on every command | built (M8) |
| binary diff | built (M10) |
| patch, signatures, emulation, queries | not started (M10) |
| benchmarks and scorecard | built (M11) |
| fuzzing, coverage and mutation tooling | built (M12); packaging not started |

Measured numbers: [`docs/toolkit/scorecard.md`](scorecard.md). In short: `libc.so.6` analyzes in
0.10s and 58 MB (3,517 functions, 95.3% fully analyzed) vs `objdump -d` at 0.26s for disassembly only;
both decoders at zero oracle disagreements; memory is about 10x objdump's. 164 tests, clippy clean.

nocompiler is a reverse engineering toolkit: CLI plus optional local project workspace. It loads a
binary, recovers functions, disassembles, lifts to IR, decompiles to C, diffs two builds, and writes
findings to a git-mergeable text log. One static Rust binary, no JVM, no required server, no
proprietary database. The repository's previous C++ x86-64 teaching disassembler was removed in M0
(still in git history); its `MEMO.md` notes moved under `docs/`.

## The bets

Pick the axes where Ghidra, rizin and IDA are limited by design, not effort.

1. **Startup and throughput.** Memory-map the image, analyze functions in parallel and lazily. Target:
   first useful output under 200 ms on a 100 MB binary; full `/bin/bash` analysis faster than
   `rizin -A` by a published, regression-tested factor.
2. **Annotations in git.** Each name/type/comment is one line in an append-only log keyed to a content
   anchor that survives rebuild and rebase. The log folds order-independently, so `git merge` has no
   conflict markers.
3. **Determinism.** Same bytes, same output, any thread count or machine.
4. **Proven, inferred, asserted.** Every fact carries its strength and evidence (an `.eh_frame` FDE
   boundary is not a prologue-pattern boundary).
5. **Automation first.** JSON on every command, stable exit codes, the CLI a thin client of the library.
6. **Breadth through SLEIGH, depth by hand.** A Rust SLEIGH runtime and compiler load Ghidra's processor
   specs; hand-written decoders for x86-64 and AArch64.

## Architecture

The library owns every fact; the CLI and any UI compute nothing of their own.

```
nocompiler-core      addresses, spaces, memory map, ids, error model, provenance
nocompiler-format    ELF, PE/COFF, Mach-O, raw, archives, overlays
nocompiler-arch      decoder trait, hand-written x86/x86-64 and AArch64/ARM
nocompiler-sleigh    .sla runtime plus the SLEIGH compiler (breadth)
nocompiler-ir        p-code-style IR, SSA, dataflow framework
nocompiler-analysis  partition, function discovery, CFG, jump tables, xrefs, strings
nocompiler-types     type model, DWARF, PDB, demanglers, type archives
nocompiler-decomp    regions, structuring, expression rebuild, C emission
nocompiler-db        content anchors, the annotation log, git merge semantics
nocompiler-diff      function matching, build-to-build diff
nocompiler-patch     assembler-backed patch sets
nocompiler-api       stable library surface and the versioned JSON schema
nocompiler-cli       the nocompiler binary (the toolkit)
```

Dependency edges run downward only; `nocompiler-core` depends on nothing in the workspace.

## Milestones

### M0. Clear the ground

- [x] Release-only build guards from h5i (`scripts/core/no-debug-guard.sh`,
      `scripts/core/deny-debug-build.py`), hook in `.claude/settings.local.json` (7.5 GB RAM machine).
- [x] Deleted `src/`, `test/`, `script/`, `CMakeLists.txt`; `MEMO.md` -> `docs/toolkit/x86-64-notes.md`.
- [x] Cargo workspace, edition 2024, MSRV pinned, `resolver = "3"`.
- [x] `[profile.release]` with `panic = "unwind"` (fuzz targets need it), debug symbols off.
- [x] Rust `.gitignore`; new `README.md`.
- [x] CI: fmt, clippy `-D warnings`, `cargo deny`, tests (dev profile on disposable runners).
- [x] `CONTRIBUTING.md` with the clean-room rule: public specs and papers only.
- [x] `fixtures/` of small committed binaries plus a fetch script for larger ones (coreutils,
      `libcrypto`, Go, stripped C++, Rust, a PE, an iOS dylib); DWARF ground truth where available.
- [x] Bench harness: wall time, peak RSS and output hash per fixture.
- [x] On-demand coverage (`cargo llvm-cov --workspace`) and mutation (`cargo mutants`, `mutants.toml`).
      Not in CI until the floors below become gates; a non-gating CI job bought nothing.

### M1. Containers

- [x] ELF32/64, both endians: program headers, sections, `symtab`, `dynsym`, GNU hash, versioning,
      `.dynamic`, `.init_array`, `.eh_frame`/`.eh_frame_hdr`, `.note.gnu.build-id`.
- [x] ELF relocations for x86-64 and AArch64 for `.o` loading (incl. `adrp` split immediates), gated by
      running functions out of objects against hardware.
- [x] ELF i386 relocations (REL): 17 types applied, TLS types recorded as unhandled; 37 relocations
      match `readelf` exactly, plus 1,828 in `.rel.debug_*`.
- [x] PE and COFF: image and object, imports/delay imports with IAT slots, exports, COFF symbols, PDB
      path, exception directory. Base relocations, resources, load config to do.
- [x] Mach-O thin and fat: `LC_FUNCTION_STARTS`, symbols, dylibs, UUID. Chained fixups, exports trie,
      dyld shared cache to do.
- [x] Raw blobs with explicit base/arch/entry, Intel HEX, S-record.
- [x] `ar` archives (GNU/BSD, long names, both index forms, thin), checked against `ar t` and `nm -s`.
      Archives are opened, not loaded as an `Object`.
- [x] Bun standalone module graphs (`bun build --compile`) listed from Bun's own layout; `module_info`
      and bytecode reported by size only.
- [x] Overlay detection, section entropy, packer heuristic: nine finding kinds with strength; a packer is
      named only from its own signature. 14 ordinary binaries produce no finding at `Inferred` or above.
- [x] Loaders treat input as hostile: typed errors, no panics, no allocation from attacker counts.
- [ ] Later, feature-flagged: WASM, .NET metadata, DEX, Java class files.

### M2. Instruction decoding

- [x] x86-64, table-driven in Intel manual notation: legacy prefixes, REX, 1/2/3-byte maps, mandatory
      prefixes, groups, SSE-SSE4.2. No VEX/EVEX/AVX.
- [x] AArch64 A64 incl. Advanced SIMD. SVE deliberately not decoded.
- [x] ARM32 and Thumb-2 incl. interworking and IT: 3,568 instructions over 12 objects vs
      `llvm-objdump-18`, 0 wrong, 0 undecoded (after a ~260,000-encoding sweep that found ~15,000
      disagreements). NEON, parallel/saturating/packing and exception-return declined.
- [x] i386 as a mode of the x86 decoder (0x40-0x4f are `inc`/`dec`, 32-bit defaults, absolute mod=00
      rm=101). Vs `llvm-mc`/`llvm-objdump` over 235,357 candidates: 0 wrong, 99.711% decoded; 100.000%
      over compiled fixtures. Declines match llvm's; extra decodes are listed with reasons.
- [x] SLEIGH runtime. `.sla` format in [`docs/toolkit/sla-format.md`](sla-format.md); reads all 137
      Ghidra files. 0 wrong vs objdump on AArch64 (19,710), x86-64 (5,688), RISC-V 64 (2,567, with no
      RISC-V code written). 16 more decode without panic. P-code lifts 100% RISC-V, 99.8% AArch64,
      98.5% x86-64; every gap is a user-defined op.
- [x] `.slaspec` front end: all 152 definitions parse, 133,097 constructors in 2 s; 24 encodings across
      10 architectures select exactly their constructor.
- [x] SLEIGH compiler `.slaspec` -> `.sla`, partial: all 152 compile and read back; our files decode
      20,000 encodings identically on RISC-V and x86-64, all but 8 on AArch64. 2 of 152 byte-match
      Ghidra's (payload 43%; p-code template allocation unknown). 150/152 agree on space table, 148 on
      constructor count.
- [x] Assembler for x86-64 and AArch64 that accepts our own disassembly: round trip over the corpus,
      0 wrong; byte-identical to `as`/`aarch64-linux-gnu-as` on 2,535 and 1,272 forms. Out-of-range
      branches are typed errors; SIMD and FP refused.
- [x] Formatting per architecture, Intel and AT&T for x86, formatter trait.

### M3. Program model and partition

- [x] Address spaces and a memory map handling overlays, `bss`, raw blobs at any base.
- [x] Function discovery layered by evidence: symbols, `.eh_frame`, PE unwind, `LC_FUNCTION_STARTS`, Go
      `pclntab`, ObjC, Swift, recursive-descent call targets, then prologue scan; each tagged.
- [x] Recursive descent with linear-sweep fallback, reconciled.
- [x] Basic blocks, CFG, tail calls, no-return propagation; each block records why it ended.
- [x] Jump tables (absolute, base-relative, entry-relative) on both architectures, bounded by the guard
      compare; compact byte/halfword tables refused without one. MSVC two-level tables to do.
- [x] Code-to-code and code-to-data xrefs incl. AArch64 `adrp`/`add`. Data-to-data to do.
- [x] Strings: ASCII, UTF-8, UTF-16LE by section. Go string headers and Rust slices to do.
- [x] Data marking (pointers, vtables, jump tables, literal pools): five observed proofs; 55,577 regions
      over 154 images, 8.72% of gap-scan bytes. Changed no function (zero firings); gated by a
      hand-built literal pool containing `stp x29, x30, [sp, #-16]!`.
- [x] Known gap: gcc's AArch64 `-O1`/`-Os` byte-entry table scaled from a separate `adr` anchor:

      ```
      ldrb w1, [x1, w3, uxtw]     ; a one-byte entry
      adr  x3, <anchor>           ; not the table's own address
      add  x1, x3, w1, sxtb #2    ; sign extended and scaled by four
      br   x1
      ```

      Not modelled, so `pick` in `em-paths.a64.O1` stays incomplete (recovers at `-O2`). Found by the
      emulation gate. The `ldrh` form is the same shape.
- [x] PLT thunks resolved to import names. GOT/IAT indirect forms to do.
- [x] Windows entry points: TLS callbacks, `.pdata`/`.xdata` (incl. ARM64 packed), SEH scope tables, base
      relocations, CFG and SafeSEH tables. Zero disagreements vs `llvm-readobj` on four PE images (x64,
      arm64, O0/O2). To do: resources, 32-bit `fs:[0]` chain, `.CRT$XC*` tables.
- [x] Parallel analysis with deterministic output.

### M4. IR and dataflow

- [x] p-code-style IR, explicit varnodes, no implicit effects, byte-addressed register file. Lifts
      99.52% (AArch64) and 99.83% (x86-64) of in-function instructions, incl. integer SIMD and FP.
- [x] x86-64 lifting with all flags, wide mul/div, SSE. Gated against native and qemu execution: 59 calls
      across five optimization levels per architecture, FP compared bitwise.
- [x] SSA with canonical whole registers; narrow reads are `SubPiece`, narrow writes masked merges.
- [x] Stack depth tracking; `alloca`/dynamic frames reported as unknown.
- [x] Memory promotion; refused when a stack address escapes or slots partially overlap.
- [x] Constant folding, copy propagation, DCE to a fixed point: 7,726 ops -> 915 on the corpus.
- [x] Algebraic rules: known-bits, local CSE, flag algebra back to comparisons.
- [x] Default calling convention per architecture.
- [x] Interval range analysis with widening over eight rounds: 117 results checked, 62 bounded.
- [x] Per-function calling convention detection (standard / fewer args / non-standard / unknown):
      33 of 37 `DW_TAG_call_site_parameter` registers found.
- [x] Prototype recovery: 186 prototypes, no argument lost.
- [x] Feedback edges with an explicit, budgeted schedule; callers settle no-return.
- [x] IR interpreter: ten semantic tests on real compiled functions vs independent Rust results. Found two
      lifter bugs (64-bit signed overflow always false; inverted csel alias condition).

### M5. Types

- [x] C type model (structs, unions, arrays, enums, function pointers, bitfields, typedefs, per-arch
      sizes) with correct declarator printing and a declaration parser.
- [x] DWARF 4 and 5: types, signatures, locals with frame offsets, line table; relocations applied to
      debug sections first. Checked vs readelf and the symbol table.
- [x] Structure recovery from access patterns (loop pointers followed through phis), gated against debug
      info it does not read.
- [x] DWARF inlined frames, call sites, location lists vs `readelf`: 39 inlined frames, 16 call sites,
      198 variables range for range; 230 variables change storage within their body.
- [x] PDB from public docs, vs `llvm-pdbutil` on clang/lld output: 14 procedures, 27 publics, 24
      frame-relative locals, 33 register ranges, 9 inlined frames, 25 section contributions. Same
      structures as DWARF; mismatched identity refused.
- [x] Demanglers: Itanium 94% exact vs `c++filt` over 5,953 libstdc++ symbols; Rust both schemes; MSVC
      names. Swift, ObjC selectors, MSVC type grammar to do.
- [x] Type archives: all 61 declarations of `elf.h` (`Elf64_Ehdr` 64 bytes, checked vs spec), all 91 of a
      preprocessed `stdint.h`. Ghidra `.gdt` import to do.
- [x] Recovered structures in the decompiler: declared field names, inferred ones as `field_<offset>`.
- [x] C++ vtables by symbol and scan, gated by interpreted virtual dispatch vs hardware.
- [x] RTTI, ctor/dtor identification, `this` typing, Itanium and Microsoft. libstdc++: RTTI names 56
      unnamed tables; stripped, 156 of 211. `-fno-rtti` degrades and says so. Restricting the ctor rule
      to offset zero took 335 claims with 114 wrong to 221 with none wrong.
- [x] Go `pclntab` and `moduledata`: 1,299/1,299 names from a stripped binary. Itabs and type
      descriptors to do.
- [x] Rust metadata: panic location strings (file, line).
- [x] ObjC classes/methods/selectors; Swift type, field and conformance descriptors (tested on fixtures
      written from the ABI, no Swift toolchain here; a weaker claim).

### M6. Decompiler

- [x] Region tree: sequences, two-way branches at the immediate post-dominator, natural loops, labelled
      goto otherwise.
- [x] Structuring into if/while/loops with break/continue; goto count as quality signal. Switch recovery
      and the SAILR loop to do.
- [x] Expression rebuild from SSA with correct precedence and casts.
- [x] Variable naming (multi-use values, phis, promoted slots, ABI arguments). Live-range merging to do.
- [x] C emission with each variable's name, type, size, role and storage. Token position map to do.
- [ ] Port Ghidra's 89 datatests: 61 cases (~48 of 89) ported, 56 pass, 5 `#[ignore]`d each naming a
      defect. The rest need processors, user types or Ghidra's SSA dump.
- [x] Gates: goto density with a falling ceiling; every recovered function in one TU that `clang` must
      accept. Density 0 at O0/O1/Os, 0.24 per function at O2/O3.
- [ ] Exit: DecBench above Ghidra on the unoptimized set (32.2 union, 29.3 structure). **Measured
      2026-09-13: 23.4 union, 22.9 structure.** Not met: 1.98 gotos/function vs angr's 0.57; all 124
      functions with 3+ gotos score zero on structure.
- [ ] Options are toggles on one engine, not rewrites.

### M7. The annotation store

Designed first, in [`docs/toolkit/design/db.md`](design/db.md).

- [x] Content anchors: instruction-shape fingerprint excluding branch targets (survives rebase/relink),
      exact body hash, address tiebreak; resolution reports which matched.
- [x] Anchors for data objects, inner addresses, struct fields, call sites.
- [x] Append-only log, one assertion per line, sequence number plus content-hash tiebreak;
      order-independent fold.
- [x] Merge with git alone; same-field conflicts resolve by the fold rule; losers can be listed.
- [x] Nothing recomputable is stored (boundaries, blocks, xrefs, inferred types).
- [x] Undo/redo as log operations; provenance (who, when, optional why).
- [x] Project file: binary hash, load config, analysis options only. Rebuilt binary refused; moved one is
      a distinct verdict.
- [x] Tests run real `git merge` on diverging branches.

### M8. The command line

- [x] One-shot subcommands: `info`, `sections`, `imports`, `exports`, `funcs`, `disas`, `decompile`,
      `xrefs`, `strings`, `search`, `graph`, `diff`, `patch`, `annotate`, `sig`.
- [x] `--json` everywhere against a versioned, checked-in schema; breaking it is a major bump.
- [x] Documented stable exit codes.
- [x] REPL using the CLI's own dispatch; five commands on libcrypto: 0.63s in a session vs 1.26s as
      five invocations.
- [x] Address expressions: symbols, `main+0x20`, `[rip+0x10]`, section-relative, file offset.
- [x] Paging, color, width-aware listing decided once from whether stdout is a terminal; piped output
      unchanged. `NO_COLOR`, `PAGER`, `NOCOMPILER_PAGER`; `--color`, `--no-pager`. JSON never coloured.
- [x] bash/zsh/fish completion and man page generated from the command tree.
- [x] `--progress` on stderr with a rate estimate; `Session::with_progress` callback over five
      `analyze()` stages, allocation-free, cost within noise.

### M9. Automation and agents

- [x] `nocompiler-api` shared by CLI and tests (decompilation, shapes, signatures, emulation, queries).
      Semver from 1.0 with a compatibility suite.
- [x] ~~MCP server~~: built and **removed**. It exposed 8 of 29 commands; `--json` plus exit codes
      already covered it.
- [x] Budgets: `--budget` (seconds, clock starts at command start) and `--limit` (items) on `decompile`
      and `disas`; partial results stay valid JSON, reason on stderr.
- [x] Batch mode: a script of commands -> one JSON document.
- [ ] Scripting: batch language first; embedded interpreter (likely Python) only for a real need, not in
      the first year.

### M10. The differentiators

- [x] Binary diff: matching by anchor, name and call-graph neighbourhood; matched/changed/added/removed
      with similarity; gated on a known patch.
- [x] Instruction-level diff: patience alignment over shape tokens excluding resolved targets; address
      changes classed as displaced (provable) or retargeted. Gated on three one-line source changes:
      substitution = 1 replacement; added statement = 4 insertions + 1 displaced branch; removed =
      3 deletions + 1. `_start` reports no change.
- [x] Patch sets: auditable, previewed, written to a sibling file by default, all-or-nothing, overlaps
      are conflicts, same-length edits. Mnemonic edits wait on the assembler.
- [x] Signatures in a sorted text format: 10 of 11 names recovered in a stripped copy, none wrong.
      Refuses ambiguous hashes, functions under 24 instructions, import thunks.
- [x] Signature corpus from distribution packages: `scripts/toolkit/build-siglib.sh` takes `.deb`,
      `.rpm`, tarballs, installed package names or `.a` files. Stripped `-static` `hello.c` vs this
      distro's `libc.a`, `libm.a`, `libc_nonshared.a`: 3,228 signatures from 2,016 members recover 497 of
      908 names (54.7%), 0 wrong (oracle: unstripped symbol table, any name at an address).
      IDA FLIRT `.sig` import is declined: its layout is only known from reverse engineering, which the
      clean-room rule forbids, and matching `.pat` needs FLIRT's undocumented CRC16.
- [x] `nocompiler emulate` on the M4 interpreter: runs a function with arguments, reports results and
      touched memory; nothing escapes. Gated against the processor's case table.
- [x] Path emulation with memory model and syscall stubs (answers, not actions), gated against hardware:
      a decrypted string, a masked pointer table's three targets, five jump tables confirmed per index.
- [x] Query language over seven entities, boolean operators, brackets, JSON; unknown fields are errors.
- [x] Dataflow queries: `calls to "memcpy" where arg3 is not bounded`. `unconstrained` (about the program)
      and `unknown` (about the analysis) are distinct verdicts; rows carry strength. Interprocedural and
      relational bounds to do.

### M11. Performance

- [x] Benchmarks vs `rizin -A`, rerun in CI with a budget: 16 binaries, 21x-3,291x faster, 2.4x-8.6x
      less memory, one losing row kept. `docs/toolkit/benchmarks.md`,
      `scripts/toolkit/bench-budget.json`. Ghidra headless opt-in via `GHIDRA_INSTALL_DIR`; its
      decompiler is x86-64 only, so not comparable on this aarch64 host.
- [x] Lazy, memoized session analysis: `funcs` on libcrypto 0.086s/55.3 MB -> 0.069s/50.7 MB.
- [x] On-disk cache keyed by content hash, format version and option bytes: hit 2.7-3.1x, miss costs
      25-35%. Mismatch is a full miss; damaged entries are a miss with warning (1,328 corruption
      positions, no wrong answer).
- [x] Memory: peak RSS -47.7% on the largest binary; 500 MB extrapolates to 4.6-6.4 GB (was 8.0-8.7).
      Mostly from interning blocks by range (8.47M stored, 2.69M distinct). Wall time unchanged.
- [x] `scripts/toolkit/flamegraph.sh`: found `funcs` spending 12.3% on content anchors up front.

### M12. Hardening and release

- [x] Mutation fuzzing of every loader and decoder in the ordinary test suite, corpus-seeded,
      time-bounded. First run found a panic on a 5-byte ELF-magic file. `cargo-fuzz` setup to do.
- [x] Caps on attacker-controlled counts, policy in [`docs/toolkit/design/limits.md`](design/limits.md):
      bound by file, then cap, check the cursor advanced, read through the reader.
- [x] `#![forbid(unsafe_code)]` everywhere except `nocompiler-cli` (`deny`); one exception, the memory
      map, justified in [`docs/toolkit/design/limits.md`](design/limits.md).
- [x] No-panic gate: 1.26M cases in 12 s, asserting no panic, a per-case ceiling, and self-consistent
      output. Found three unchecked address-addition defects, fixed.
- [x] Static musl builds, both Linux architectures: 4.4 MB aarch64, 5.5 MB x86-64 (run under qemu;
      aarch64 output byte-identical to glibc). No musl-gcc, `cross` or container. macOS and Windows
      compile but are marked unverified.
- [x] Packaging: `cargo install` checked from an empty root outside the checkout; `cargo package
      --workspace` for all 14 crates; Sigstore keyless signing, degrading to unsigned checksums.
      `install.sh` tested against a real archive and refuses a tampered checksum, missing `SHA256SUMS`
      or missing archive. The untested Homebrew formula was dropped.
- [x] `MANUAL.md`, design docs under `docs/toolkit/design/`, tutorial `docs/toolkit/tutorial.md`.

## V0. Binary-level Lean firmware research (2026-10-28 authorization)

Narrow exception to the architecture-priority rule: verify a real binary against an ISA model in Lean
without trusting CFGs, IR or decompiled C. Not a firmware framework.

- [x] Small bare-metal RV32I ELF exported with original bytes, initial memory, permissions, offsets.
- [x] Lean decodes the fetched words; an independent Lean ELF reader checks exported memory against the
      original-byte literal, which the runner checks against every input byte (not just SHA-256).
- [x] Strict subset with wraparound, x0, signed immediates, permission/alignment/bounds faults, explicit
      unsupported/fuel failure.
- [x] All byte inputs: bounded reachability, exact clamped output, output bound, whole-memory frame;
      kernel-checked, axioms audited. No compiler, Rust, hardware or Embassy claim.
- [x] `no_std` Rust fixture at O1 and O2 with explicit memory ABI and pinned compiler; QEMU differential
      tests supplement ISA fidelity.
- [x] Superseded by F.

Details were in `verification-rv32.md` (removed); code in `nocompiler` and `verification/rv32`.

## F. Scoped firmware verification (2026-10-28 owner authorization)

Lean-kernel-checked binary-level safety for firmware on one RISC-V board; trusts no decompiler, CFG or
IR. Docs were `firmware-verification.md` (removed). Items are checked only when their acceptance ran.

- [x] **F1. Stable baseline.** V0 checker exits 0 from a fresh clone with identical image hashes;
      remaining failures need `scripts/toolkit/build-fixtures.sh` prerequisites.
- [x] **F2. One scope.** SiFive HiFive1 Rev B (FE310-G002, E31 RV32IMAC), M-mode, boot `0x20010000`,
      16 KiB DTIM, CLINT. `boards/hifive1-revb.json` is the single source; Lean board generated, stale
      copies refused. (2026-10-29.)
- [x] **F3. Semantics.** RV32IMAC + Zicsr + Zifencei + MRET/WFI, M-mode CSRs, interrupts, devices; fails
      closed. (2026-10-29: 62,773-transition QEMU `sifive_e` replay with 170 interrupts; ~30k random
      instructions over all 84 kinds; 30 negative controls.)
- [x] **F4. Symbolic proofs.** Clamp for all 2^32 inputs; loop by invariant; contracts with frames;
      nonvacuity; axioms only `propext`, `Quot.sound`, `Classical.choice`. (2026-10-29: `clamp_all`,
      `duty_contract`, `nonvacuous`.)
- [ ] **F5. General workflow.** `nocompiler check` on a job file -> JSON status `proved`,
      `counterexample`, `unknown`, `unsupported`, `resource_exhausted`, `error`. Done: job files,
      statuses, limits, `--resume`, staleness. Open: automatic proofs and replayed counterexamples
      (`counterexample` never emitted).
- [x] **F6. Environment model.** Boot state, CSRs, interrupts, CLINT/UART/PWM, nondeterminism explicit;
      QEMU replay covers interrupts and devices. (2026-10-29.)
- [ ] **F7. Embassy firmware proof** (executor, timer interrupt, channel; every PWM duty write <= 100).
      Not proved. `Theories/Absint.lean` checker proved sound (`check_sound`, `check_sound_hybrid`).
      A fault-free certificate was found (65,845 nodes, 2026-10-29) but its 29 MB source does not
      elaborate in 24 GB (aborted at 593 s, 13.8 GB). Open: O(log n) node index, compact encoding, fewer
      nodes.
- [ ] **F8. Packaging.** Done: pinned toolchains, `scripts/check-firmware-verification.sh`, result
      binding and staleness, CI job (never run on a runner), malformed-input controls, install guide,
      offline recheck bundles (`nocompiler bundle`), `leanchecker` replay, review by a separate agent
      session. Open: human expert review, first green CI run.

## R. RMK on RISC-V (2026-10-29 owner authorization)

Target: upstream [RMK](https://github.com/rmk-rs/rmk) pinned at
`71556128fa72881fc35f0bf6c292d5e28ad9568d`, example `examples/use_rust/qemu-riscv-rynk`
(`riscv32imac-unknown-none-elf`, Embassy, mock time, UART16550 at `0x10000000`, semihosting, Rynk via
`HostService::run_session`, `LockConfig { insecure: true }`). Not a claim that RMK is verified. QEMU
`virt` gets its own board model. ESP32-C3/C6 BLE later. Checkpoint notes (`RMK checkpoint`) removed.

- [ ] **R0. Reproducible target.** Not accepted. Evidence pin `f39d833f…` was not cleanly reproduced.
      `verification/rv32/rmk/build-canonical.sh` gives `5871dcee…` byte-for-byte only at its fixed path on
      this machine (`verification/rv32/rmk-r0-audit/AUDIT.md`); the checkout path changes 66,551
      `.text` bytes via Cargo path-crate metadata. Evidence not migrated to `5871dcee`.
- [x] **R1. QEMU `virt` RV32 board.** (2026-10-29: `boards/qemu-virt-rv32.json`; `tools/run_rmk_replay.py`
      replays 299,999 transitions, 441 UART reads and 24 writes equal to QEMU's MMIO log, 3 semihosting
      calls; 8 controls in `tools/test_rmk_replay_controls.py`.)
- [ ] **R2. Property after code inspection.** Candidates: arbitrary UART input never faults or escapes
      buffers; state changes only through accepted commands (`insecure: true` as stated assumption).
- [ ] **R3. First proof on emitted code.** Partial. On `f39d833f`: memmove for every size, direction and
      alignment (`Memmove.contractAll`; jobs `jobs/rmk/rmk-memmove-small.json`,
      `jobs/rmk/rmk-memmove-contractB.json`); COBS decoder (`jobs/rmk/rmk-cobs-decode.json`, 9/9
      controls); all four deframer methods unconditionally (`tail_contract`, `park_contract`,
      `unpark_contract`, `next_contract`, via `copy_contract`). 74 modules rebuild in 786 s, pass
      leanchecker, standard axioms only.
- [ ] **R4. Toward the session.** Partial. Proved: `recv_step'`, `unpark_step`, `rx_loop`, `none_step`,
      `session_round` and `unpark_round` (one loop round preserving `SessInv` or reaching an explicit
      boundary), `init_round` (under undischarged `TopicsNewContract`), `memset_words`, `encode_spec`,
      `send_bytes`; composition tools `reach_on_runs`, `panic_absorbing`, `reach_no_panic` and the
      event-aware `Lands` trees. `some_round` depends on `DispatchContract` and `EncodeContract`, which
      are proved nowhere; the original contracts were refuted (3ecd81b), `DispEnv` repaired, `EncEnv`
      not, so `some_round` is still vacuous. Open: first poll reaching `InitAt`, dispatch (a 12.6 KB
      async state machine), the 0xff path, Some-to-send connection, executor between polls, yield
      termination under LR/SC spurious failure. Map: `verification/rv32/rmk/session-map.md`.
      **`SessionSafe` is not proved.**

Out of scope: Cortex-M, multiple harts, DMA, U-mode/PMP, microkernels, timing, other boards, verified
Rust or compilers, all of Embassy.

## P. PTX kernel verification (2026-10-31 owner authorization)

Prove memory safety, race freedom and functional correctness of PTX (AI-written or compiled) in Lean 4
against a Lean spec, trusting neither the LLM nor a compiler. Design was in `verification-ptx.md`
(removed). Lean project `verification/ptx` (Lean v4.35.0, no Mathlib); parser/exporter
`crates/nocompiler-ptx` via `nocompiler ptx`.

- [x] **P0. Prior work** (`facebookresearch/lean_kernel_verify`, `alinamiretai/trident`,
      `verse-lab/velvet`) studied. (2026-10-31.)
- [x] **P1. Semantics and sequential proofs.** Integer/global subset (`add sub mul.lo mul.wide mad.lo and
      or xor not shl shr mov setp selp cvt cvta.to.global ld.param ld.global st.global bra ret exit`,
      predication, `%tid %ntid %ctaid %nctaid`) with faults; round-trip-checked parser. (2026-10-31:
      `sum_correct`.)
- [x] **P2. SIMT and race freedom.** `grid_sound`; `vadd_correct` on nvcc 13.2 PTX (`G·B ≤ 2^31`),
      `saxpy_correct` grid-stride for all `G`, `B`, `n`; controls `nobound_faults`, `tid_races`,
      `sub_wrong`. SC-to-PTX memory model transfer is an assumption. `scripts/check-lean-ptx.sh` ~30 s.
- [x] **P3. Automation** for class `map32`. `nocompiler ptx check` with an `nocompiler.ptx.spec.v1` spec
      proves via `Ptx/Auto` or replays a counterexample. 0 of 21 mutants proved (20 refuted, 1 unknown);
      102 M5 kernels proved. (2026-11-01.)
- [x] **P4. Shared memory, barriers, reductions.** `.shared`, `bar.sync 0`, `atom`/`red`/`atom.cas`;
      `phase_sound`; `reduce_correct`, `scan_correct`, `reduce_atomic_correct`; classes `reduce32`,
      `scan32`. 0 of 14 mutants proved; GPU difftest 1039 launches of 529 kernels identical.
      `scripts/recheck-ptx.sh`: 24 theorems, 0 of 35 mutants proved. (2026-11-01.)
- [x] **P5. AI-generated PTX at scale** (`verification/ptx/m5`). 115 agent-written kernels, 11 seeded
      defects: 102 of 104 correct ones proved, 2 unsupported; 9 defects refuted, 2 unsupported; proof
      median 3.5 s, max 8.8 s; vs nvcc -O3 median 1.00 on A10G; difftest 829 launches identical. Limits
      in `m5/RESULTS.md`. Rerun with 14 nvcc CUDA kernels (`m5/m4/RESULTS.md`): first run 3 proved,
      1 refuted, 6 unknown, 4 unsupported; after fixes 6/3/1/4 (three real defects found); 24 mutants:
      0 proved. (2026-11-01.)
- [x] **P6. Supplied proofs.** `--proof`, generated module `NoCompilerSpec`, checker `proofcheck`;
      `a_direct` and `s_pingpong` proved; `proofs/controls.sh`: 2 accepted, 10 refused (incl.
      `debug.skipKernelTC`, `native_decide`). (2026-11-01.)
- [x] **P7. Commutative atomics.** `phase_sound` over `CellAlg`, 16 algebras in
      `Ptx/Logic/CellAlgs.lean`; class `accum`; 16 nvcc benchmarks proved; 0 of 11 mutants; 1071
      contended launches identical. No rule for `exch`/`cas`; shared-memory atomics not covered.
      (2026-11-01.)
- [x] **P8. Floating point** `.f32`/`.f64` with all rounding modes, `.ftz`, `.sat`, NaN, subnormals.
      (2026-11-02: 311 kernels, 622 launches, ~677,000 results identical; rounding core proved equal to
      lean-ieee754 in a separate Mathlib project; unrounded `add/sub/mul` and approximate instructions
      refused; specs `bit_exact` or `max_ulps`; 16 of 16 agent kernels proved; 0 of 13 float mutants.
      Open: error bounds beyond bit-exact, float reductions, `.f64` maps. `scripts/recheck-ptx.sh`
      90 min: 26 proved, 3 refuted, 2 unsupported; 0 of 59 mutants; difftest 1693 launches identical.)

Out of scope: SASS, ptxas/driver translation, other float formats, the PTX memory model beyond the
race-free fragment, warp-level ops, tensor cores, texture/surface memory, kernels the theorems don't name.

## Quality gates

Green before every merge to main.

| Gate | What it checks |
| --- | --- |
| G1 | `cargo fmt --check`, `cargo clippy --release -- -D warnings`, `cargo deny` |
| G2 | `cargo test --release --workspace` |
| G3 | Decoder parity against `objdump` and `iced-x86` on the fuzz corpus |
| G4 | Function boundary precision and recall against DWARF ground truth, per fixture |
| G5 | Determinism: same output hash at 1, 4 and 10 threads, on two runs |
| G6 | No panic and no timeout on the malformed-input corpus |
| G7 | Decompiler goto density and recompilability against the recorded baseline |
| G8 | Benchmark wall time and peak RSS inside the regression budget |
| G9 | Annotation log merge scenarios fold to the expected state |
| G10 | Line and branch coverage at or above the floor for the crate |
| G11 | Mutation score at or above the floor for the crate |
| G12 | DecBench union and recompile rates at or above the last release, per dataset |

## Test coverage targets

Test count is not the target (Ghidra: 1,946 files, 18,999 `@Test`, mostly GUI/framework; its
decompiler is tested by 89 XML datatests). The measures:

### Oracle-backed suites

| Suite | What the oracle is | Reference point | nocompiler target |
| --- | --- | --- | --- |
| Decoder parity | `objdump` and `iced-x86` on the same bytes | rizin ships 6,333 named cases and 24,625 lines of assembly vectors | every instruction in the fixture corpus, plus 10^8 randomly generated encodings per architecture, with zero unexplained disagreements |
| Semantic lift | native execution of the same code | Ghidra's PCodeTest compiles 21 C bodies per target and emulates them | the same C bodies plus our own, executed natively and under the nocompiler emulator, compared on every observable |
| Function boundaries | DWARF and PE unwind records | none published | precision and recall per fixture, tracked per release |
| Decompiler behavior | recorded baseline, reviewed on change | Ghidra 89 datatests, kuna 83 files and 675 assertions | 89 ported cases before the M6 gate opens, then one case per fixed bug, permanently |
| Type recovery | DWARF types in the fixture that has them | none published | agreement rate per type category, tracked per release |
| Annotation merge | `git merge` itself | none | every scenario in the design doc, run against real git |

Decoder disagreements are bugs or known divergences with a checked-in written reason.

### Coverage floors

`cargo llvm-cov`, per crate:

| Crate | Line | Branch |
| --- | --- | --- |
| `nocompiler-format`, `nocompiler-arch`, `nocompiler-sleigh` | 90% | 85% |
| `nocompiler-core`, `nocompiler-ir`, `nocompiler-db`, `nocompiler-types` | 85% | 80% |
| `nocompiler-analysis`, `nocompiler-decomp`, `nocompiler-diff`, `nocompiler-patch` | 75% | 65% |
| `nocompiler-cli` | 60% | 50% |

### Mutation score

`cargo mutants`, fraction of mutants killed:

| Crate | Floor |
| --- | --- |
| `nocompiler-format`, `nocompiler-arch`, `nocompiler-core` | 85% |
| `nocompiler-ir`, `nocompiler-db`, `nocompiler-types` | 75% |
| everything else | 60%, or an exemption with a written reason |

Plan: mutate the diff on pull requests, the whole workspace nightly.

### Fuzzing

- Every loader, decoder and demangler has a target with a checked-in corpus that grows with each crash.
- Metric: edge-coverage plateau per target, recorded per release.
- A fuzz crash becomes a unit test with the minimized input before the fix lands.

### Where the tests live

- Unit tests next to the code; cross-module tests in each crate's `tests/`.
- `fixtures/` with a manifest of source, build flags and available ground truth.
- `tests/golden/`: one baseline per case, reviewed in the change that moves it.

## Scorecard

Recorded in `docs/toolkit/scorecard.md` every release, losses included.

| Measure | Against |
| --- | --- |
| Time from invocation to first function listing | Ghidra headless, `rizin -A` |
| Full analysis wall time and peak RSS per fixture | same |
| Function boundary F1 on stripped binaries | DWARF ground truth |
| Variable type agreement in decompiled output | DWARF ground truth |
| Goto density per decompiled function | Ghidra decompiler on the same fixture |
| Fraction of decompiled functions that recompile | absolute |
| Byte-identical output across runs and thread counts | absolute |
| Patch-diff: does the changed function rank first | a set of known CVE build pairs |

### DecBench

[DecBench](https://decbench.com) is the external check: 39 projects at several optimization levels,
94,575 functions across 803 binaries, scored against source.

| Metric | What it compares |
| --- | --- |
| Structure (GED) | graph edit distance between the source CFG and the decompiled CFG, 0 being isomorphic |
| Types | recovered variable types against DWARF |
| Recompile | recompile the decompiled function with the original toolchain, then compare assembly by Jaccard similarity with linker-dependent operands normalized away |

Union = perfect on at least one of the three. 2026-08-29 snapshot, percent of functions, unoptimized
(O0, stripped) set of 34,406 functions:

| | Union | Structure | Types | Recompile |
| --- | --- | --- | --- | --- |
| Hex-Rays | 47.9 | 45.7 | 8.7 | 0.8 |
| kuna | 46.8 | 44.8 | 8.1 | 3.0 |
| angr | 45.7 | 41.2 | 12.1 | 0.6 |
| Ghidra | 32.2 | 29.3 | 7.7 | 0.2 |
| Binary Ninja | 28.9 | 24.0 | 10.4 | 0.2 |
| r2dec | 22.1 | 21.5 | 2.3 | 0.1 |

Plain `-O2` union: kuna 31.4, Hex-Rays 30.7, angr 30.3, Ghidra 21.7. Large-function tail (1,987
functions): kuna 1.6, Binary Ninja 0.8, angr 0.7, Hex-Rays 0.6, Ghidra 0.4.

Implications:

1. **Ghidra is not the bar.** Beating it (32.2 union, 29.3 structure) is the M6 exit criterion; the
   real bar is Hex-Rays at 47.9.
2. **Recompilation is wide open** (best: kuna 3.0). M6 optimizes for it, hence the G7 gate.
3. **Large functions are open** too (under 2% for everyone); scale is an M11 commitment.
4. **LLM results are a scale artifact.** Codex 57.2 and Claude Code 56.4 union on the 250-function
   sample, 0.2 on the full 34,406 set. That argues for a fast deterministic engine an agent drives (bet 5).

Tasks:

- [x] DecBench dataset in the fixture corpus and G4: 16 of 39 projects build here, 592 binaries at three
      levels, outside the checkout. Against `readelf`'s DWARF over 95,697 functions: recall/precision
      1.000/1.000 stripped, 0.766/0.937 with `.eh_frame` removed too. See
      [`docs/toolkit/boundaries.md`](boundaries.md).
- [x] Out-of-tree backend `scripts/toolkit/decbench_nocompiler.py`, driven by `scripts/toolkit/decbench.sh`.
- [ ] Submit to the 250-function sample set once M6 produces output.
- [x] Record DecBench numbers in `docs/toolkit/scorecard.md` per release. First run: 23.4 union vs angr's
      37.0 on the same slice; method and defects in [`docs/toolkit/decbench.md`](decbench.md).

## Not building

Each is a decision; reopening needs a new reason.

- **A full desktop GUI.** The 2026-10-08 request allows a local dashboard, durable project tasks and a
  decompiler pane, with no mandatory service or desktop framework; the CLI stays complete. See
  [`docs/toolkit/dashboard.md`](dashboard.md).
- **A debugger.** The M10 emulator runs paths for analysis; it does not attach to processes.
- **Ghidra script compatibility.** Running Java is what this project avoids.
- **Exotic architectures ahead of depth.** x86-64 and AArch64 on ELF, PE and Mach-O first, SLEIGH breadth
  aside. Only exceptions: V0, F, R (RISC-V firmware proofs) and P (PTX in Lean, 2026-10-31). P adds no
  PTX/SASS disassembly, lifting or decompilation.
- **Reverse engineering the incumbents' internals.** Clean-room: public specs, papers, permissively
  licensed source within its license.
- **Unpackers for named commercial protectors.** Emulation and queries stay general.

## Order of work

M0 and M1 first. M2's hand-written x86-64 decoder precedes the SLEIGH compiler (corpus is mostly x86-64;
it shapes the decoder trait). M3 and M4 are the long middle. M7 runs parallel to M3 (anchors need only
boundaries and an instruction stream). M6 is hardest and last. First announceable release: M0-M4 plus
M7 and M8 — a fast deterministic disassembler with git-native annotations and JSON.
