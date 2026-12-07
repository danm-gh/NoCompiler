# Info-ZIP unzip 6.0: crc32 with the AArch64 CRC32 instructions

An independent reproduction, with NoCompiler, of the unzip result in Tacit Research's
[post](https://tacitresearch.com/blog/proved-faster-machine-code/) (2026-12-04): one function of
unzip (C), `crc32`, a byte-at-a-time table-driven CRC loop, rewritten with `crc32x` / `crc32b`.
Their build, inputs and loader are not public; this reproduces the idea, not their numbers.

## Files

| file | what |
| --- | --- |
| [fetch.sh](fetch.sh), [fetch.sha256](fetch.sha256) | Debian unzip 6.0-28 source and an arm64 glibc sysroot into `WORK` (default `~/.cache/nocompiler-unzip`; never committed) |
| [build.sh](build.sh) | AArch64 build with clang: `generic` (-O2) and `v2` (-O3 -mcpu=neoverse-v2); `CRC32_ASM=FILE.s` relinks a rewrite |
| [asm/crc32_x.s](asm/crc32_x.s) | the rewrite: same frame and `get_crc_table` call, `crc32x` per 8 bytes, `crc32b` per byte (typed-assembly annotations) |
| [asm/crc32_x_checked.s](asm/crc32_x_checked.s) | variant that checks the 256 table entries at run time (cannot be patched in place: it has a .bss flag) |
| [patch.py](patch.py) | writes the rewrite in place over `crc32` in the linked ELF (`udf` padding; every byte outside crc32 unchanged, checked) |
| [check.sh](check.sh), [mkinputs.py](mkinputs.py) | unzip `-t`/`-p` under QEMU against Python's zipfile on 5 archives |
| [crc_test.sh](crc_test.sh), [crc_test.c](crc_test.c) | the compiled crc32 against a rewrite: lengths 0..4100, 16 offsets, NULL buffer |
| [profile.py](profile.py), [summarize.py](summarize.py), [RESULTS.md](RESULTS.md) | modeled speed (below) |

## The pair

For the `generic` build the original and the rewrite share the first nine instructions byte for
byte (frame, argument moves, `bl get_crc_table`), and their loops correspond one to one: the C
source is already unrolled (`DO8` while `len >= 8`, then `DO1`), and so is the rewrite (`crc32x`
loop, then `crc32b` loop). They differ in how one byte (eight bytes) updates the CRC: the original
loads `tab[(c ^ b) & 0xff]` from the table `get_crc_table` returned, the rewrite uses the
instruction.

## The proof

The statement compares the original with the rewrite (never with a functional specification).
The CRC lemmas in `lean/NoCompiler/Crc/` (`crcByte_table`, `crc32x_eq`, `crc32b_eq`) are used inside
the proof, as facts about the instruction and the C table step.

The relational checker cannot run this pair yet: it has no term for the CRC32 instructions and no
facts about table contents. The proof is therefore hand-written, as a cut-point simulation
(`Core.RelSim`): related points at the 8-byte loop head, the tail check, the byte-loop head and the
exit; the related states are equal except x9 and x10; each loop body of the original is matched
with the rewrite's body.

One hypothesis stays: at the region entry (just after `bl get_crc_table` returns), the 256 8-byte
entries at x0 have the standard CRC-32 table in their low 32 bits (`TableOk`). That is an
obligation on the original program (`get_crc_table` builds that table, and nothing overwrites it),
not on the rewrite. `asm/crc32_x_checked.s` removes it by checking the table at run time.

## Performance is modeled, not measured

No AArch64 hardware is used. Speed numbers come from LLVM `llvm-mca` (`-mcpu=neoverse-v2`, the
Graviton4 core; `-mcpu=neoverse-n1` for comparison) and QEMU traces: `profile.py` runs `unzip`
under `qemu-aarch64 -d in_asm,exec,nochain`, counts executed translation blocks per function, and
multiplies each block's steady-state `llvm-mca` cycles by its count. The model leaves out cache
misses, branch mispredictions, the kernel and I/O. Results: [RESULTS.md](RESULTS.md).
