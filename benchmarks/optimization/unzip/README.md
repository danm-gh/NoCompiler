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
(`Core.RelSim`), over the words of the two linked ELFs (`lean_code.py` reads them).

**Statement** (`Unzip/Equiv.lean`, standard axioms only): `crc32_region_equiv` is
`Core.PartialEquiv` between the original's region (`0x21cb30`, just after `bl get_crc_table`,
to its `ret`, 62 words) and the rewrite's (the same entry to its `ret`, 18 words), every access
allowed. Started in the same state, any finished run of each ends at the same pc (the caller's),
with the same status, `w0`, callee-saved registers, sp and memory. `crc32_region_refines` adds
`Core.CondTotalRefine`: if the original's region terminates, so does the rewrite's, with a
matching result.

Five pairs of cut points: entry, 8-byte loop head, tail test, byte-loop head, done. The related
states are equal except the pc, x9 and x10, and the flags agree because both sides compare equal
x19. Each segment is walked one instruction at a time on the left run and built on the right
(`Unzip/Seg.lean`). The table steps of the original become `crcByte` (`byte_step`, from
`TableOk` and `crcByte_table`), and `crc32x`/`crc32b` become `crcBytes`/`crcByte`.

| hypothesis (`Pre`) | class |
| --- | --- |
| pc = `0x21cb30`, running | the region entry |
| `TableOk`: the 256 8-byte entries at x0 have the CRC-32 table in their low 32 bits | obligation on the original program (`get_crc_table` returns zlib's table; nothing writes it) |
| `RetOk`: the return address saved at `sp + 8` is outside both regions | calling convention (the caller's code); the prologue saved x30 there |

The rewrite does not read the table. `asm/crc32_x_checked.s` would remove `TableOk` by checking
the table at run time (not patchable in place).

Files in `lean/` (library `UnzipProof`, not a default target):

| file | what |
| --- | --- |
| `Unzip/Code.lean` | the crc32 words of both ELFs (`lean_code.py ORIG PATCHED OUT`) |
| `Unzip/Fetch.lean`, `Unzip/Stepper.lean` | generated (`gen/fetch.py`, `gen/stepper.py` from `gen/decoded.txt`, itself from `gen/Decode.lean`): the instruction at each pc (by `rfl`) and what one step does there |
| `Unzip/Steps.lean` | one-step lemmas for each instruction form (fault branches explicit) |
| `Unzip/Seg.lean`, `Unzip/Norm.lean` | walking a segment; a normal form for the states |
| `Unzip/Glue.lean` | `TableOk`, `byte_step`, a doubleword load as eight bytes |
| `Unzip/Equiv.lean` | the relation, the five segments, `RelSim`, determinism of the rewrite, the theorems |

| `Unzip/ElfRead.lean`, `Unzip/Elf.lean` | the two linked files read by the kernel: both parse (`Image.parse`), hold `codeL`/`codeR` at `0x21cb0c` (`Image.rvBind`, hence `Code.LoadedA`), and differ only in crc32's 292 bytes; `crc32_elf` |

**In the linked files** (`Unzip/Elf.lean`, `crc32_elf`): both ELF files parse and hold, at `0x21cb0c`, the two
crc32s the region theorem is about. They are byte-identical except crc32's bytes (file offset `0xcb0c`, 292
bytes). The patched region refines the original's in the form `Core.RegionRefines` takes in a replacement.
`def_binary` cannot do this binding for a 178 KB file within 8 GB: the kernel computes the length of the whole
flattened file at every byte access. `ElfRead.lean` restates `decode`/`valid`/`bindCheck` over a byte reader,
equal to upstream's by `rfl`, so the reads go through the tree.

Build: `cd lean && lake build Unzip.Equiv` (a few seconds once `NoCompiler` is built; under 1 GB). `Unzip.Elf`
first needs the two files: `lean/elf.sh` copies them from the build (`build.sh`, `patch.py`) into `lean/elf/`
(not committed). It takes about 20 s and under 4 GB. The proofs fail on other files; the ones used have
sha256 `d93ee0b6…cfb490` (original) and `993f83a9…71b340` (patched).

## Performance is modeled, not measured

No AArch64 hardware is used. Speed numbers come from LLVM `llvm-mca` (`-mcpu=neoverse-v2`, the
Graviton4 core; `-mcpu=neoverse-n1` for comparison) and QEMU traces: `profile.py` runs `unzip`
under `qemu-aarch64 -d in_asm,exec,nochain`, counts executed translation blocks per function, and
multiplies each block's steady-state `llvm-mca` cycles by its count. The model leaves out cache
misses, branch mispredictions, the kernel and I/O. Results: [RESULTS.md](RESULTS.md).
