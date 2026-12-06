# ELF image layer (ISA-free)

`lean/NoCompiler/Deployment/Image.lean` reads what an ELF file says about the bytes of a program,
for binding a proof about code to the bytes of a file (guarantee level L2). It is the first layer
of P1-B (plan v4): the code-image binding through each ISA's fetch and decode builds on it, and
`nocompiler equiv prove` on linked ELF files states its theorem over it.

## What it accepts

| | |
|---|---|
| Class, data | ELF32 and ELF64, little-endian |
| Type | `ET_EXEC`; `ET_DYN` (PIE or dynamically linked) for byte binding only |
| Rejected types | `ET_REL`, `ET_CORE`, anything else |
| `PT_LOAD` | in the file; `p_filesz ≤ p_memsz`; nonempty; inside the 2^32 / 2^64 address space; flags < 8; pairwise disjoint in memory |
| Metadata headers | `PT_DYNAMIC`, `PT_INTERP` (at most one), `PT_NOTE`, `PT_PHDR`, `PT_TLS`, `PT_GNU_EH_FRAME`, `PT_GNU_STACK`, `PT_GNU_RELRO`, `PT_GNU_PROPERTY`, processor-specific 0x70000000–0x70000003; each must lie in the file |
| Other header types | rejected |
| Entry | inside the file bytes of an executable load (no alignment: the ISA binding checks it, and reads the Thumb bit) |

`Image.byte a` is the byte at link-time virtual address `a`: the file byte at
`p_offset + (a − p_vaddr)` in the load that contains `a`, zero past `p_filesz`, `none` outside
every load. `Image.readable/writable/executable a` are that load's flags.

## What it does not model

No loader semantics: no page rounding (the Linux model in `Deployment.ELF` / `Deployment.Linux`
does that for L4), no relocation, no dynamic linking. `PT_INTERP` and `PT_DYNAMIC` are recorded
(`Image.interp`, `Image.dynamic`), not interpreted. For an `ET_DYN` image the run-time address of
`a` is `base + a` for the load base the loader picks; relocations may change bytes at run time. An
L2 theorem over an `ET_DYN` image therefore states its run-time relocation assumption (statement
audit category `l2-relocation`) or proves it from the relocation entries.

## Theorems (`parse bytes = some img` ⇒ …)

| Theorem | |
|---|---|
| `parse_eq`, `parse_bytes` | `img` is the decoding of `bytes`, and `img.bytes = bytes` |
| `parse_type` | `e_type` is `ET_EXEC` or `ET_DYN` |
| `parse_disjoint` | loads pairwise disjoint in memory |
| `parse_load_inBytes` | every load's file bytes lie in the file |
| `parse_entry` | the entry is in the file bytes of an executable load |
| `parse_segmentAt` | the segment found for an address is the load that contains it |
| `parse_byte_file` | **byte binding**: a byte in a load's file part is the file byte at its offset |
| `parse_byte_zero` | past `p_filesz` the bytes are zero |
| `parse_perm` | permissions are the containing load's flags |

Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

Tests: `lean/RelTests/ElfImage.lean` (kernel `decide`) on `deployment-fixtures/`: RV64 and AArch64
`ET_EXEC` (agreeing with `parseElfWith` on entry and code bytes), an AArch64 PIE linked with
`--dynamic-linker` (`ET_DYN` + `PT_INTERP` + `PT_DYNAMIC`), a Thumb-2 ELF32, and rejections:
`ET_REL` (`aarch64-sum.rel`, the object the PIE is linked from), `ET_CORE`, big-endian, an
unknown header type, an entry outside executable bytes, a load past the end of the file.
Fixtures: `deployment-fixtures/build-image.sh` (hashes in `SHA256SUMS`).

## Code-image binding (`Deployment/CodeBytes.lean`, `Bind*.lean`)

Each ISA's code image becomes bytes at a link-time base `L` (`CodeBytes`). Two sources put them in
memory at run-time address `lb + L + i` (`InMem cb lb m`):

- an ELF image: `bindCheck img cb` (each byte executable in `img`, equal to `img.byte`) and the
  loader assumption `Holds img lb m` (the image's executable bytes are in `m` at load base `lb`;
  `lb = 0` for `ET_EXEC`, the chosen base for `ET_DYN`, where `Holds` is the L2 relocation
  assumption); `bindCheck_sound`;
- the Linux loader model (`ET_EXEC`, `lb = 0`): `linuxCheck elf cb`; `linuxCheck_inMem` for every
  input and layout (`BindLinux.lean`). This is `codeCheck` for any instruction width.

From `InMem`, one lemma per ISA concludes its `Loaded` predicate:

| ISA | bytes | alignment | lemma | via an ELF image |
|---|---|---|---|---|
| RV64 | 32-bit words | 4 | `rvBytes_loaded` → `Code.Loaded` | `rvBind_loaded` |
| AArch64 | 32-bit words, executable (`ExecMem`, `HoldsExec`) | 4 | `a64Bytes_loaded` → `Code.LoadedA` | `a64Bind_loaded` |
| Thumb-2 (32-bit addresses) | halfwords; a 32-bit instruction is two | 2 (Thumb bit is not an address bit) | `thumbBytes_loaded` → `Code.Loaded` | `thumbBind_loaded` |
| RV64C | bytes | 2 | `rvcBytes_loaded` | `rvcBind_loaded` |

Under the Linux model: `rvLinux_loaded`, `a64Linux_loaded`.

Proof transport between a slice of a code image and the whole image (`Deployment/Slice.lean`,
from the archived `Rel/ElfSlice.lean`): `Code.fetch_eq_of_binds`, `Rel.Run.ofBinds`,
`Rel.PartialEquiv.ofBinds` and the AArch64 counterparts: equivalence of two slices is equivalence
of any two images that hold them.

Tests: `lean/RelTests/CodeBinding.lean` (kernel `decide`): RV64/AArch64 `ET_EXEC` fixtures (image
and Linux model), the AArch64 PIE at load bases 0 and `0x5555_5555_0000`, the Thumb ELF32, RV64C,
a one-word slice; rejections: a changed word, the other binary's code, the code one unit higher,
a misaligned RV64 base, a load base that breaks AArch64 alignment, an odd Thumb base, swapped
halfwords of a 32-bit Thumb instruction, a halfword past the executable segment.

## `nocompiler equiv prove` on linked ELF files (function scope, bound to the files)

```
nocompiler equiv prove LEFT.elf RIGHT.elf --function FUNCTION [--keep DIR]
nocompiler equiv prove LEFT.elf RIGHT.elf --function FUNCTION=0xSTART:0xEND        # stripped right file        # stripped files
```

When both sides are RV64 or AArch64 ELF files (`crates/nocompiler-rel/src/deploy.rs`), the
relational proof (`nocompiler-rel prove --prove --kernel`) is run on the files' `.text` with the
function or region as the domain. The module it emits then gets a level-2 section, checked by the
kernel in `DIR/Deployed.lean`:

- the files' bytes, embedded (`elf_file`, `Deployment/L2.lean`);
- `parse` of each file, and `rvBind` of `.text` to the parsed image (`decide +kernel`);
- `RelCheck.deployed_equiv` (`mL mR` memories; hypotheses `hL hR : Holds img 0 m`, and on
  AArch64 also `xL xR : HoldsExec img 0 m`; all in category `l2-relocation`). It concludes:
  - both files parse;
  - each code image is `Loaded` (`LoadedA`) in its memory;
  - `PartialEquiv` of the two code images.
- for `ET_EXEC` files the Linux model accepts: `RelCheck.linux_loaded{L,R}`. This is the same
  binding in `Linux.memory` / `LinuxA64.memory`, with no hypothesis (the relocation assumption is
  proved).

For `ET_DYN` (PIE, dynamically linked), `Holds img 0` stays a hypothesis. It says that the
executable bytes are at their link-time addresses, unchanged by relocation. A load base other
than 0 is not covered, because the code image and the proof use absolute addresses.

The JSON verdict has:

- `status`: `proved`, `not-established` or `invalid-input`, with `scope: function`, `route: elf-binding`;
- `theorem`, `hypotheses`, `axioms`;
- `images`: path, SHA-256, type, `.text` address;
- `linux_model`;
- `level1`: the `prove` verdict.

Limitations:

- The level-1 theorem is `PartialEquiv` with no typed contract, because a file carries no
  signatures. Pairs whose equivalence needs a precondition are rejected.
- `.text` must be whole aligned 32-bit words. Thumb-2 and RV64C files are bound in Lean
  (`thumbBind_loaded`, `rvcBind_loaded`), but `equiv prove` does not take them yet.

Examples: `examples/deploy/build.sh` builds the pairs and `examples/deploy/check.sh` checks them.
The pairs are RV64 `ET_EXEC` (`add3`) and dynamically linked AArch64 PIEs (`sum`, by symbol and by
region of a stripped file). The negatives are a pair that is not equivalent, and the module of one
pair checked against another file, which fails at `boundL`.

### In place (`--in-place`)

```
nocompiler equiv prove ORIG.elf NEW.elf --function FUNCTION --in-place
```

Both files must be `ET_EXEC` (Linux loader model), with the two functions at the same address. The
region is `[start, max(end_L, end_R))`. The module also proves `RelCheck.in_place`
(`Deployment/InPlace.lean`): outside the region the two files deliver the same bytes and page
permissions (`Elf.byte`, `readable`, `writable`, `executable` for every address), and the same entry
and program header table.

The check, `Elf.sameOutside`, is a Boolean decided by the kernel. It compares the page rules, the
`PT_LOAD` segments, the entry, the program headers and the file size. It then makes one pass over the
file bytes behind each segment's mapped pages, so every byte the loader maps is covered, including the
file bytes that share a page with a segment, such as the symbol table. `Elf.sameOutside_sound` turns it
into the statement for every address.

A change anywhere outside the slot is rejected: data, other code, the entry, a segment, or a symbol
size. The verdict is `not-established` with the reason "not in place". The JSON verdict has an
`in_place` object that gives the region.

With coupled handoffs (`Deployment/Coupled.lean`) and the same auxiliary vector,
`Linux.coupled_inplace` says the two initial RV64 states differ at most in the bytes of the region.
`Linux.coupled_inplace_a64` says the same for AArch64: the initial states are equal except memory,
and the memories have the same bytes and permissions outside the region. `--in-place` works the same
way on AArch64 `ET_EXEC` (`a64-inplace_*.elf`).

Not claimed: that code outside the region does not read the region (`elf-load-from-changed-code`).
That is a whole-program fact (P1-A).

Fixtures: `examples/deploy/inplace_*.s`. add3 sits in a 16-byte slot whose symbol covers the whole
slot in every version. `check.sh` runs the in-place pair and the three rejected variants. Lean tests:
`RelTests.InPlace` and `RelTests.VerifyInPlace`, the checked-in instance for the statement audit.
