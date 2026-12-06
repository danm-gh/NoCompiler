# ELF image layer (ISA-free)

`lean/NoCompiler/Deployment/Image.lean` reads what an ELF file says about the bytes of a program,
for binding a proof about code to the bytes of a file (guarantee level L2). It is the first layer
of P1-B (plan v4): the code-image binding through each ISA's fetch and decode builds on it, and
`nocompiler verify` at L2 states its theorem over it.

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
