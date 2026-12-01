# Resource limits and the one unsafe block

`crates/nocompiler-core/src/error.rs`, and the exceptions listed at the end.

Two M12 items are policies rather than code: what to do with a count read from an untrusted file, and
where `unsafe` is used. They are written down so an exception has to be argued, not just added.

## The rule for a count read from a file

**No count taken from input is used to allocate, size a loop, or bound a walk until it has been checked
against what fits in the file.**

A header claiming 4,000,000,000 relocations is a 64-byte file with a large number in it. Three loops
written without this rule, in one session, took the test suite from three seconds to not finishing: a
DWARF unit walk that could fail to advance, an unbounded abbreviation table, and a relocation count of
`sh.size / 24` where `sh.size` was 7x10^17.

In order:

1. **Bound by the file.** Take the smaller of the declared count and how many entries fit in what remains
   of the section. A declared count above that is a warning on the object, not an error.
2. **Bound by the cap.** `Caps` has a ceiling per kind (below). Exceeding one is a warning, and the walk
   stops there.
3. **Check the cursor advanced.** Every loop over variable-length records asserts progress; a
   zero-length record is otherwise a hang.
4. **Read through the reader.** `Reader` returns a typed error for a read past the end. Direct slice
   indexing let a five-byte file starting with the ELF magic panic (found by the mutation fuzzer on its
   first run).

Nothing allocates from a count before step 1; `Vec::with_capacity` on a number from a file is the
specific mistake this rule prevents.

## The caps

Defaults in `Caps::default()`, deliberately generous: a legitimate binary should never meet one.

| cap | default | what it bounds |
| --- | --- | --- |
| `sections` | 65,536 | sections or segments in one container |
| `symbols` | 16,777,216 | symbols in one table |
| `relocations` | 16,777,216 | relocations in one table |
| `string_len` | 65,536 | bytes in one string before it is called unterminated |
| `function_insns` | 1,048,576 | instructions in one function before analysis gives up |
| `function_blocks` | 262,144 | basic blocks in one function |
| `jump_table_entries` | 65,536 | entries in one recovered jump table |

Every cap is a field a caller can lower; a tool triaging untrusted samples should. `function_insns` and
`function_blocks` are not about hostile input: they bound real but pathological functions (usually
machine-generated dispatch), and hitting them marks the function incomplete rather than dropping it.

## How the rule is checked

Every loader has a time-bounded mutation-fuzzing test in the ordinary test suite, seeded from the real
corpus: hundreds of truncations and thousands of targeted corruptions per format, each of which must
return in bounded time with a self-consistent object or a clean error. Corruptions are runs of `0xff`
and runs of ASCII `9`, because uniformly random bytes rarely produce a large count.

### The gate over all of it

M12 asks for one gate over the whole untrusted surface: `crates/nocompiler-ir/tests/nopanic_gate.rs`. It
lives in `nocompiler-ir` because that is the only crate whose dev-dependencies reach both
`nocompiler-format` and `nocompiler-arch`.

`drive_every_entry_point` calls every path that takes someone else's bytes: `load` for each container,
the archive reader including `load_member`, raw mode, the overlay pass, DWARF through the loaded object,
PDB from raw bytes and again with a section table, the Swift reader, the Go `pclntab` reader, the
Objective-C class reader, the Rust panic site scan, then `nocompiler_arch::decode` over every executable
section the object claims. A new reader not added there is a visible omission.

The budget is **12 seconds** across four phases, small enough to run on every `cargo test`. A measured run
over 13 seed containers reaches roughly 30,000 poison-run cases, 20,000 random mutations, 2,300
truncations and 1.1 million decoder cases in under 8 seconds of wall time.

It asserts: no panic, bounded time per case, and a self-consistent object:

- Counts under their caps, and strings under `string_len`.
- Every byte a memory segment holds traces back to a byte in the file (anything else is fabricated).
- Deliberately **not** checked: that a `Section`'s declared `file_offset` and `file_size` fit the file.
  A section record reports what the container said, which is how a caller sees a truncated file. What
  must hold is that nothing was *read* from outside the file.

It found three loader-arithmetic defects on its first run, all fixed. Tests at the bottom of
crates/nocompiler-ir/tests/nopanic_gate.rs keep a minimal reproduction of each and assert the fixed
behaviour (each test's comment says what it used to do):

1. A Mach-O section running off the end of the file was reported at its declared size with no warning:
   the section-body read's failure became `.unwrap_or_default()`, where the ELF loader pushes a warning.
   A 224-byte file reported two sections of 246 GB and an empty `warnings`.
2. The Mach-O relocatable layout wrapped the address space: `next_free = a + size` with `size` from the
   file, so three sections of `0x9393939393939393` bytes put the third below the first. Silent wrong
   answer in release; panic with overflow checks on (the dev profile CI builds).
3. `Object::symbol_at` added a file-chosen `st_size` to a symbol address unchecked, as did
   `nocompiler-api/src/vtables.rs`. One `0xff` run over a fixture's symbol table produced a symbol at
   `0xffff_ffff_0010_08c8` with size `0xffff_ffff`; same overflow, same profile split.

All three are rule 1 applied to an address instead of a count: a number from the file added to another
without checking the sum exists.

## `unsafe`

Every crate is `#![forbid(unsafe_code)]` except three. `nocompiler` and `nocompiler-sleigh` have no such
attribute (and no `unsafe` code: a search of their sources finds none); `nocompiler-cli` is
`#![deny(unsafe_code)]` so that one audited call can opt in. There is exactly one:

```rust
#[allow(unsafe_code)]
fn map_file(file: &std::fs::File) -> std::io::Result<memmap2::Mmap> {
    unsafe { memmap2::Mmap::map(file) }
}
```

- **Why:** `info` on a 500 MB binary should be instant. Reading into a `Vec` costs 500 MB and a copy;
  mapping costs only the pages touched.
- **What makes it unsafe:** the OS does not promise the bytes won't change. Another process can truncate
  the file, and touching a page past the new end raises SIGBUS.
- **Why acceptable:** nothing here writes to the mapping, and it lives for one command. A racing
  truncation gives a corrupted read, which every loader already handles as hostile input. The residual
  risk is a SIGBUS crash, not a wrong answer.
- **What would remove it:** reading the file instead. Right for a caller that must never crash, wrong for
  the common case, so the binary maps and a library consumer can pass its own bytes.
