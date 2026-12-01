# Loading

`crates/nocompiler-format`

## What it is for

A file becomes an address space with sections, symbols, imports, exports, relocations and whatever the
container said about itself. The loader is the only place that knows what a file format is.

## The decision that shaped it

**Every count in a file is attacker-controlled**: 4,000,000,000 relocations, a DWARF abbreviation table of
2^61 entries, an archive member longer than the file. No count is used to allocate or bound a loop before
it is checked against what fits in the file; every walk checks its cursor advanced; exceeding a `Caps`
ceiling is a warning on the object, not a panic or silent truncation. The rule, the caps and the history
behind them are in [limits.md](limits.md).

## What it does

- ELF, PE and Mach-O, plus raw images when the caller gives the architecture and base address.
- Relocations applied to code in relocatable objects. Without them a `.o` is unanalyzable: an
  unrelocated `bl` encodes an offset of zero.
- DWARF 4 and 5, including the parts that only work in a `.o` after relocation. `.debug_addr` and
  `.debug_str_offsets` need it; otherwise every clang DWARF 5 function resolves to address zero and every
  name to the producer string.
- `.eh_frame`, which survives stripping and carries function boundaries.
- Language runtime metadata: Go's `pclntab`, Rust's symbol conventions, Objective-C class and method
  lists.
- `ar` archives, listed rather than loaded (below).
- Bun standalone module graphs, listed the same way: the bytes are source and bytecode, read from the
  layout Bun publishes, not mapped as code.
- Overlays and entropy, measured rather than judged.

## What it deliberately does not do

**It does not pick a member of an archive.** An archive has no architecture, entry point or memory map,
so making it an `Object` means choosing a member for the caller. `archive::open` is separate, and `load`
refuses an archive with a message saying what to do instead.

**It does not load a Bun standalone graph as code.** `bun::open` lists the modules and, on request,
returns one module's bytes. It does not decode the bytecode cache or make the graph an `Object`.

**It does not render a verdict about packing.** `overlay::analyze` reports facts: a section is writable
and executable, its file bytes are far fewer than the memory it claims, a 4 KB window has entropy 7.9. A
product is named only where a section carries that product's own signature, and the finding says so.

**It does not run anything.** No emulated unpacking, no loader stubs.

## How it is measured

`objdump`, `readelf` and `llvm-readobj` for what the containers say. For robustness, hundreds of
truncations and thousands of targeted corruptions of real files per format, each returning in bounded
time with a self-consistent object or a clean error, never a panic.

The overlay pass has a false-positive gate: fourteen ordinary binaries (seven linked, seven relocatable;
Go, Rust, C and C++) must produce no overlay and no finding at `Inferred` or above. Passing it forced
`described_end` to account for the program and section header tables, the COFF symbol and string tables,
PE's `SizeOfHeaders` and its certificate directory (a file offset, not an RVA), and the Mach-O linkedit
commands.
