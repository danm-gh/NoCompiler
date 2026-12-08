# Binary analysis toolkit

`nocompiler analyze` inspects binaries: ELF, PE/COFF and Mach-O loaders, x86-64, AArch64, ARM32 and Thumb-2 decoders, a SLEIGH runtime, an IR with lifters, function and CFG recovery, a decompiler to C, a binary differ, and an annotation log that merges in git. It is a development aid: nothing it computes is an input to a proof. The verification commands (`safe`, `equiv`, `typed`, `proof`, `compile`) are in [reference/cli.md](../reference/cli.md); measured accuracy and speed are in the [toolkit results](../../benchmarks/reverse-engineering/toolkit/results.md).

```mermaid
flowchart LR
  F["file"] --> L["loader: sections, symbols, relocations, debug info"]
  L --> D["decoder: instructions"]
  D --> IR["lifter: IR with explicit effects"]
  IR --> R["recovery: functions, CFG, jump tables"]
  R --> C["decompiler: C"]
  R --> DF["differ, signatures, queries"]
  N["annotation log (asserted facts)"] --> C
```

## Principles

- **Wrong and missing are different.** A wrong answer is a bug, and tests assert zero of them. A missing answer is a gap, counted in the results, and the count may only go down.
- **Test against an external oracle.** Decoder against `objdump` / `llvm-objdump`, lifter against a real processor (x86-64 under QEMU), demangler against `c++filt`, debug info against `readelf`, merges against `git merge`, the decompiler against running its own output.
- **Say what is not known.** Every fact carries its evidence and a strength; what cannot be worked out is reported as unknown, not guessed.

| Strength | Meaning |
| --- | --- |
| `asserted` | written by a person or agent in the annotation log |
| `proven` | stated by the file: symbol table, debug info, entry point, unwind record |
| `inferred` | implied by the code: call target, jump table, import thunk |
| `heuristic` | suggested by a pattern: prologue, linear sweep, pointer in data |

## How each stage works

**Loading.** A file becomes an address space with sections, symbols, imports, exports and relocations (ELF, PE/COFF, Mach-O, raw images; DWARF 4 and 5, `.eh_frame`, Go, Rust and Objective-C metadata, PDB). Nothing is executed. Archives and Bun module graphs are listed, never loaded as one program. Counts and sizes read from a file are untrusted: each is clamped to what fits, capped per kind, and added to addresses with checked arithmetic; every loop over variable-length records must advance. A mutation fuzzer over every reader asserts no panic, bounded time and caps respected.

**Decoding.** Bytes become instructions with typed operands, a length and a control-flow kind. Every corpus instruction is compared as text with the disassembler oracle, plus random and strided encoding sweeps. An unallocated encoding decodes to nothing. SLEIGH specifications compiled by Ghidra are decoded at run time ([sla-format.md](sla-format.md)).

**Lifting.** An instruction becomes IR operations with no implicit effects (P-code shaped): flags included, every effect is an explicit output. Snippets run on real hardware and the interpreter must match its registers and memory. An unlifted instruction becomes an explicit, counted `Unimplemented`, never a no-op.

**Recovery.** Evidence first: symbols, unwind tables, call targets and jump tables before prologue scanning (`--no-scan` disables the heuristic layer). A jump table is accepted only when its bound, base, entry width and encoding are established and every target is executable; otherwise the branch stays unresolved and the function is marked incomplete.

**Decompiling.** SSA becomes C that states what the machine does. Unstructurable flow becomes a counted `goto`; operations with no C form are named helpers (`__bits`, `__clobbered`, `__condition`). No type is guessed without evidence. Gates: the output compiles, and pure functions compiled from it agree with the interpreter on every test vector.

**Annotations.** Assertions are identified by content (byte hash, then an instruction-shape fingerprint stable across relinks, then the address), stored one per line sorted by content id, so a git union merge is correct. Only facts people assert are stored, not analysis results. Patches and signatures use the same anchors.

## Install

```bash
curl -fsSL https://nocompiler.dev/install.sh | sh
cargo install --git https://github.com/h5i-dev/NoCompiler nocompiler-cli    # or from source
```

`install.sh` installs the binary and the prebuilt Lean project after checking them against `SHA256SUMS` (options `--no-lean`, `--lean-only`, `--build-lean`, `--no-elan`). Release archives carry a Sigstore signature over `SHA256SUMS`:

```bash
cosign verify-blob --signature SHA256SUMS.sig --certificate SHA256SUMS.pem \
  --certificate-identity-regexp '^https://github.com/h5i-dev/NoCompiler/' \
  --certificate-oidc-issuer https://token.actions.githubusercontent.com SHA256SUMS
```

## Commands

Prefix each with `nocompiler analyze`. A `TARGET` is an address (`0x401000`), a symbol name, or `all` where supported. Most commands accept `--json`. Exit codes: `0` success, `1` nothing found, `2` bad usage, `3` bad input.

```
info FILE                      container, architecture, entry, loader warnings
sections | symbols | imports | exports | strings | stats FILE
funcs FILE [--no-scan]         recovered functions and their evidence
disasm FILE TARGET
xrefs FILE TARGET [--from]
decompile FILE TARGET          pseudo-C
emulate FILE TARGET [ARGS...]  run a function in the IR interpreter
shapes FILE TARGET             offsets touched through each pointer argument
vtables FILE
classes FILE [--members]       C++ hierarchy from RTTI or vtables (Itanium and MSVC)
diff OLD NEW [--all]           functions matched by instruction shape, not address
query FILE 'QUERY'
sig FILE create -o LIB | apply LIB
archive FILE.a [--symbols]     list ar members
bun FILE [--extract PATH]      list or extract a Bun standalone module graph
overlay FILE                   appended data and per-section entropy
repl FILE                      the commands above without FILE, analysis paid once
batch FILE --command C ...     several commands, one JSON document
```

Queries range over `functions`, `strings`, `symbols`, `imports`, `exports`, `sections` and `xrefs` with `= != < <= > >= ~ !~`, `and`, `or`, `not`:

```
nocompiler analyze query prog 'functions where insns > 100 and name ~ "crypt"'
```

| Option | Effect |
| --- | --- |
| `--json` | JSON output (`"schema": "nocompiler/1"`, addresses as hex strings) |
| `--base ADDR`, `--arch NAME` | load a raw image, or rebase a relocatable one |
| `--threads N` | parallelism; output does not depend on it |
| `--budget SECONDS`, `--limit N` | stop early; the output says so (`truncation` in JSON) |

## Annotations and patches

```
nocompiler analyze notes prog name 0x400144 parse_header
nocompiler analyze notes prog type 0x400144 "int parse_header(const uint8_t *p, size_t n)"
nocompiler analyze patch prog record 0x401234 --asm "nop" -o fix.nocompiler-patch
nocompiler analyze patch prog apply fix.nocompiler-patch -o prog.patched
```

Notes go to `prog.nocompiler`; a `type` note changes the next `decompile`. Merge the file with `echo '*.nocompiler merge=union' >> .gitattributes`. Patch edits keep their length, apply all or nothing, conflict when they overlap, and refuse an edit resolved by address alone unless `--allow-address-only` is given.

## Projects

A project records a binary by path and content (a rebuilt binary is reported, a moved one accepted), with its signatures, patches, tasks and findings, for sharing an investigation between people and agents.

```
nocompiler analyze project new prog --name parser
nocompiler analyze project add parser --signatures libc.nocompiler-sig --patch fix.nocompiler-patch
nocompiler analyze project task parser add 'Trace input validation' --owner agent-a --next 'Inspect main'
nocompiler analyze project task parser update T-0001 --revision 1 --input task.json
nocompiler analyze project record parser finding add 'Length check' --evidence function:0x401000
```

Tasks have a state (`planned`, `active` with an owner, `blocked` with a blocker, `review`, `done`), a priority and dependencies that must be acyclic and done before a task is. Each task is one JSON file with its history in `<project>.work/`; commit that directory. An update names the revision it read, so a stale update is refused.
