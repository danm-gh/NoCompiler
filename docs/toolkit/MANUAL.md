# nocompiler

Command reference for the binary analysis toolkit commands of `nocompiler`. The verification
commands (`nocompiler safe`, `equiv`, `verify`, and `compile` for C, C++ and Rust source) are in
[docs/typed/](../typed/) ([frontend.md](../typed/frontend.md) for `compile`;
[skeleton.md](../typed/skeleton.md) for `safe skeleton`, `safe annotate` and `safe verify-text`,
which turn a compiled function into checkable text). Nothing the toolkit computes is an input to
a guarantee.

Use `nocompiler analyze --help` to list the binary toolkit commands.
Existing top-level spellings such as `nocompiler info` continue to work with the
same arguments and output. Examples elsewhere in this manual may use either spelling.

Most analysis commands take `--json` (`nocompiler analyze <command> --help` says which); `completions`,
`project new/add/import` do not. Exit codes: `0` ok; `1` nothing found;
`2` bad usage; `3` bad input.

```
cargo build --release
./target/release/nocompiler analyze info /bin/ls
```

## Installing

### A release binary

No release has been published yet (no tags). `.github/workflows/release.yaml` will make one as a
draft; its macOS and Windows jobs have never run (UNVERIFIED in that file). The two Linux musl
archives are what `scripts/toolkit/build-release.sh` produces locally. A release attaches one
archive per platform, a `SHA256SUMS` file and a signature over it.

```
tar -xzf nocompiler-0.1.0-x86_64-unknown-linux-musl.tar.gz
install -m755 nocompiler-0.1.0-x86_64-unknown-linux-musl/nocompiler /usr/local/bin/
```

Verify first. Checksums cover the archives; the signature (Sigstore keyless, identity = the
release workflow) covers the checksum file:

```
sha256sum -c SHA256SUMS
cosign verify-blob --signature SHA256SUMS.sig --certificate SHA256SUMS.pem \
  --certificate-identity-regexp '^https://github.com/h5i-dev/NoCompiler/' \
  --certificate-oidc-issuer https://token.actions.githubusercontent.com \
  SHA256SUMS
```

| Platform | Archive |
| --- | --- |
| Linux x86-64 | `nocompiler-VERSION-x86_64-unknown-linux-musl.tar.gz` |
| Linux AArch64 | `nocompiler-VERSION-aarch64-unknown-linux-musl.tar.gz` |
| macOS Apple silicon | `nocompiler-VERSION-aarch64-apple-darwin.tar.gz` |
| macOS Intel | `nocompiler-VERSION-x86_64-apple-darwin.tar.gz` |
| Windows x86-64 | `nocompiler-VERSION-x86_64-pc-windows-msvc.zip` |

### What the Linux build guarantees

The Linux archives are static musl binaries: no dynamic loader or glibc version to match, so
one file runs on any Linux of that architecture. `ldd` reports it is not a dynamic executable:

```
$ file nocompiler
nocompiler: ELF 64-bit LSB pie executable, x86-64, static-pie linked, stripped
```

No data file, configuration or cache directory is needed at run time; the `fixtures/` corpus is
only for the test suite.

### From source

```
cargo install --git https://github.com/h5i-dev/NoCompiler nocompiler-cli
cargo install --path crates/nocompiler-cli          # from a checkout
```

Dependencies: `serde`, `serde_json`, `clap`, `memmap2`, `rayon`. No
workspace crate has a build script or links a C library, so cross-compiling only needs a target.

To build the release archives for any target rustup has installed:

```
scripts/toolkit/build-release.sh x86_64-unknown-linux-musl aarch64-unknown-linux-musl
```

Musl targets link with the toolchain's `rust-lld` (no musl gcc, `cross` or container). Archives
and `SHA256SUMS` land in `dist/`. Tarballs are reproducible: entries sorted, ownership and
timestamps zeroed.

### install.sh

```
curl -fsSL https://raw.githubusercontent.com/h5i-dev/NoCompiler/main/install.sh | sh
```

Detects the platform, finds the latest tag, and downloads the binary plus
`nocompiler-lean-<version>-<platform>` (the Lean project with `lake build NoCompiler` already
run). **Each is verified against `SHA256SUMS`; a mismatch is refused.** An existing Lean project
is replaced only after the new one verifies. The binary goes to `~/.local/bin`, the Lean project
to `~/.local/share/nocompiler/<version>/lean`, where the binary looks for it (after
`NOCOMPILER_LEAN_DIR`, `NOCOMPILER_ROOT` and the checkout it was built in). Without Lean on
`PATH` it installs elan, and lake fetches the pinned Lean.

Lean does not re-check a prebuilt `.olean` on import, so proofs against the bundle trust the
release build (the bundle is under the signed `SHA256SUMS`). `--build-lean` builds locally
instead. Intel macOS has no bundle and always builds.

| Option | |
| --- | --- |
| `--no-lean` | the binary only |
| `--lean-only` | the Lean project only, e.g. after `cargo install nocompiler-cli` |
| `--build-lean` | build the Lean project here instead of unpacking the prebuilt one |
| `--no-elan` | do not install elan when Lean is missing |

| Environment | |
| --- | --- |
| `NOCOMPILER_INSTALL_DIR` | somewhere other than `~/.local/bin` |
| `NOCOMPILER_HOME` | somewhere other than `~/.local/share/nocompiler` (the binary reads it too) |
| `NOCOMPILER_VERSION` | a tag other than the latest |
| `NOCOMPILER_BASE_URL` | a mirror, or a staged release that is not published yet |
| `NOCOMPILER_SKIP_CHECKSUM` | install without verifying (warned on stderr) |

There is no Homebrew formula.

## What it will and will not tell you

Every recovered fact carries its evidence and strength:

| Strength | Meaning |
| --- | --- |
| `asserted` | A person or an agent wrote it in the annotation log. |
| `proven` | The file says so: a symbol table, debug information, an entry point, an unwind record. |
| `inferred` | Something in the code implies it: a call target, a jump table, an import thunk. |
| `heuristic` | A pattern suggests it: a prologue, a linear sweep, a pointer in data. |

What cannot be worked out is reported as unknown, not guessed: incomplete functions, unresolved
jump tables, and unmodelled instructions are marked as such.

## Looking at a file

```
nocompiler info FILE           container, architecture, entry, what the loader noticed
nocompiler sections FILE       sections and where they are mapped
nocompiler symbols FILE        symbols the container names
nocompiler imports FILE        what it needs from elsewhere
nocompiler exports FILE        what it offers
nocompiler strings FILE        strings found in the image, by section
nocompiler stats FILE          counts: functions, blocks, instructions, references
```

These need no recovery or disassembly, but loading parses DWARF, so time grows with debug info
(see [benchmarks.md](benchmarks.md)).

## Code

```
nocompiler funcs FILE                     every recovered function and its evidence
nocompiler disasm FILE TARGET              disassemble a function, an address, or `all`
nocompiler xrefs FILE TARGET [--from]     references to an address, or from one
nocompiler decompile FILE TARGET          pseudo-C for a function, or for `all`
nocompiler emulate FILE TARGET [ARGS...]  run a function and report what it did
```

`TARGET` is an address (`0x401000`, `401000`), a symbol name, or `all`.

- `decompile` writes C notation for what the machine does, not the source. Control flow that
  fits no `if`/`while` becomes a labelled `goto`; the count is printed above the function.
  Parameters are named and typed from debug info when present, otherwise recovered from use.
- `emulate` uses the interpreter the lifters are tested against. Memory is a copy of the image,
  a system call stops the run, and a budget bounds it.

## Windows

A PE's `.pdb` is looked for at the linker-recorded path and beside the binary. **A database from
a different build is refused** (with a note): the image's identity is checked first.

```
$ nocompiler funcs prog.exe
0x140001000  ...  proven  program database  compare_points
0x140001020  ...  proven  program database  walk
```

Without it, the same binary yields only its entry point. `nocompiler info` reports `pe.pdb`,
`pe.pdb.key` and `pe.pdb.age` (the symbol-server index).

## C++

```
nocompiler classes prog                # the hierarchy
nocompiler classes prog --members      # and every member function, with its `this`
```

Classes come from type information where present, otherwise from vtables alone; Itanium and
Microsoft layouts are both read. Names from RTTI or mangled symbols are proven; names inferred
from what a function writes are not. Without RTTI:

```
13 class(es) from 13 table(s); 9 named by symbol, 0 only by type information
  (unknown, absent (-fno-rtti): vtables only, no hierarchy)
```

`--members` lifts every member function (tens of seconds on a real C++ library), so it is off by
default.

## Structure and types

```
nocompiler shapes FILE TARGET     what the pointers a function takes point at
nocompiler vtables FILE           virtual tables and the classes they belong to
```

`shapes` reports the offsets touched through each pointer argument and the element size when it
walks an array. It does not name fields or average disagreeing strides.

## Asking questions

```
nocompiler query FILE 'functions where insns > 100 and name ~ "crypt"'
nocompiler query FILE 'strings where length >= 20 and text ~ "/etc/"'
nocompiler query FILE 'xrefs where kind = call and to = 0x401000 limit 20'
```

- Entities: `functions`, `strings`, `symbols`, `imports`, `exports`, `sections`, `xrefs`.
- Operators: `=` `!=` `<` `<=` `>` `>=`, `~` (contains), `!~` (does not contain); combine with
  `and`, `or`, `not` and brackets. Numbers are decimal or hex.
- An unknown field is an error that lists the valid fields.

## Comparing builds

```
nocompiler diff OLD NEW [--all]
```

Functions are matched by instruction-shape fingerprint, not address, so matches survive a
relink. Reports matched, changed, added and removed, with a similarity score.

## Naming a stripped binary

```
nocompiler sig FILE create -o LIBRARY      a signature for every named function
nocompiler sig FILE apply LIBRARY          name what the library recognizes
```

Signatures identify functions by content. Ambiguity names nothing: conflicting signatures for a
hash are dropped, short functions are not identified by shape alone, and import thunks are
excluded. The library is sorted text, so it diffs cleanly.

## An interactive session

```
$ nocompiler repl prog
38 function(s) in prog. `help` lists the commands, `quit` leaves.
0x400144> f
0x400144> seek parse_header
0x400180> dec
0x400180> q 'calls to "memcpy" where arg3 is not bounded'
0x400180> quit
```

Commands are the CLI commands without the file, running the same code. `seek` moves; commands
that take an address default to the current one. Short forms: `d` `dec` `f` `i` `s` `x` `q` `?`.
Analysis is paid once per session: five `funcs` on libcrypto take 1.26s as five invocations and
0.63s in one session.

## Telling it what you know

An assertion changes the analysis: decompile, declare what the engine missed, decompile again.

```
$ nocompiler decompile prog nestedoffset
uint64_t nestedoffset(uint64_t arg0, uint64_t arg1, uint64_t arg2)
{
    return (uint64_t)((uint64_t)(uint32_t)*(uint32_t *)(arg0 +
        ((int64_t)(int32_t)((uint32_t)arg1 + (uint32_t)arg2) << 2) + 12));
}

$ nocompiler notes prog type nestedoffset \
    "int nestedoffset(struct outer { int header; int pad; int array[8]; } *ptr, int a, int b)"

$ nocompiler decompile prog nestedoffset
struct outer { int32_t header; int32_t pad; int32_t array[8]; };

int32_t nestedoffset(struct outer *ptr, int32_t a, int32_t b)
{
    return (int32_t)((uint64_t)(uint32_t)*(uint32_t *)((uint64_t)ptr +
        ((int64_t)(int32_t)((uint32_t)a + (uint32_t)b) << 2) + 12));
}
```

(This binary has no debug information.) A declaration that does not parse is refused. An
assertion outranks recovered facts; disagreements are recorded, e.g. declaring two parameters
where the code reads four argument registers makes `--json` report the other two as conflicts.

`--json` lists every variable with name, type, size, role and storage:

```
$ nocompiler decompile prog nestedoffset --json
  ...
  "asserted": true,
  "variables": [
    { "name": "ptr", "type": "struct outer *", "role": "parameter", "storage": "register+56" },
    { "name": "a",   "type": "int32_t",        "role": "parameter", "storage": "register+48" },
    { "name": "b",   "type": "int32_t",        "role": "parameter", "storage": "register+16" }
  ]
```

## Annotations

```
nocompiler notes FILE name TARGET NAME
nocompiler notes FILE comment TARGET TEXT
nocompiler notes FILE list
nocompiler notes FILE undo
```

Annotations go to a log beside the binary, keyed to a content anchor (not an address) so they
survive a rebuild. The log is sorted text; to merge branches without conflicts add to
`.gitattributes`:

```
*.nocompiler merge=union
```

## Containers that are not one program

An `ar` archive is listed, not loaded (no member is picked silently). GNU and BSD archives, long
names, both symbol index forms, and thin archives are supported.

```
nocompiler archive libfoo.a              # members, sizes and offsets
nocompiler archive libfoo.a --symbols    # and what each one defines
```

A Bun standalone executable (`bun build --compile`) carries a module graph (source and bytecode)
after the native image; it is listed, not disassembled. The reader uses the last
`\n---- Bun! ----\n` marker, the offsets just before it, and either record size Bun has shipped.

```
nocompiler bun prog                      # modules, loaders, sizes
nocompiler bun prog --extract a.js       # that module's bytes on stdout
```

`--extract` takes the stored path, a decimal index, or a unique suffix beginning at a `/`. It
writes only the bytes, so it cannot be combined with `--json`.

```
nocompiler overlay firmware.exe
```

Reports where the headers stop describing the file, what is appended past that point, and each
section's entropy with a peak per 4 KB window (exposing packed regions). Findings carry a
strength, never a verdict; a packer is named only when a section carries its own signature.

## Patching

Edits are anchored to surrounding code and carry the bytes they expect, so a patch for one build
lands on the right instruction in the next and reports how it found it.

```
nocompiler patch prog record 0x401234 --asm "nop" --note "skip the check" -o fix.nocompiler-patch
nocompiler patch prog record 0x401234 --bytes 90909090 -o fix.nocompiler-patch
nocompiler patch prog record 0x401234 --asm "mov eax, 1" --pad-to 8 -o fix.nocompiler-patch
nocompiler patch prog preview fix.nocompiler-patch     # where it lands, what it overwrites
nocompiler patch prog apply   fix.nocompiler-patch -o prog.patched
nocompiler patch prog.patched revert fix.nocompiler-patch -o prog
nocompiler patch prog merge a.nocompiler-patch b.nocompiler-patch -o both.nocompiler-patch
```

- `--asm` assembles at the target address and accepts what `nocompiler disasm` prints.
- `--pad-to` fills the remainder with no-ops.
- A set applies all-or-nothing. Overlapping edits are a conflict. An edit is always the same
  length as what it replaces.
- `apply` refuses when an edit resolved by address alone; `--allow-address-only` overrides.
  `revert` does not refuse (the patched bytes no longer match the anchor by design).

## Saving a session

```
nocompiler project new prog -o prog.nocompiler-proj --set scan_gaps=true
nocompiler project add prog.nocompiler-proj --signatures libc.nocompiler-sig --patch fix.nocompiler-patch
nocompiler project verify prog.nocompiler-proj
nocompiler project show prog.nocompiler-proj
```

A project names its binary by content and path: a rebuilt binary is reported, a moved one is
still accepted.

## Project workspaces and tasks

```bash
nocompiler project new prog --name investigation     # global project, absolute references
nocompiler project list --json
nocompiler project import prog.nocompiler-proj --name imported
nocompiler project task investigation list --json
nocompiler project task prog.nocompiler-proj add "Trace parser" --owner agent-a --next "Inspect main"
nocompiler project task prog.nocompiler-proj list --json
nocompiler project task prog.nocompiler-proj update T-0001 --revision 1 --input task.json
```

Project tasks track revisions, owners, blockers, prerequisites, next actions and evidence. Global
projects live under `NOCOMPILER_PROJECT_HOME`, `$XDG_DATA_HOME/nocompiler/projects`, or
`~/.local/share/nocompiler/projects`. See [project workspace guide](projects.md) for the
content format and project options.

## Driving it from a program

`--json` documents name their schema (`"schema": "nocompiler/1"`); addresses are hex strings so
nothing is lost to a float.

## Shell integration

```
nocompiler completions bash > /etc/bash_completion.d/nocompiler
nocompiler completions zsh  > ~/.zsh/completions/_nocompiler
nocompiler completions fish > ~/.config/fish/completions/nocompiler.fish
nocompiler manpage          > /usr/local/share/man/man1/nocompiler.1
```

Both are generated from the command tree.

## Batch commands

`nocompiler analyze batch FILE --command info --command 'sig create'` emits one
`nocompiler/1` JSON document. Use repeated `--command` flags, a `--script` file with
one command per line, or both. Use `--script -` for standard input. Omit the binary
path from every entry. Single and double quotes keep arguments together.

Batch supports the subcommands listed by `nocompiler analyze --help`, including nested
commands like `sig create`, `sig apply LIBRARY`, `notes list`, and `patch show SET`.
The exceptions are `batch`, `repl`, and `bun --extract`, which writes raw bytes.
Commands that normally write files still do so. Load, analysis, and budget options
on the batch are defaults that individual entries can override where applicable.

Each entry opens the binary and runs its normal command independently. Container-only
commands skip analysis, and entries that need analysis each run it with their own
options. Use `analyze repl` for an interactive session that reuses one analysis.

Each result contains the original `command`, its numeric `status`, and its `output`.
Structured output is embedded as JSON, text such as a signature library is a JSON
string, and an empty result is `null`. Errors are reported per entry, later entries
continue, and the batch exits with the highest entry status.

## Common options

| Option | Effect |
| --- | --- |
| `--json` | Print the same information as JSON. |
| `--base ADDR` | Load a raw image, or rebase a relocatable one, at an address. |
| `--arch NAME` | The architecture of a raw image, which has no header to say. |
| `--threads N` | How much of the analysis to run in parallel. The output does not depend on this. |
| `--color WHEN` | `auto` (a terminal only), `always`, or `never`. `NO_COLOR` is honoured. |
| `--no-pager` | Do not page, even when a terminal is reading. `PAGER` and `NOCOMPILER_PAGER` choose the pager. |
| `--budget SECONDS` | Nonnegative time budget for disassembly or decompilation, checked after analysis and between functions or chunks. |
| `--limit N` | Stop after this many items and report what was finished. |
| `--progress` | Show a counter on stderr. Silent when stderr is not a terminal. |

Disassembly checks the time before each function. Decompilation checks between
chunks, so a chunk already started can run past the time budget. Binary loading,
analysis, and final JSON serialization are outside this limit. Text listings report
actual truncation on stderr. JSON listings keep the same `schema`, `count`, and
`items` fields and add a `truncation` object with `reason`, `done`, and `total`
only when a function was skipped.

```
$ nocompiler decompile libstdc++.so.6 all --budget 3 > partial.c
nocompiler: out of time after 3.5s and 1024 of 5609 function(s); 4585 not done.
Raise --budget or --limit, or narrow the target.
```

Terminal width and paging do not shorten piped listings. Explicit budgets and limits
still apply when piping or redirecting output.

## The roadmap

[ROADMAP-toolkit.md](ROADMAP-toolkit.md) is the toolkit's milestone record (a plan); what exists
is what `nocompiler --help` lists.
