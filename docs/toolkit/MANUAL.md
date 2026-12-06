# nocompiler toolkit manual

Command reference for the binary analysis commands. The verification commands (`safe`, `equiv`,
`typed`, `proof`, `compile`) are documented in [docs/reference/cli.md](../reference/cli.md).

Use `nocompiler analyze` to inspect a binary, recover functions, and read their code.
`nocompiler analyze --help` lists the commands. Most accept `--json`.

```bash
nocompiler analyze info /bin/ls
nocompiler analyze funcs /bin/ls --json
nocompiler analyze disasm /bin/ls 0x4000
nocompiler analyze decompile /bin/ls 0x4000
```

Use an address or symbol reported by `analyze funcs` in place of `0x4000`.
Exit codes are
`0` for success, `1` when nothing was found, `2` for bad usage, and `3` for bad input.

## Installing

```bash
curl -fsSL https://nocompiler.dev/install.sh | sh
cargo install --git https://github.com/h5i-dev/NoCompiler nocompiler-cli    # or from source
```

`install.sh` downloads the binary and the prebuilt Lean project, verifies both against `SHA256SUMS`,
and installs to `~/.local/bin` and `~/.local/share/nocompiler/<version>/lean`. It installs elan if
Lean is missing.

| Option | |
| --- | --- |
| `--no-lean` | binary only |
| `--lean-only` | Lean project only |
| `--build-lean` | build the Lean project locally instead of unpacking it |
| `--no-elan` | do not install elan |

Environment: `NOCOMPILER_INSTALL_DIR`, `NOCOMPILER_HOME`, `NOCOMPILER_VERSION`,
`NOCOMPILER_BASE_URL`, `NOCOMPILER_SKIP_CHECKSUM`.

Release archives (Linux musl static, macOS, Windows) come with `SHA256SUMS` and a Sigstore
signature over it:

```bash
sha256sum -c SHA256SUMS
cosign verify-blob --signature SHA256SUMS.sig --certificate SHA256SUMS.pem \
  --certificate-identity-regexp '^https://github.com/h5i-dev/NoCompiler/' \
  --certificate-oidc-issuer https://token.actions.githubusercontent.com SHA256SUMS
```

`scripts/toolkit/build-release.sh TARGET...` builds the same archives locally into `dist/`.

## Evidence strength

Every recovered fact carries its evidence and one of these strengths. What cannot be worked out
is reported as unknown, not guessed.

| Strength | Meaning |
| --- | --- |
| `asserted` | written by a person or agent in the annotation log |
| `proven` | stated by the file: symbol table, debug info, entry point, unwind record |
| `inferred` | implied by the code: call target, jump table, import thunk |
| `heuristic` | suggested by a pattern: prologue, linear sweep, pointer in data |

## Analysis commands

Prefix each command below with `nocompiler analyze`. A `TARGET` is an address
(`0x401000`), a symbol name, or `all` where supported.

```
info FILE                      container, architecture, entry, loader warnings
sections | symbols | imports | exports | strings | stats FILE
funcs FILE [--no-scan]         recovered functions and their evidence
disasm FILE TARGET
xrefs FILE TARGET [--from]
decompile FILE TARGET          pseudo-C; unstructurable flow becomes a counted goto
emulate FILE TARGET [ARGS...]  run a function in the IR interpreter
shapes FILE TARGET             offsets touched through each pointer argument
vtables FILE
classes FILE [--members]       C++ hierarchy from RTTI or vtables (Itanium and MSVC)
diff OLD NEW [--all]           functions matched by instruction shape, not address
query FILE 'QUERY'
sig FILE create -o LIB | apply LIB
archive FILE.a [--symbols]     list ar members (none is loaded)
bun FILE [--extract PATH]      list or extract a Bun standalone module graph
overlay FILE                   appended data and per-section entropy
repl FILE                      the commands above without FILE, analysis paid once
batch FILE --command C ...     several commands, one JSON document
```

Shell completions and the manual page are top-level commands.

```bash
nocompiler completions bash
nocompiler manpage
```

- `decompile` writes C notation for what the machine does. Operations with no C equivalent appear
  as named helpers (`__bits`, `__clobbered`, `__condition`) and are counted.
- A PE's `.pdb` is found at the recorded path or beside the binary; a `.pdb` from another build is
  refused.
- `sig` names nothing when ambiguous: conflicting hashes are dropped and short functions are not
  matched by shape alone.

### Queries

```
nocompiler analyze query prog 'functions where insns > 100 and name ~ "crypt"'
nocompiler analyze query prog 'xrefs where kind = call and to = 0x401000 limit 20'
```

Entities: `functions`, `strings`, `symbols`, `imports`, `exports`, `sections`, `xrefs`. Operators:
`=` `!=` `<` `<=` `>` `>=` `~` (contains) `!~`, combined with `and`, `or`, `not` and brackets. An
unknown field is an error listing the valid ones.

### Batch

```bash
nocompiler analyze batch /bin/ls --command info --command funcs
```

`batch` takes repeated `--command`, a `--script FILE` (one command per line, `-` for stdin), or both,
each without the binary path. Every entry runs independently; the output lists each `command`,
`status` and `output`, and the batch exits with the highest status. `batch`, `repl` and
`bun --extract` cannot be batched.

## Annotations

```
nocompiler analyze notes prog name 0x400144 parse_header
nocompiler analyze notes prog comment 0x400144 "length is little endian"
nocompiler analyze notes prog type 0x400144 "int parse_header(const uint8_t *p, size_t n)"
nocompiler analyze notes prog list
```

Notes go to `prog.nocompiler`, one assertion per line, keyed by a content anchor (instruction-shape
fingerprint, byte hash, then address) so they survive a rebuild. A `type` note changes the next
`decompile`: parameters get names and types and the struct is emitted. Conflicts with recovered
facts are listed in `--json`. Use `notes undo` and `notes redo` to step through edits.

The file is sorted by content id, so a union merge is correct:

```
echo '*.nocompiler merge=union' >> .gitattributes
```

## Patching

```
nocompiler analyze patch prog record 0x401234 --asm "nop" -o fix.nocompiler-patch
nocompiler analyze patch prog record 0x401234 --bytes 90909090 -o fix.nocompiler-patch
nocompiler analyze patch prog preview fix.nocompiler-patch
nocompiler analyze patch prog apply fix.nocompiler-patch -o prog.patched
nocompiler analyze patch prog.patched revert fix.nocompiler-patch -o prog
nocompiler analyze patch prog merge a.nocompiler-patch b.nocompiler-patch -o both.nocompiler-patch
```

Edits are anchored to the surrounding code and keep their length (`--pad-to N` fills with no-ops).
A set applies all or nothing; overlapping edits conflict. `apply` refuses an edit that resolved by
address alone unless `--allow-address-only` is given.

## Common options

| Option | Effect |
| --- | --- |
| `--json` | JSON output (`"schema": "nocompiler/1"`, addresses as hex strings) |
| `--base ADDR` | load a raw image, or rebase a relocatable one |
| `--arch NAME` | architecture of a raw image |
| `--threads N` | parallelism; output does not depend on it |
| `--budget SECONDS` | time limit for disassembly or decompilation, checked between functions |
| `--limit N` | stop after N items |
| `--color WHEN`, `--no-pager`, `--progress` | terminal behaviour (`NO_COLOR`, `PAGER`, `NOCOMPILER_PAGER`) |

When `--budget` or `--limit` cuts output short, text output says so on stderr and JSON adds a
`truncation` object with `reason`, `done` and `total`.

## Projects

Use `nocompiler analyze project` to register binaries and share investigation records.

```
nocompiler analyze project new prog -o prog.nocompiler-proj      # a local project file
nocompiler analyze project new prog --name parser                # a registered project
nocompiler analyze project add parser --signatures libc.nocompiler-sig --patch fix.nocompiler-patch
nocompiler analyze project verify parser
nocompiler analyze project list
nocompiler analyze project import ./old.nocompiler-proj --name older
nocompiler analyze project relocate parser /new/path/a.out
```

A project records its binary by path and content: a rebuilt binary is reported, a moved one is
accepted. Registered projects live under the first of `NOCOMPILER_PROJECT_HOME`,
`$XDG_DATA_HOME/nocompiler/projects`, `~/.local/share/nocompiler/projects`. A registered name beats
a local file of the same name; use `./FILE` for the file.

### Tasks and records

```
nocompiler analyze project task parser add 'Trace input validation' --owner agent-a --next 'Inspect main'
nocompiler analyze project task parser list --json
nocompiler analyze project task parser update T-0001 --revision 1 --input task.json
nocompiler analyze project record parser finding add 'Length check' --evidence function:0x401000
```

<details>
<summary>Task documents and storage</summary>

`update` takes the last revision seen and a full document.

```json
{
  "title": "Trace input validation",
  "description": "Does the parser check length before copying?",
  "state": "active",
  "priority": "high",
  "owner": "agent-a",
  "next": "Inspect the copy call and its guard",
  "blocker": "",
  "evidence": ["function:0x401000"],
  "depends_on": []
}
```

- `state`: `planned`, `active` (needs `owner`), `blocked` (needs `blocker`), `review`, `done`.
  `priority`: `high`, `normal`, `low`.
- `depends_on` must name existing tasks without a cycle; `active`, `review` and `done` need their
  prerequisites done.
- Link a function with `function:0xADDRESS`, the address `funcs` prints.
- `--author` defaults to `NOCOMPILER_AUTHOR`, then the OS user. Content is capped at 64 KiB.

Each task is one file, `<project>.work/T-0001.json`, with its history. Commit the directory.
Writes take a lock and check the revision; a stale update is refused, so reread and retry. If a
writer died, remove `<project>.work/.lock` once its PID is gone. Findings, notes and reports use
the same format under `<project>.work/{finding,note,report}/`.

</details>
