# From a stripped binary to a committed annotation log

One binary, from first look to annotations committed in git. Every command is
real; the transcript uses a stripped build of the repository's fixture so the
output is reproducible.

```
$ bash scripts/toolkit/build-fixtures.sh
$ cp fixtures/build/driver.a64.O2 ./prog
$ strip ./prog
```

## 1. Identify the binary

```
$ nocompiler info prog
```

Prints format, architecture, entry point, image base, position independence and
loader warnings. No analysis, so it is instant even on a 500 MB binary. Read the
warnings: anything the loader guessed is reported here.

## 2. Find the functions

```
$ nocompiler funcs prog
address                 size  blocks   insns  strength  evidence                    name
0x400144                  24       1       9  inferred  direct call target          sub_400144
0x400168                  14       1       5  inferred  direct call target          sub_400168
0x40017c                  18       1       6  inferred  direct call target          sub_40017c
...
```

Check `strength` and `evidence`:

- `proven`: from `.eh_frame` (survives stripping on ordinary dynamically linked
  binaries).
- `inferred`: found because something calls it. This freestanding binary has
  no `.eh_frame` or symbols, so everything here is `inferred`.
- `heuristic`: a prologue scan found something that looks like a function.

To measure the scan's contribution, compare:

```
$ nocompiler funcs prog --no-scan | wc -l
$ nocompiler funcs prog | wc -l
```

## 3. Recover names from signatures

Build a signature library from a binary with symbols and apply it:

```
$ nocompiler sig fixtures/build/driver.a64.O2 create -o driver.nocompiler-sig
38 signature(s) written
$ nocompiler sig prog apply driver.nocompiler-sig
address              match      name                         was
0x400144             exact      arith8                       sub_400144
0x400168             exact      arith16                      sub_400168
0x40017c             exact      arith32                      sub_40017c
...
```

`match` says how strongly the content matched. Applied to other optimization
levels:

| build the signatures came from | applied to | exact | shape | none |
| --- | --- | --- | --- | --- |
| `driver.a64.O2` | `O3` | 35 | 0 | |
| `driver.a64.O2` | `Os` | 28 | 0 | |
| `driver.a64.O2` | `O1` | 27 | 1 | |
| `driver.a64.O2` | `O0` | 0 | 0 | all |

The `O1` shape match is `_start` (different bytes, same instruction shapes).
`O0` matches nothing because the code really differs. The goal is recall with
zero wrong names.

## 4. Read the code

```
$ nocompiler disasm prog 0x400144
$ nocompiler decompile prog 0x400144
```

Where control flow cannot be structured, a `goto` appears and the count is
printed. Operations with no C equivalent appear as named helpers (`__bits`,
`__clobbered`, `__condition`) and the unmodelled count is reported.

To pick where to start:

```
$ nocompiler query prog 'functions where insns > 100 and callees > 5'
$ nocompiler strings prog --min 8
$ nocompiler xrefs prog 0x410008
```

## 5. Annotate

```
$ nocompiler notes prog name 0x400144 parse_header
$ nocompiler notes prog comment 0x400144 "length is little endian, unlike the rest"
$ nocompiler notes prog type 0x400144 "int parse_header(const uint8_t *p, size_t n)"
```

Each prints what it recorded:

```
0x400144 name = "parse_header"
0x400144 comment = "length is little endian, unlike the rest"
```

and writes `prog.nocompiler`, one assertion per line:

```
$ cat prog.nocompiler
nocompiler-annotations 1
# One assertion per line, sorted by content id. Order does not affect the
# result, so the union of two branches is the correct merge. Put this in
# .gitattributes so git does that for you:
#     *.nocompiler merge=union
# Do not sort or reflow by hand.
name shape=6a0730fc0e7aa36f bytes=893ddaba11934499 insns=9 abs=400144 off=0 \
  seq=0 id=0a30883f9c5dc4a3 by="you" value="parse_header"
comment shape=6a0730fc0e7aa36f bytes=893ddaba11934499 insns=9 abs=400144 off=0 \
  seq=1 id=c009f5fec3f16326 by="you" value="length is little endian, unlike the rest"
```

(Each entry is one line in the file; wrapped here.)

Each line is keyed by a **content anchor**:

- `shape=`: fingerprint of instruction shapes, branch targets excluded;
  survives rebase and relink.
- `bytes=`: exact hash of the function's bytes; same-binary fast path.
- `abs=`: address, used only as a tiebreak.

Undo and redo append new assertions; history is never rewritten:

```
$ nocompiler notes prog undo
$ nocompiler notes prog redo
```

## 6. Commit

```
$ echo '*.nocompiler merge=union' >> .gitattributes
$ git add .gitattributes prog.nocompiler
$ git commit -m "Name the header parser and its length field"
```

The `.gitattributes` line lets annotation branches merge without conflicts (the
tool warns if it is missing). The file is kept sorted by content id, so two
branches' new lines land in different places and a union merge keeps both:

```
$ git checkout -b theirs
... annotate different functions ...
$ git checkout main && git merge theirs
```

## 7. Survive a rebuild

```
$ make -B                      # rebuild the program from changed source
$ nocompiler notes ./prog list
0x400144            name     "parse_header"
0x400144            comment  "length is little endian, unlike the rest"
```

Names return because the log is keyed by content, not address. If an anchor
resolves on the address alone, the original code is gone: `nocompiler sig ...
apply` shows the resolution per function in `match`, and `nocompiler patch ...
apply` refuses unless you pass `--allow-address-only`.

## 8. Save the session

```
$ nocompiler project new prog -o prog.nocompiler-proj
$ nocompiler project add prog.nocompiler-proj --signatures driver.nocompiler-sig
$ git add prog.nocompiler-proj && git commit -m "Record the session"
```

A project records its binary by content as well as path; opening it against a
different build reports the mismatch.
