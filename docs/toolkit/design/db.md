# The annotation store

`crates/nocompiler-db`

ROADMAP-toolkit.md M7 required this to be designed before it was coded. This is that design, kept up to
date with what was built.

## The problem

Reverse-engineering knowledge lives in one person's project file. Two people cannot combine their work,
nobody can review it, and a rebuild of the binary throws it away. The incumbents all share this because
they key everything by address in a binary database that version control cannot merge, diff or blame.

## The decision that shaped it

**Identify by content, store as text, merge with git.**

### Content anchors

A function is identified by, in order:

1. An exact hash of its bytes (same binary: instant, certain).
2. A fingerprint of its instruction-shape stream, branch targets excluded. Survives a rebase and a
   relink, since moving code changes displacements, not shapes.
3. Its address, as tiebreak and last resort.

Resolution returns a `Resolution` saying **which of the three matched**; the caller decides what it is
worth. An address-only match after a rebuild means the original code is gone, so operations that write
to the binary refuse it by default.

Data objects, addresses inside a function, structure fields and call sites are anchored too: an anchor
plus a byte offset.

### The log

One assertion per line, written sorted by content id rather than appended (crates/nocompiler-db/src/log.rs):
appended lines all land at the end of the file, where git's line merge conflicts; sorting by content hash
spreads two branches' additions across the file. Format, as `log.rs` writes it:

```
name shape=3f0a1c2b8e7d4a19 bytes=d41d8cd98f00b204 insns=12 abs=401000 off=0 seq=7 id=9b2e5f0c1d3a4e77 by=ht value=parse_header
```

Current state is a fold over the log: the last assertion for a key wins. Undo is a new assertion, so
history is never rewritten.

### Merging

One line is one assertion, so `*.nocompiler merge=union` in `.gitattributes` lets git merge two branches
of annotations with no conflict markers.

**The oracle is `git merge` itself**, run on real repositories over every scenario here, including the
ones designed to conflict.

When writing a log into a git repository with no union rule, the tool prints a note rather than editing
`.gitattributes` unasked.

## Signatures

The same anchors, used to name code in a binary without symbols from a library built from one with
symbols, so a statically linked library recovers its names. Measured as recall **with zero wrong names**.

## Patch sets

Also the same machinery. An edit is anchored to the surrounding code and carries the bytes it expects,
so a patch for one build lands on the right instruction in the next and says how it found it.

- An edit is always the same length as what it replaces, so nothing after it moves.
- A set applies as a whole or not at all: the preview proves every edit before the first byte is written.
- Overlapping edits are a conflict, not an order-dependent result.

`apply` refuses by default when an edit resolved on its address alone. `revert` does not: a patched
binary no longer holds the bytes the anchor fingerprinted, and the expected bytes are exactly what apply
wrote.

## Project files

Enough to reopen a session: the binary by path **and by content**, the load configuration, the analysis
options, and the annotation, signature and patch files. Opening one against a rebuilt binary says so. A
binary that only moved is still the right one, a distinct verdict from both others.

## What it deliberately does not do

**It is not a database.** The annotation log has no index, no schema migration, no lock file and no
daemon: a text file and a fold over it. (Other parts of the crate differ: the task store, `work.rs`,
takes a `.lock` file, and `nocompiler ui` is a server.)

**It does not store analysis results**, only assertions a person made. Analysis is cheap to redo and the
most likely thing to be wrong.

**It does not pick one of an ambiguous anchor's matches.** Two functions with the same shape and byte
hash resolve to `Resolution::Ambiguous`.
