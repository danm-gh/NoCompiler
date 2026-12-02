# Decompiling

`crates/nocompiler-decomp`, with `crates/nocompiler-api` driving it

## What it is for

SSA IR becomes C: a statement of what the machine does in C notation (not the lost source), with
everything it cannot express named rather than hidden.

## The decision that shaped it

**The gate is running the output, not just compiling it.**

`clang -c` catches a dropped brace or an unbalanced cast, but an inverted comparison, a missing
truncation or a wrong shift amount all compile. So the second gate compiles the output **and runs it**:
every pure function in the corpus (one whose whole behaviour is its return value) is decompiled,
compiled, called on 36 argument vectors, and compared against the IR interpreter, which is itself
measured against a real processor.

On its first run, 130 of 225 functions disagreed with the machine. Three classes accounted for most:

- Both extensions name the width they extend **from** as well as to; the emitter wrote only the second.
  Since every local is declared at its whole register's width, `(uint64_t)x` after a 32-bit add carried
  the upper bits along.
- Signed division, remainder and shift took their width from the operand's storage location rather than
  from the operation, so a 32-bit `sdiv` came out as 64-bit.
- `x != y && y <= x` is `y < x`, but the signed-comparison rewrite in the flag algebra emitted `x < y`.
  Every `<` and `<=` came out as its complement, on both architectures at every optimization level,
  since the decompiler was written.

None was visible by reading the output, and the compile gate passed throughout.

## Structuring

Regions, not gotos: `Seq`, `If`, `While`, `Infinite`, `Switch`, plus `Break`, `Continue` and `Goto` for
what is left. Post-dominators give the join points; tail duplication with a small budget removes the
common cases that would otherwise need a label.

**The goto count is published per corpus**, as a ceiling on the share of functions needing one that only
comes down.

## Expressions

The rebuilder turns SSA into expression trees. `base + index * stride + offset` becomes an element or
field access when shape analysis knows the pointer's layout, and stays arithmetic otherwise. Flag algebra
becomes comparisons. Reciprocal multiplication (division by a constant, as compilers emit it) is not
turned back into a division.

## What it deliberately does not do

**It does not guess a type without evidence.** A pointer's shape is inferred from the offsets the code
touches through it. Where the emitter has no C for an operation, a named helper appears (`__bits`,
`__clobbered`, `__condition`, `__indirect_branch`) and the count of unmodelled operations is reported
with the function.

**It does not silently drop anything.** Code vanishing from the output is the most serious bug class
here, because the reader cannot notice it.

## How it is measured

`clang -c` on the whole unit; the roundtrip gate above; the goto ceiling; and a port of Ghidra's
decompiler datatests. Each datatest that still fails is an `#[ignore]` naming the defect, so the known
defects are listed in the test suite.
