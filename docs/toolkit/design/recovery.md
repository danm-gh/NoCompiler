# Function recovery

`crates/nocompiler-analysis`

## What it is for

Deciding what is code, where functions start and end, what references what, and which calls never
return.

## The decision that shaped it

**Evidence before scanning, and the evidence is recorded.** Every function carries how it was found:
a symbol table entry, an `.eh_frame` FDE, a PE `.pdata` entry, a direct call target, a jump table entry,
or last of all a prologue-like pattern. `Strength` orders them and the output prints it, so a user on a
stripped binary can tell facts from a scanner's opinion. `--no-scan` turns the heuristic layer off,
leaving only evidence-led discovery; the difference between the two runs is itself information.

## Iteration to a fixed point

New functions yield new call targets; resolved jump tables yield new blocks; a function shown never to
return changes what is reachable after calls to it. The loop runs to a fixed point and reports the round
count.

**Feedback edges.** Whether a function returns is often decidable only from its callers, so the answer
propagates both ways.

## Jump tables

Recovery is pattern-driven per architecture: find the bound, base, entry width and entry encoding, then
prove each target lands in executable memory. If any part is not established, the indirect branch stays
unresolved and the function is reported as incomplete, not as a function with fewer blocks.

## What it deliberately does not do

It does not emulate, and it does not follow data through memory to decide what is code. Both are right
often enough to be trusted and wrong often enough to be dangerous.

## How it is measured

Recall against the symbol table where one exists, then on the same binaries stripped. Against Ghidra
headless on the same file: what each found that the other did not, and wall clock for both. Numbers are in
`docs/toolkit/scorecard.md`.
