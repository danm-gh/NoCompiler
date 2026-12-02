# Decoding

`crates/nocompiler-arch`

## What it is for

Bytes at an address become an `Insn`: a mnemonic, typed operands, a length, and a `Flow` saying how
control leaves it. The control flow graph is built from `Flow`, so it has to be right.

## The decision that shaped it

**The gate is another disassembler, over every instruction in the corpus**, not a table of expected
outputs written by the decoder's author.

`objdump -d` for AArch64; `llvm-objdump` for x86-64, ARM32 and Thumb-2. Every instruction in every
fixture, plus libc, libstdc++, libcrypto, bash, ls, objdump and a static Go binary, is decoded and
compared as text. A disagreement is a bug or a documented divergence. There is one divergence: `objdump`
resolves an `R_AARCH64_CALL26` relocation in a `.o`, while the decoder reports the encoded offset
(relocation is the loader's job).

Adding one Go binary found five real bugs in a decoder already passing over 1.4 million instructions of
C and C++, including a system register table with eight wrong entries.

**For breadth, sweep encodings** instead of waiting for a compiler to emit them. About 260,000 random and
strided encodings pushed through the oracle found and fixed roughly 15,000 disagreements in the ARM32
decoder before its fixture gate first ran.

## Text is part of the contract

Two spellings: `Style::objdump` matches the oracle exactly; the default is for a human at a terminal.
The difference lives in this crate, not in the callers.

## What it deliberately does not do

An unallocated encoding decodes to `None`, not an error: it is data or a newer extension, and the caller
decides which.

A decoder declines what it cannot represent. ARM32 register-offset memory with a subtracted index or a
non-`lsl` scale is not decoded, because the shared `Mem` type cannot express either.

## Numbers

In `docs/toolkit/scorecard.md`, per architecture: instructions compared, wrong (zero), and share decoded,
with a floor that only rises.
