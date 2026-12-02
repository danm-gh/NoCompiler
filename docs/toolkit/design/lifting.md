# Lifting

`crates/nocompiler-ir`

## What it is for

An instruction becomes a sequence of IR operations with no implicit effects. Everything above this layer
is architecture-independent only if the lifter leaves nothing unsaid.

## The decision that shaped it

**The oracle is a processor.** A snippet is assembled and run on real hardware, and the resulting
register and memory state is compared with what the IR interpreter produced from the same bytes. This
machine is aarch64: AArch64 runs natively, x86-64 under `qemu-x86_64`. Mistakes like a flag set from the
wrong operand, a shift not taken modulo the width, or zero- vs sign-extension survive review but not this.

## The IR

P-code in shape: a byte-addressed register file, sized varnodes, and the spaces `Const`, `Register`,
`Ram`, `Unique`, `Stack`. Every effect of an operation is one of its outputs, which keeps dataflow sound:
the flag written by an `add` is written by an explicit operation on the flag's varnode.

## SSA, and the thing that makes it hard

SSA locations are **canonical whole registers**. A narrow read is a `SubPiece` of the whole register; a
narrow write is a masked merge with it. Otherwise `w0` and `x0` would be unrelated locations.

Two silent bugs from this area:

- A phi took its inputs from what each predecessor itself defined, so a value reaching the predecessor
  from further back arrived as `Undefined`. Fixed by recording an exit state per block during renaming.
- Dead code elimination deleted call arguments and results, because argument registers are the calling
  convention, not operands. Liveness is now seeded from the ABI's argument registers at every call site
  and from what is live at return, and a `Call` defines its result register plus an `Undefine` for every
  caller-saved one.

## The ABI model

`abi::of(arch)` gives the argument registers, result registers, and caller- and callee-saved sets. It
drives liveness, argument naming, result detection and prototype recovery from one place.

## What it deliberately does not do

**It does not model what it has not implemented.** An unlifted instruction is recorded as unlifted and
the count is published, never treated as a no-op.

## Numbers

In `docs/toolkit/scorecard.md`: share of instructions lifted per architecture, and the number of executions
matched against hardware.
