# musl 1.2.5 src/string/bcmp.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept (b to memcmp, with the signature of memcmp: a tail call)
# Expected now (after running the checker): accept. b memcmp is a tail call (A-8).
#! expect bcmp: accept
#: extern fn memcmp [l, r, n]
#:   in     x0: int(l), x1: int(r), x2: int(n)
#:   borrow l |-> bytes[n] ro
#:   borrow r |-> bytes[n] ro
#:   out    x0: int
#:   stack  0
#: fn bcmp [l, r, n]
#:   in     x0: int(l), x1: int(r), x2: int(n)
#:   borrow l |-> bytes[n] ro
#:   borrow r |-> bytes[n] ro
#:   out    x0: int
#:   stack  0
	.section .text.bcmp,"ax",@progbits
	.globl bcmp
	.p2align 2
	.type bcmp,@function
bcmp:
	b	memcmp                                // 0: 14000000
	.size bcmp, .-bcmp
