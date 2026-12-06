# musl 1.2.5 src/stdlib/labs.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept
# Expected now (after running the checker): accept. cneg gives int.
#! expect labs: accept
#: fn labs [x]
#:   in     x0: int(x)
#:   out    x0: int
#:   stack  0
	.section .text.labs,"ax",@progbits
	.globl labs
	.p2align 2
	.type labs,@function
labs:
	cmp	x0, #0                              // 0: f100001f
	cneg	x0, x0, mi                         // 4: da805400
	ret                                     // 8: d65f03c0
	.size labs, .-labs
