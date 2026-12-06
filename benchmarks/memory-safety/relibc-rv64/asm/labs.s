# musl 1.2.5 src/stdlib/labs.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed before compiling): accept
# Expected now (after reading the compiled code): accept. max (Zbb) is not in the table, so a0 is just int.
#! expect labs: accept
#: fn labs [x]
#:   in     a0: int(x)
#:   out    a0: int
#:   stack  0
	.section .text.labs,"ax",@progbits
	.globl labs
	.p2align 2
	.type labs,@function
labs:
	srai	a1, a0, 63              # 0: 43f55593
	xor	a0, a0, a1              # 4: 00b54533
	sub	a0, a0, a1              # 8: 40b50533
	jalr	zero, 0(ra)             # c: 00008067
	.size labs, .-labs
