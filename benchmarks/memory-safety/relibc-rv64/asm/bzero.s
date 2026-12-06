# musl 1.2.5 src/string/memset.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed before compiling): reject (v0 rules: andi -4, andi 4)
# Expected now (after reading the compiled code): reject (v0 rules), as predicted. 0x50 andi a2, a2, -4 (negative constant: not in the table, a2 becomes an unrelated int), so the store sw a5, -4(a1) at 0x70 (a1 = a3 + a2) is not provably inside s..s+n. Later 0xb0/0xb4 andi 4 + ori 24 lose the offset again.
#! expect memset: accept
#: fn memset [s, n]
#:   in     a0: int(s), a2: int(n)
#:   borrow s |-> bytes[n] rw
#:   out    a0: int(s)
#:   stack  0


#: fn bzero [s, n]
#:   in     a0: int(s), a1: int(n)
#:   borrow s |-> bytes[n] rw
#:   stack  0
	.section .text.bzero,"ax",@progbits
	.globl bzero
	.p2align 2
	.type bzero,@function
bzero:
	addi	a2, a1, 0               # 0: 00058613
	addi	a1, zero, 0             # 4: 00000593
	tail	memset                  # 8: 00000317 00030067
	.size bzero, .-bzero
