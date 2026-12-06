# musl 1.2.5 src/string/strlen.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed before compiling): not expressible
# Expected now (after reading the compiled code): not expressible, as predicted. The closest signature borrows s |-> bytes[n] ro, but nothing ties n to where the NUL is: the byte loop 0x14 and the word loop 0x48 stop on memory contents, so no invariant bounds the address and no decreases clause is provable. The word loop also reads whole aligned words past the NUL. Uses static data (constant pool).
#! expect strlen: reject loop-inv
#: fn strlen [s, n]
#:   in     a0: int(s)
#:   borrow s |-> bytes[n] ro
#:   out    a0: int
#:   stack  0
# Not the C contract: C needs "a NUL at some s+k with s..s+k readable", not a v0 signature.
	.section .text.strlen,"ax",@progbits
	.globl strlen
	.p2align 2
	.type strlen,@function
strlen:
	beq	a0, zero, .Lstrlen_28   # 0: 02050463
	lbu	a1, 0(a0)               # 4: 00054583
	beq	a1, zero, .Lstrlen_20   # 8: 00058c63
	addi	a1, zero, 0             # c: 00000593
.Lstrlen_10:
	add	a2, a0, a1              # 10: 00b50633
	lbu	a2, 1(a2)               # 14: 00164603
	addi	a1, a1, 1               # 18: 00158593
	bne	a2, zero, .Lstrlen_10   # 1c: fe061ae3
.Lstrlen_20:
	addi	a0, a1, 0               # 20: 00058513
	jalr	zero, 0(ra)             # 24: 00008067
.Lstrlen_28:
	addi	a0, zero, 0             # 28: 00000513
	jalr	zero, 0(ra)             # 2c: 00008067
	.size strlen, .-strlen
