# musl 1.2.5 src/string/swab.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed before compiling): accept
# Expected now (after reading the compiled code): accept. Signature narrower than C: 0 <= n (C allows n < 0, then nothing is touched; a capability of length max(n,0) is not a v0 index expression).
#! expect swab: accept
#: fn swab [s, d, n]
#:   in     a0: int(s), a1: int(d), a2: int(n)
#:   borrow s |-> bytes[n] ro
#:   borrow d |-> bytes[n] rw
#:   where  0 <= n < 2^63
#:   stack  0
	.section .text.swab,"ax",@progbits
	.globl swab
	.p2align 2
	.type swab,@function
swab:
	bge	zero, a2, .Lswab_38     # 0: 02c05c63
	srli	a2, a2, 1               # 4: 00165613
	beq	a2, zero, .Lswab_38     # 8: 02060863
	addi	a1, a1, 1               # c: 00158593
	addi	a0, a0, 1               # 10: 00150513
	slli	a2, a2, 1               # 14: 00161613
	add	a2, a1, a2              # 18: 00c58633
.Lswab_1c:
	#: inv [j,m] a0: int(s+1+2j-2m), a1: int(d+1+2j-2m), a2: int(d+1+2j) where 1 <= m <= j, 2j <= n <= 2j+1 decreases m
	lbu	a3, -1(a0)              # 1c: fff54683
	sb	a3, 0(a1)               # 20: 00d58023
	lbu	a3, 0(a0)               # 24: 00054683
	sb	a3, -1(a1)              # 28: fed58fa3
	addi	a1, a1, 2               # 2c: 00258593
	addi	a0, a0, 2               # 30: 00250513
	bne	a1, a2, .Lswab_1c       # 34: fec594e3
.Lswab_38:
	jalr	zero, 0(ra)             # 38: 00008067
	.size swab, .-swab
