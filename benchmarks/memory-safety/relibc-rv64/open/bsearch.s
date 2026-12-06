# musl 1.2.5 src/stdlib/bsearch.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (batch 3, fixed before compiling): reject profile
# Expected now (after reading the compiled code): reject: cmp is called through a register (jalr ra, 0(s0) at 0x68), outside S1. The signature is also only approximate: the array is nel*width bytes, not a linear length.
#! expect bsearch: reject profile
#: fn bsearch [k, b, n, w, len]
#:   in     a0: int(k), a1: int(b), a2: int(n), a3: int(w)
#:   borrow b |-> bytes[len] ro
#:   out    a0: int
#:   stack  64
#:   frame  64 slots 0, 8, 16, 24, 32, 40, 48, 56
	.section .text.bsearch,"ax",@progbits
	.globl bsearch
	.p2align 2
	.type bsearch,@function
bsearch:
	addi	sp, sp, -64             # 0: fc010113
	sd	ra, 56(sp)              # 4: 02113c23
	sd	s0, 48(sp)              # 8: 02813823
	sd	s1, 40(sp)              # c: 02913423
	sd	s2, 32(sp)              # 10: 03213023
	sd	s3, 24(sp)              # 14: 01313c23
	sd	s4, 16(sp)              # 18: 01413823
	sd	s5, 8(sp)               # 1c: 01513423
	addi	s0, a3, 0               # 20: 00068413
	addi	s2, a2, 0               # 24: 00060913
	addi	s4, a1, 0               # 28: 00058a13
	addi	s3, a0, 0               # 2c: 00050993
	beq	a4, zero, .Lbsearch_40  # 30: 00070863
	addi	s1, a4, 0               # 34: 00070493
	bne	s2, zero, .Lbsearch_88  # 38: 04091863
	jal	zero, .Lbsearch_4c      # 3c: 0100006f
.Lbsearch_40:
.Lpcrel_40:
	auipc	s1, %pcrel_hi(_RNvNtNtCsd0YoKMYK9Q6_6relibc6header6stdlib8void_cmp)# 40: 00000497
	addi	s1, s1, %pcrel_lo(.Lpcrel_40)# 44: 00048493
	bne	s2, zero, .Lbsearch_88  # 48: 04091063
.Lbsearch_4c:
	addi	s5, zero, 0             # 4c: 00000a93
.Lbsearch_50:
	addi	a0, s5, 0               # 50: 000a8513
	ld	ra, 56(sp)              # 54: 03813083
	ld	s0, 48(sp)              # 58: 03013403
	ld	s1, 40(sp)              # 5c: 02813483
	ld	s2, 32(sp)              # 60: 02013903
	ld	s3, 24(sp)              # 64: 01813983
	ld	s4, 16(sp)              # 68: 01013a03
	ld	s5, 8(sp)               # 6c: 00813a83
	addi	sp, sp, 64              # 70: 04010113
	jalr	zero, 0(ra)             # 74: 00008067
.Lbsearch_78:
	slt	a0, zero, a0            # 78: 00a02533
	sub	a0, s2, a0              # 7c: 40a90533
	srli	s2, a0, 1               # 80: 00155913
	beq	s2, zero, .Lbsearch_4c  # 84: fc0904e3
.Lbsearch_88:
	srli	a0, s2, 1               # 88: 00195513
	mul	s5, a0, s0              # 8c: 02850ab3
	add	s5, s5, s4              # 90: 014a8ab3
	addi	a0, s3, 0               # 94: 00098513
	addi	a1, s5, 0               # 98: 000a8593
	jalr	ra, 0(s1)               # 9c: 000480e7
	beq	a0, zero, .Lbsearch_50  # a0: fa0508e3
	bge	zero, a0, .Lbsearch_78  # a4: fca05ae3
	add	s4, s5, s0              # a8: 008a8a33
	jal	zero, .Lbsearch_78      # ac: fcdff06f
	.size bsearch, .-bsearch

	.section .text._RNvNtNtCsd0YoKMYK9Q6_6relibc6header6stdlib8void_cmp,"ax",@progbits
	.p2align 3
_RNvNtNtCsd0YoKMYK9Q6_6relibc6header6stdlib8void_cmp:
	.quad	0x0005a58300052503
	.quad	0x0000806740b5053b
