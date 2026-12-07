# person fast requant candidate (requant_fast.s, 76 B), padded to the original's 140 B with 16 nops
# after the return so that it replaces the original in place (the nops are never reached)
#: fn rq [x, m, s]
#:   in     a0: int(x), a1: int(m), a2: int(s)
#:   where  -2^31 <= x < 2^31, -2^31 <= m < 2^31, -31 <= s <= 31
#:   out    a0: int
#:   stack  0
	.text
	.globl	rq
	.p2align	2
rq:
	max	a3, a2, zero
	lui	a7, 524288
	sllw	a0, a0, a3
	min	a2, zero, a2
	addiw	a7, a7, -1
	lui	a5, 262144
	addi	a4, zero, 1
	mul	a0, a0, a1
	sub	a2, zero, a2
	add	a0, a0, a5
	sll	a4, a4, a2
	srai	a5, a0, 63
	srai	a0, a0, 31
	addi	a6, a2, 1
	add	a4, a4, a5
	min	a0, a0, a7
	sh1add	a0, a0, a4
	sra	a0, a0, a6
	jalr	zero, 0(ra)
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
