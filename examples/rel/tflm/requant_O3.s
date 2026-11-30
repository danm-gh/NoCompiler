	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"wrapper.c"
	.globl	MultiplyByQuantizedMultiplier
	.p2align	2
	.type	MultiplyByQuantizedMultiplier,@function
MultiplyByQuantizedMultiplier:
	li	a3, 0
	max	a4, a2, zero
	bgtz	a2, .LBB0_2
	neg	a3, a2
.LBB0_2:
	sllw	a2, a0, a4
	lui	a0, 524288
	xor	a4, a2, a0
	xor	a5, a1, a0
	mul	a1, a2, a1
	or	a2, a5, a4
	lui	a4, 262144
	bgez	a1, .LBB0_4
	lui	a4, 786432
	addiw	a4, a4, 1
.LBB0_4:
	beqz	a2, .LBB0_6
	add	a0, a4, a1
	srai	a1, a0, 63
	srli	a1, a1, 33
	add	a0, a0, a1
	srli	a0, a0, 31
	j	.LBB0_7
.LBB0_6:
	addiw	a0, a0, -1
.LBB0_7:
	li	a1, -1
	sll	a1, a1, a3
	not	a2, a1
	andn	a1, a0, a1
	sraiw	a2, a2, 1
	srliw	a4, a0, 31
	sext.w	a1, a1
	add	a2, a4, a2
	sraw	a0, a0, a3
	slt	a1, a2, a1
	addw	a0, a0, a1
	ret
.Lfunc_end0:
	.size	MultiplyByQuantizedMultiplier, .Lfunc_end0-MultiplyByQuantizedMultiplier

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
