	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"wrapper.c"
	.globl	fix16_mul
	.p2align	2
	.type	fix16_mul,@function
fix16_mul:
	mul	a1, a1, a0
	srai	a2, a1, 47
	bltz	a1, .LBB0_3
	lui	a0, 524288
	beqz	a2, .LBB0_5
.LBB0_2:
	ret
.LBB0_3:
	li	a3, -1
	lui	a0, 524288
	bne	a2, a3, .LBB0_2
	addi	a1, a1, -1
.LBB0_5:
	slli	a0, a1, 48
	srli	a0, a0, 63
	srli	a1, a1, 16
	addw	a0, a0, a1
	ret
.Lfunc_end0:
	.size	fix16_mul, .Lfunc_end0-fix16_mul

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
