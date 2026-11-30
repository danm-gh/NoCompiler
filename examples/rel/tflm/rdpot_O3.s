	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_zba1p0_zbb1p0"
	.file	"wrapper.c"
	.globl	rounding_divide_by_pot
	.p2align	2
	.type	rounding_divide_by_pot,@function
rounding_divide_by_pot:
	li	a2, -1
	sll	a2, a2, a1
	not	a3, a2
	andn	a2, a0, a2
	sraiw	a3, a3, 1
	srliw	a4, a0, 31
	sext.w	a2, a2
	add	a3, a3, a4
	sraw	a0, a0, a1
	slt	a1, a3, a2
	addw	a0, a0, a1
	ret
.Lfunc_end0:
	.size	rounding_divide_by_pot, .Lfunc_end0-rounding_divide_by_pot

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
