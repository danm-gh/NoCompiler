	.text
	.file	"rdpot_bad.c"
	.globl	rounding_divide_by_pot
	.p2align	2
	.type	rounding_divide_by_pot,@function
rounding_divide_by_pot:
	mov	x8, #-1
	asr	w10, w0, w1
	lsl	x8, x8, x1
	mvn	w9, w8
	bic	w8, w0, w8
	asr	w9, w9, #1
	add	w9, w9, w0, lsr #31
	cmp	w8, w9
	cinc	w0, w10, ge
	ret
.Lfunc_end0:
	.size	rounding_divide_by_pot, .Lfunc_end0-rounding_divide_by_pot

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
