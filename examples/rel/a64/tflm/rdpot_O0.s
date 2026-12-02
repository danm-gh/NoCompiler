	.text
	.file	"rdpot.c"
	.globl	rounding_divide_by_pot
	.p2align	2
	.type	rounding_divide_by_pot,@function
rounding_divide_by_pot:
	sub	sp, sp, #32
	str	w0, [sp, #28]
	str	w1, [sp, #24]
	ldr	w8, [sp, #24]
	mov	w9, w8
	mov	w8, #1
	lsl	x8, x8, x9
	subs	w8, w8, #1
	str	w8, [sp, #20]
	ldr	w8, [sp, #28]
	ldr	w9, [sp, #20]
	and	w8, w8, w9
	str	w8, [sp, #16]
	ldr	w8, [sp, #20]
	asr	w8, w8, #1
	ldr	w9, [sp, #28]
	add	w8, w8, w9, lsr #31
	str	w8, [sp, #12]
	ldr	w8, [sp, #28]
	ldr	w9, [sp, #24]
	mov	w0, w9
	mov	w9, w0
	asr	w8, w8, w9
	ldr	w9, [sp, #16]
	ldr	w10, [sp, #12]
	subs	w9, w9, w10
	cinc	w0, w8, gt
	add	sp, sp, #32
	ret
.Lfunc_end0:
	.size	rounding_divide_by_pot, .Lfunc_end0-rounding_divide_by_pot

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
