	.text
	.file	"fix16_mul.c"
	.globl	fix16_mul
	.p2align	4
	.type	fix16_mul,@function
fix16_mul:
	smull	x8, w1, w0
	asr	x9, x8, #47
	tbnz	x8, #63, .LBB0_3
	cbz	w9, .LBB0_6
	mov	w0, #-2147483648
	ret
.LBB0_3:
	cmn	w9, #1
	b.eq	.LBB0_5
	mov	w0, #-2147483648
	ret
.LBB0_5:
	sub	x8, x8, #1
.LBB0_6:
	ubfx	w9, w8, #15, #1
	lsr	x8, x8, #16
	add	w0, w9, w8
	ret
.Lfunc_end0:
	.size	fix16_mul, .Lfunc_end0-fix16_mul

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
