	.text
	.file	"requant_bad.c"
	.globl	MultiplyByQuantizedMultiplier
	.p2align	2
	.type	MultiplyByQuantizedMultiplier,@function
MultiplyByQuantizedMultiplier:
	cmp	w2, #0
	mov	w9, #1073741824
	csel	w8, w2, wzr, gt
	mov	w10, #-1073741825
	csneg	w11, wzr, w2, gt
	mov	w12, #-2147483648
	lsl	w8, w0, w8
	smaddl	x9, w8, w1, x9
	smaddl	x10, w8, w1, x10
	cmp	x9, #0
	csel	x9, x10, x9, lt
	cmp	w8, w12
	ccmp	w1, w12, #0, eq
	lsr	x8, x9, #31
	mov	x9, #-1
	mov	w10, #2147483647
	lsl	x9, x9, x11
	csel	w8, w10, w8, eq
	mvn	w10, w9
	lsr	w12, w8, #31
	bic	w9, w8, w9
	add	w10, w12, w10, asr #1
	asr	w8, w8, w11
	cmp	w9, w10
	cinc	w0, w8, gt
	ret
.Lfunc_end0:
	.size	MultiplyByQuantizedMultiplier, .Lfunc_end0-MultiplyByQuantizedMultiplier

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
