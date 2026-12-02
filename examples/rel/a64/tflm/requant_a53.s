	.text
	.file	"requant.c"
	.globl	MultiplyByQuantizedMultiplier
	.p2align	4
	.type	MultiplyByQuantizedMultiplier,@function
MultiplyByQuantizedMultiplier:
	cmp	w2, #0
	mov	w10, #1073741824
	csel	w8, w2, wzr, gt
	mov	x11, #-1073741823
	csneg	w12, wzr, w2, gt
	lsl	w8, w0, w8
	smull	x9, w8, w1
	cmp	x9, #0
	csel	x9, x10, x11, ge
	mov	w10, #2147483647
	smaddl	x9, w8, w1, x9
	mov	w11, #-2147483648
	add	x13, x9, x10
	cmp	x9, #0
	csel	x9, x13, x9, lt
	cmp	w8, w11
	ccmp	w1, w11, #0, eq
	mov	x8, #-1
	lsr	x9, x9, #31
	lsl	x8, x8, x12
	mvn	w11, w8
	csel	w9, w10, w9, eq
	lsr	w10, w9, #31
	bic	w8, w9, w8
	add	w10, w10, w11, asr #1
	cmp	w8, w10
	asr	w8, w9, w12
	cinc	w0, w8, gt
	ret
.Lfunc_end0:
	.size	MultiplyByQuantizedMultiplier, .Lfunc_end0-MultiplyByQuantizedMultiplier

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
