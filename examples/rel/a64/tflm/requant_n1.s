	.text
	.file	"requant.c"
	.globl	MultiplyByQuantizedMultiplier
	.p2align	4
	.type	MultiplyByQuantizedMultiplier,@function
MultiplyByQuantizedMultiplier:
	cmp	w2, #0
	mov	x11, #-1073741823
	csel	w8, w2, wzr, gt
	csneg	w9, wzr, w2, gt
	lsl	w8, w0, w8
	smull	x10, w8, w1
	cmp	x10, #0
	mov	w10, #1073741824
	csel	x10, x10, x11, ge
	mov	w11, #2147483647
	smaddl	x10, w8, w1, x10
	add	x12, x10, x11
	cmp	x10, #0
	csel	x10, x12, x10, lt
	mov	w12, #-2147483648
	cmp	w8, w12
	lsr	x8, x10, #31
	mov	x10, #-1
	ccmp	w1, w12, #0, eq
	lsl	x10, x10, x9
	csel	w8, w11, w8, eq
	mvn	w11, w10
	lsr	w12, w8, #31
	bic	w10, w8, w10
	asr	w8, w8, w9
	add	w11, w12, w11, asr #1
	cmp	w10, w11
	cinc	w0, w8, gt
	ret
.Lfunc_end0:
	.size	MultiplyByQuantizedMultiplier, .Lfunc_end0-MultiplyByQuantizedMultiplier

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
