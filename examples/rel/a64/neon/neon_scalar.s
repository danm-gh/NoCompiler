	.text
	.file	"neon.c"
	.globl	add4
	.p2align	2
	.type	add4,@function
add4:
	ldp	w8, w9, [x1]
	ldp	w10, w11, [x2]
	ldp	w12, w13, [x1, #8]
	add	w8, w10, w8
	add	w9, w11, w9
	ldp	w14, w10, [x2, #8]
	stp	w8, w9, [x0]
	add	w11, w14, w12
	add	w10, w10, w13
	stp	w11, w10, [x0, #8]
	ret
.Lfunc_end0:
	.size	add4, .Lfunc_end0-add4

	.globl	add16
	.p2align	2
	.type	add16,@function
add16:
	ldrb	w8, [x1]
	ldrb	w9, [x2]
	ldrb	w10, [x1, #1]
	ldrb	w11, [x2, #1]
	ldrb	w12, [x1, #2]
	add	w8, w9, w8
	ldrb	w13, [x2, #2]
	ldrb	w14, [x1, #3]
	add	w10, w11, w10
	ldrb	w9, [x2, #3]
	strb	w8, [x0]
	ldrb	w15, [x1, #4]
	add	w12, w13, w12
	ldrb	w16, [x2, #4]
	strb	w10, [x0, #1]
	ldrb	w8, [x1, #5]
	add	w9, w9, w14
	ldrb	w11, [x2, #5]
	strb	w12, [x0, #2]
	ldrb	w13, [x1, #6]
	add	w15, w16, w15
	ldrb	w14, [x2, #6]
	strb	w9, [x0, #3]
	ldrb	w10, [x1, #7]
	add	w8, w11, w8
	ldrb	w12, [x2, #7]
	strb	w15, [x0, #4]
	ldrb	w9, [x1, #8]
	add	w13, w14, w13
	ldrb	w16, [x2, #8]
	strb	w8, [x0, #5]
	ldrb	w11, [x1, #9]
	add	w10, w12, w10
	ldrb	w14, [x2, #9]
	strb	w13, [x0, #6]
	ldrb	w15, [x1, #10]
	add	w9, w16, w9
	ldrb	w8, [x2, #10]
	strb	w10, [x0, #7]
	ldrb	w13, [x1, #11]
	add	w11, w14, w11
	ldrb	w12, [x2, #11]
	strb	w9, [x0, #8]
	ldrb	w16, [x1, #12]
	add	w8, w8, w15
	ldrb	w14, [x2, #12]
	strb	w11, [x0, #9]
	ldrb	w10, [x1, #13]
	add	w12, w12, w13
	ldrb	w9, [x2, #13]
	strb	w8, [x0, #10]
	ldrb	w11, [x1, #14]
	add	w14, w14, w16
	ldrb	w15, [x2, #14]
	strb	w12, [x0, #11]
	ldrb	w13, [x1, #15]
	add	w8, w9, w10
	ldrb	w16, [x2, #15]
	strb	w14, [x0, #12]
	add	w9, w15, w11
	strb	w8, [x0, #13]
	add	w10, w16, w13
	strb	w9, [x0, #14]
	strb	w10, [x0, #15]
	ret
.Lfunc_end1:
	.size	add16, .Lfunc_end1-add16

	.globl	mla4
	.p2align	2
	.type	mla4,@function
mla4:
	ldp	w8, w9, [x1]
	ldp	w10, w11, [x2]
	ldp	w12, w13, [x0]
	ldp	w14, w15, [x1, #8]
	ldp	w16, w17, [x2, #8]
	madd	w8, w10, w8, w12
	ldp	w18, w10, [x0, #8]
	madd	w9, w11, w9, w13
	madd	w11, w16, w14, w18
	madd	w10, w17, w15, w10
	stp	w8, w9, [x0]
	stp	w11, w10, [x0, #8]
	ret
.Lfunc_end2:
	.size	mla4, .Lfunc_end2-mla4

	.globl	sub8h
	.p2align	2
	.type	sub8h,@function
sub8h:
	ldrh	w8, [x1]
	ldrh	w9, [x2]
	ldrh	w10, [x1, #2]
	ldrh	w11, [x2, #2]
	ldrh	w12, [x1, #4]
	sub	w8, w8, w9
	ldrh	w13, [x2, #4]
	ldrh	w14, [x1, #6]
	sub	w10, w10, w11
	ldrh	w15, [x2, #6]
	strh	w8, [x0]
	ldrh	w9, [x1, #8]
	sub	w12, w12, w13
	ldrh	w11, [x2, #8]
	strh	w10, [x0, #2]
	ldrh	w16, [x1, #10]
	sub	w14, w14, w15
	ldrh	w8, [x2, #10]
	strh	w12, [x0, #4]
	ldrh	w10, [x1, #12]
	sub	w9, w9, w11
	ldrh	w13, [x2, #12]
	strh	w14, [x0, #6]
	ldrh	w15, [x1, #14]
	sub	w8, w16, w8
	ldrh	w11, [x2, #14]
	strh	w9, [x0, #8]
	sub	w10, w10, w13
	strh	w8, [x0, #10]
	sub	w9, w15, w11
	strh	w10, [x0, #12]
	strh	w9, [x0, #14]
	ret
.Lfunc_end3:
	.size	sub8h, .Lfunc_end3-sub8h

	.globl	dot16
	.p2align	2
	.type	dot16,@function
dot16:
	ldrsh	w8, [x0]
	ldrsh	w9, [x1]
	ldrsh	w10, [x0, #2]
	ldrsh	w11, [x1, #2]
	mul	w8, w9, w8
	ldrsh	w9, [x0, #4]
	ldrsh	w12, [x1, #4]
	madd	w8, w11, w10, w8
	ldrsh	w10, [x0, #6]
	ldrsh	w11, [x1, #6]
	madd	w8, w12, w9, w8
	ldrsh	w9, [x0, #8]
	ldrsh	w12, [x1, #8]
	madd	w8, w11, w10, w8
	ldrsh	w10, [x0, #10]
	ldrsh	w11, [x1, #10]
	madd	w8, w12, w9, w8
	ldrsh	w9, [x0, #12]
	ldrsh	w12, [x1, #12]
	madd	w8, w11, w10, w8
	ldrsh	w10, [x0, #14]
	ldrsh	w11, [x1, #14]
	madd	w8, w12, w9, w8
	madd	w0, w11, w10, w8
	ret
.Lfunc_end4:
	.size	dot16, .Lfunc_end4-dot16

	.globl	sum8
	.p2align	2
	.type	sum8,@function
sum8:
	ldp	w8, w9, [x0]
	ldp	w10, w11, [x0, #8]
	add	w8, w9, w8
	add	w8, w10, w8
	ldp	w9, w10, [x0, #16]
	add	w8, w11, w8
	add	w8, w9, w8
	ldp	w11, w9, [x0, #24]
	add	w8, w10, w8
	add	w8, w11, w8
	add	w0, w9, w8
	ret
.Lfunc_end5:
	.size	sum8, .Lfunc_end5-sum8

	.globl	dot8
	.p2align	2
	.type	dot8,@function
dot8:
	ldrsb	w8, [x0]
	ldrsb	w9, [x1]
	ldrsb	w10, [x0, #1]
	ldrsb	w11, [x1, #1]
	mul	w8, w9, w8
	ldrsb	w9, [x0, #2]
	ldrsb	w12, [x1, #2]
	madd	w8, w11, w10, w8
	ldrsb	w10, [x0, #3]
	ldrsb	w11, [x1, #3]
	madd	w8, w12, w9, w8
	ldrsb	w9, [x0, #4]
	ldrsb	w12, [x1, #4]
	madd	w8, w11, w10, w8
	ldrsb	w10, [x0, #5]
	ldrsb	w11, [x1, #5]
	madd	w8, w12, w9, w8
	ldrsb	w9, [x0, #6]
	ldrsb	w12, [x1, #6]
	madd	w8, w11, w10, w8
	ldrsb	w10, [x0, #7]
	ldrsb	w11, [x1, #7]
	madd	w8, w12, w9, w8
	ldrsb	w9, [x0, #8]
	ldrsb	w12, [x1, #8]
	madd	w8, w11, w10, w8
	ldrsb	w10, [x0, #9]
	ldrsb	w11, [x1, #9]
	madd	w8, w12, w9, w8
	ldrsb	w9, [x0, #10]
	ldrsb	w12, [x1, #10]
	madd	w8, w11, w10, w8
	ldrsb	w10, [x0, #11]
	ldrsb	w11, [x1, #11]
	madd	w8, w12, w9, w8
	ldrsb	w9, [x0, #12]
	ldrsb	w12, [x1, #12]
	madd	w8, w11, w10, w8
	ldrsb	w10, [x0, #13]
	ldrsb	w11, [x1, #13]
	madd	w8, w12, w9, w8
	ldrsb	w9, [x0, #14]
	ldrsb	w12, [x1, #14]
	madd	w8, w11, w10, w8
	ldrsb	w10, [x0, #15]
	ldrsb	w11, [x1, #15]
	madd	w8, w12, w9, w8
	madd	w0, w11, w10, w8
	ret
.Lfunc_end6:
	.size	dot8, .Lfunc_end6-dot8

	.globl	udot8
	.p2align	2
	.type	udot8,@function
udot8:
	ldrb	w8, [x0]
	ldrb	w9, [x1]
	ldrb	w10, [x0, #1]
	ldrb	w11, [x1, #1]
	mul	w8, w9, w8
	ldrb	w9, [x0, #2]
	ldrb	w12, [x1, #2]
	madd	w8, w11, w10, w8
	ldrb	w10, [x0, #3]
	ldrb	w11, [x1, #3]
	madd	w8, w12, w9, w8
	ldrb	w9, [x0, #4]
	ldrb	w12, [x1, #4]
	madd	w8, w11, w10, w8
	ldrb	w10, [x0, #5]
	ldrb	w11, [x1, #5]
	madd	w8, w12, w9, w8
	ldrb	w9, [x0, #6]
	ldrb	w12, [x1, #6]
	madd	w8, w11, w10, w8
	ldrb	w10, [x0, #7]
	ldrb	w11, [x1, #7]
	madd	w8, w12, w9, w8
	ldrb	w9, [x0, #8]
	ldrb	w12, [x1, #8]
	madd	w8, w11, w10, w8
	ldrb	w10, [x0, #9]
	ldrb	w11, [x1, #9]
	madd	w8, w12, w9, w8
	ldrb	w9, [x0, #10]
	ldrb	w12, [x1, #10]
	madd	w8, w11, w10, w8
	ldrb	w10, [x0, #11]
	ldrb	w11, [x1, #11]
	madd	w8, w12, w9, w8
	ldrb	w9, [x0, #12]
	ldrb	w12, [x1, #12]
	madd	w8, w11, w10, w8
	ldrb	w10, [x0, #13]
	ldrb	w11, [x1, #13]
	madd	w8, w12, w9, w8
	ldrb	w9, [x0, #14]
	ldrb	w12, [x1, #14]
	madd	w8, w11, w10, w8
	ldrb	w10, [x0, #15]
	ldrb	w11, [x1, #15]
	madd	w8, w12, w9, w8
	madd	w0, w11, w10, w8
	ret
.Lfunc_end7:
	.size	udot8, .Lfunc_end7-udot8

	.globl	scale
	.p2align	2
	.type	scale,@function
scale:
	ldrsh	w8, [x1]
	ldrsh	w9, [x1, #2]
	ldrsh	w10, [x1, #4]
	ldrsh	w11, [x1, #6]
	mul	w8, w8, w2
	mul	w9, w9, w2
	ldrsh	w12, [x1, #8]
	mul	w10, w10, w2
	ldrsh	w13, [x1, #10]
	mul	w11, w11, w2
	ldrsh	w14, [x1, #12]
	ldrsh	w15, [x1, #14]
	mul	w12, w12, w2
	stp	w8, w9, [x0]
	mul	w8, w13, w2
	mul	w9, w14, w2
	stp	w10, w11, [x0, #8]
	mul	w10, w15, w2
	stp	w12, w8, [x0, #16]
	stp	w9, w10, [x0, #24]
	ret
.Lfunc_end8:
	.size	scale, .Lfunc_end8-scale

	.globl	sra4
	.p2align	2
	.type	sra4,@function
sra4:
	ldp	w8, w9, [x1]
	ldp	w10, w11, [x1, #8]
	asr	w8, w8, #3
	asr	w9, w9, #3
	asr	w10, w10, #3
	asr	w11, w11, #3
	stp	w8, w9, [x0]
	stp	w10, w11, [x0, #8]
	ret
.Lfunc_end9:
	.size	sra4, .Lfunc_end9-sra4

	.globl	splat
	.p2align	2
	.type	splat,@function
splat:
	stp	w1, w1, [x0]
	stp	w1, w1, [x0, #8]
	ret
.Lfunc_end10:
	.size	splat, .Lfunc_end10-splat

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
