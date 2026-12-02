	.text
	.file	"fp.c"
	.globl	axpy3
	.p2align	2
	.type	axpy3,@function
axpy3:
	add	x9, x1, x2, lsl #3
	lsl	x8, x2, #4
	ldr	d2, [x9, #8]
	ldr	d1, [x1, x8]
	fmul	d0, d2, d0
	fadd	d0, d0, d1
	str	d0, [x0]
	ret
.Lfunc_end0:
	.size	axpy3, .Lfunc_end0-axpy3

	.globl	sel
	.p2align	2
	.type	sel,@function
sel:
	ldr	d0, [x1, x2, lsl #3]
	ldr	d1, [x1, x3, lsl #3]
	fadd	d3, d0, d0
	fsub	d2, d1, d0
	fcmp	d0, d1
	fcsel	d0, d2, d3, mi
	str	d0, [x0]
	ret
.Lfunc_end1:
	.size	sel, .Lfunc_end1-sel

	.globl	dbl
	.p2align	2
	.type	dbl,@function
dbl:
	ldr	d0, [x1, x2, lsl #3]
	fadd	d0, d0, d0
	str	d0, [x0]
	ret
.Lfunc_end2:
	.size	dbl, .Lfunc_end2-dbl

	.globl	twice
	.p2align	2
	.type	twice,@function
twice:
	ldr	d0, [x1, x2, lsl #3]
	fadd	d0, d0, d0
	str	d0, [x0]
	ret
.Lfunc_end3:
	.size	twice, .Lfunc_end3-twice

	.globl	fromint
	.p2align	2
	.type	fromint,@function
fromint:
	mov	w8, #1
	ldr	d1, [x2, x1, lsl #3]
	bfi	x8, x1, #2, #62
	scvtf	d0, x8
	fdiv	d0, d0, d1
	str	d0, [x0]
	ret
.Lfunc_end4:
	.size	fromint, .Lfunc_end4-fromint

	.globl	toint
	.p2align	2
	.type	toint,@function
toint:
	add	x8, x0, x1, lsl #3
	ldp	d0, d1, [x8]
	fmul	d0, d0, d1
	fcvtzs	x8, d0
	add	x0, x8, x1
	ret
.Lfunc_end5:
	.size	toint, .Lfunc_end5-toint

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
