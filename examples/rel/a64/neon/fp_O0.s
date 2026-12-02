	.text
	.file	"fp.c"
	.globl	axpy3
	.p2align	2
	.type	axpy3,@function
axpy3:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	x2, [sp, #8]
	str	d0, [sp]
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #8]
	add	x9, x9, #1
	ldr	d0, [x8, x9, lsl #3]
	ldr	d1, [sp]
	fmul	d0, d0, d1
	ldr	x8, [sp, #16]
	ldr	x10, [sp, #8]
	mov	x9, #2
	mul	x9, x9, x10
	ldr	d1, [x8, x9, lsl #3]
	fadd	d0, d0, d1
	ldr	x8, [sp, #24]
	str	d0, [x8]
	add	sp, sp, #32
	ret
.Lfunc_end0:
	.size	axpy3, .Lfunc_end0-axpy3

	.globl	sel
	.p2align	2
	.type	sel,@function
sel:
	sub	sp, sp, #64
	str	x0, [sp, #56]
	str	x1, [sp, #48]
	str	x2, [sp, #40]
	str	x3, [sp, #32]
	ldr	x8, [sp, #48]
	ldr	x9, [sp, #40]
	ldr	x8, [x8, x9, lsl #3]
	str	x8, [sp, #24]
	ldr	x8, [sp, #48]
	ldr	x9, [sp, #32]
	ldr	x8, [x8, x9, lsl #3]
	str	x8, [sp, #16]
	ldr	d0, [sp, #24]
	ldr	d1, [sp, #16]
	fcmp	d0, d1
	cset	w8, pl
	tbnz	w8, #0, .LBB1_2
	b	.LBB1_1
.LBB1_1:
	ldr	d0, [sp, #16]
	ldr	d1, [sp, #24]
	fsub	d0, d0, d1
	str	d0, [sp, #8]
	b	.LBB1_3
.LBB1_2:
	ldr	d0, [sp, #24]
	ldr	d1, [sp, #24]
	fadd	d0, d0, d1
	str	d0, [sp, #8]
	b	.LBB1_3
.LBB1_3:
	ldr	d0, [sp, #8]
	ldr	x8, [sp, #56]
	str	d0, [x8]
	add	sp, sp, #64
	ret
.Lfunc_end1:
	.size	sel, .Lfunc_end1-sel

	.globl	dbl
	.p2align	2
	.type	dbl,@function
dbl:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	x2, [sp, #8]
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #8]
	ldr	d0, [x8, x9, lsl #3]
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #8]
	ldr	d1, [x8, x9, lsl #3]
	fadd	d0, d0, d1
	ldr	x8, [sp, #24]
	str	d0, [x8]
	add	sp, sp, #32
	ret
.Lfunc_end2:
	.size	dbl, .Lfunc_end2-dbl

	.globl	twice
	.p2align	2
	.type	twice,@function
twice:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	x2, [sp, #8]
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #8]
	ldr	d0, [x8, x9, lsl #3]
	fmov	d1, #2.00000000
	fmul	d0, d0, d1
	ldr	x8, [sp, #24]
	str	d0, [x8]
	add	sp, sp, #32
	ret
.Lfunc_end3:
	.size	twice, .Lfunc_end3-twice

	.globl	fromint
	.p2align	2
	.type	fromint,@function
fromint:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	x2, [sp, #8]
	ldr	x8, [sp, #16]
	lsl	x8, x8, #2
	add	x8, x8, #1
	scvtf	d0, x8
	ldr	x8, [sp, #8]
	ldr	x9, [sp, #16]
	ldr	d1, [x8, x9, lsl #3]
	fdiv	d0, d0, d1
	ldr	x8, [sp, #24]
	str	d0, [x8]
	add	sp, sp, #32
	ret
.Lfunc_end4:
	.size	fromint, .Lfunc_end4-fromint

	.globl	toint
	.p2align	2
	.type	toint,@function
toint:
	sub	sp, sp, #16
	str	x0, [sp, #8]
	str	x1, [sp]
	ldr	x8, [sp, #8]
	ldr	x9, [sp]
	ldr	d0, [x8, x9, lsl #3]
	ldr	x8, [sp, #8]
	ldr	x9, [sp]
	add	x9, x9, #1
	ldr	d1, [x8, x9, lsl #3]
	fmul	d0, d0, d1
	fcvtzs	x8, d0
	ldr	x9, [sp]
	add	x0, x8, x9
	add	sp, sp, #16
	ret
.Lfunc_end5:
	.size	toint, .Lfunc_end5-toint

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
