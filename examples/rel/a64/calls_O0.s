	.text
	.file	"calls.c"
	.globl	sumsq
	.p2align	2
	.type	sumsq,@function
sumsq:
	sub	sp, sp, #48
	str	x30, [sp, #32]
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	ldr	x0, [sp, #24]
	bl	sq
	str	x0, [sp, #8]
	ldr	x0, [sp, #16]
	bl	sq
	mov	x8, x0
	ldr	x0, [sp, #8]
	add	x0, x0, x8
	ldr	x30, [sp, #32]
	add	sp, sp, #48
	ret
.Lfunc_end0:
	.size	sumsq, .Lfunc_end0-sumsq

	.p2align	2
	.type	sq,@function
sq:
	sub	sp, sp, #16
	str	x0, [sp, #8]
	ldr	x8, [sp, #8]
	mul	x0, x8, x8
	add	sp, sp, #16
	ret
.Lfunc_end1:
	.size	sq, .Lfunc_end1-sq

	.globl	addsq
	.p2align	2
	.type	addsq,@function
addsq:
	sub	sp, sp, #48
	str	x30, [sp, #32]
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	ldr	x8, [sp, #24]
	str	x8, [sp, #8]
	ldr	x0, [sp, #16]
	bl	sq
	mov	x1, x0
	ldr	x0, [sp, #8]
	bl	acc
	ldr	x0, [sp, #24]
	mov	w8, #1
	mov	w1, w8
	bl	acc
	ldr	x30, [sp, #32]
	add	sp, sp, #48
	ret
.Lfunc_end2:
	.size	addsq, .Lfunc_end2-addsq

	.p2align	2
	.type	acc,@function
acc:
	sub	sp, sp, #16
	str	x0, [sp, #8]
	str	x1, [sp]
	ldr	x10, [sp]
	ldr	x9, [sp, #8]
	ldr	x8, [x9]
	add	x8, x8, x10
	str	x8, [x9]
	add	sp, sp, #16
	ret
.Lfunc_end3:
	.size	acc, .Lfunc_end3-acc

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
	.addrsig_sym sq
	.addrsig_sym acc
