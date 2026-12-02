	.text
	.file	"calls.c"
	.globl	sumsq
	.p2align	2
	.type	sumsq,@function
sumsq:
	mul	x8, x0, x0
	madd	x0, x1, x1, x8
	ret
.Lfunc_end0:
	.size	sumsq, .Lfunc_end0-sumsq

	.globl	addsq
	.p2align	2
	.type	addsq,@function
addsq:
	ldr	x8, [x0]
	madd	x8, x1, x1, x8
	add	x8, x8, #1
	str	x8, [x0]
	ret
.Lfunc_end1:
	.size	addsq, .Lfunc_end1-addsq

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
