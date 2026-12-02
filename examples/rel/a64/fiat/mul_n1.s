	.text
	.file	"mul.c"
	.globl	mul2
	.p2align	4
	.type	mul2,@function
mul2:
	ldp	x8, x9, [x2]
	ldp	x10, x11, [x1]
	umulh	x13, x8, x10
	mul	x12, x8, x10
	madd	x9, x9, x10, x13
	madd	x8, x11, x8, x9
	stp	x12, x8, [x0]
	ret
.Lfunc_end0:
	.size	mul2, .Lfunc_end0-mul2

	.globl	mulhi
	.p2align	4
	.type	mulhi,@function
mulhi:
	umulh	x0, x1, x0
	ret
.Lfunc_end1:
	.size	mulhi, .Lfunc_end1-mulhi

	.globl	madd3
	.p2align	4
	.type	madd3,@function
madd3:
	umulh	x8, x1, x0
	mul	x9, x1, x0
	adds	x9, x9, x2
	cinc	x8, x8, hs
	eor	x0, x8, x9
	ret
.Lfunc_end2:
	.size	madd3, .Lfunc_end2-madd3

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
