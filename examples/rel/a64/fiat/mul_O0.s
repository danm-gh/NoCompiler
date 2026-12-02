	.text
	.file	"mul.c"
	.globl	mul2
	.p2align	2
	.type	mul2,@function
mul2:
	sub	sp, sp, #64
	str	x0, [sp, #56]
	str	x1, [sp, #48]
	str	x2, [sp, #40]
	ldr	x8, [sp, #48]
	ldr	x9, [x8]
	ldr	x8, [sp, #40]
	ldr	x10, [x8]
	mul	x8, x9, x10
	umulh	x9, x9, x10
	str	x9, [sp, #24]
	str	x8, [sp, #16]
	ldr	x11, [sp, #48]
	ldr	x9, [x11]
	ldr	x10, [sp, #40]
	ldr	x12, [x10, #8]
	umulh	x8, x9, x12
	mul	x9, x9, x12
	ldr	x11, [x11, #8]
	ldr	x12, [x10]
	umulh	x10, x11, x12
	mul	x11, x11, x12
	adds	x9, x9, x11
	adc	x8, x8, x10
	ldr	x10, [sp, #24]
	adds	x9, x9, x10
	cinc	x8, x8, hs
	str	x9, [sp]
	str	x8, [sp, #8]
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #56]
	str	x8, [x9]
	ldr	x8, [sp]
	ldr	x9, [sp, #56]
	str	x8, [x9, #8]
	add	sp, sp, #64
	ret
.Lfunc_end0:
	.size	mul2, .Lfunc_end0-mul2

	.globl	mulhi
	.p2align	2
	.type	mulhi,@function
mulhi:
	sub	sp, sp, #16
	str	x0, [sp, #8]
	str	x1, [sp]
	ldr	x8, [sp, #8]
	ldr	x9, [sp]
	umulh	x0, x8, x9
	add	sp, sp, #16
	ret
.Lfunc_end1:
	.size	mulhi, .Lfunc_end1-mulhi

	.globl	madd3
	.p2align	2
	.type	madd3,@function
madd3:
	sub	sp, sp, #48
	str	x0, [sp, #40]
	str	x1, [sp, #32]
	str	x2, [sp, #24]
	ldr	x9, [sp, #40]
	ldr	x10, [sp, #32]
	umulh	x8, x9, x10
	mul	x9, x9, x10
	ldr	x10, [sp, #24]
	adds	x9, x9, x10
	cinc	x8, x8, hs
	str	x9, [sp]
	str	x8, [sp, #8]
	ldr	x9, [sp]
	ldr	x8, [sp, #8]
	eor	x0, x8, x9
	add	sp, sp, #48
	ret
.Lfunc_end2:
	.size	madd3, .Lfunc_end2-madd3

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
