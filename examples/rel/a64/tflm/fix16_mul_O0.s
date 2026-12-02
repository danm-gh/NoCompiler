	.text
	.file	"fix16_mul.c"
	.globl	fix16_mul
	.p2align	2
	.type	fix16_mul,@function
fix16_mul:
	sub	sp, sp, #32
	str	w0, [sp, #24]
	str	w1, [sp, #20]
	ldrsw	x8, [sp, #24]
	ldrsw	x9, [sp, #20]
	mul	x8, x8, x9
	str	x8, [sp, #8]
	ldr	x8, [sp, #8]
	asr	x8, x8, #47
	str	w8, [sp, #4]
	ldr	x8, [sp, #8]
	tbz	x8, #63, .LBB0_4
	b	.LBB0_1
.LBB0_1:
	ldr	w8, [sp, #4]
	adds	w8, w8, #1
	b.eq	.LBB0_3
	b	.LBB0_2
.LBB0_2:
	mov	w8, #-2147483648
	str	w8, [sp, #28]
	b	.LBB0_8
.LBB0_3:
	ldr	x8, [sp, #8]
	subs	x8, x8, #1
	str	x8, [sp, #8]
	b	.LBB0_7
.LBB0_4:
	ldr	w8, [sp, #4]
	cbz	w8, .LBB0_6
	b	.LBB0_5
.LBB0_5:
	mov	w8, #-2147483648
	str	w8, [sp, #28]
	b	.LBB0_8
.LBB0_6:
	b	.LBB0_7
.LBB0_7:
	ldr	x8, [sp, #8]
	lsr	x8, x8, #16
	str	w8, [sp]
	ldr	x8, [sp, #8]
	ubfx	x9, x8, #15, #1
	ldr	w8, [sp]
	add	w8, w8, w9
	str	w8, [sp]
	ldr	w8, [sp]
	str	w8, [sp, #28]
	b	.LBB0_8
.LBB0_8:
	ldr	w0, [sp, #28]
	add	sp, sp, #32
	ret
.Lfunc_end0:
	.size	fix16_mul, .Lfunc_end0-fix16_mul

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
