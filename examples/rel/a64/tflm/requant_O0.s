	.text
	.file	"requant.c"
	.globl	MultiplyByQuantizedMultiplier
	.p2align	2
	.type	MultiplyByQuantizedMultiplier,@function
MultiplyByQuantizedMultiplier:
	sub	sp, sp, #48
	str	x30, [sp, #32]
	str	w0, [sp, #28]
	str	w1, [sp, #24]
	str	w2, [sp, #20]
	ldr	w8, [sp, #20]
	subs	w8, w8, #1
	b.lt	.LBB0_2
	b	.LBB0_1
.LBB0_1:
	ldr	w8, [sp, #20]
	str	w8, [sp, #4]
	b	.LBB0_3
.LBB0_2:
	mov	w8, wzr
	str	w8, [sp, #4]
	b	.LBB0_3
.LBB0_3:
	ldr	w8, [sp, #4]
	str	w8, [sp, #16]
	ldr	w8, [sp, #20]
	subs	w8, w8, #1
	b.lt	.LBB0_5
	b	.LBB0_4
.LBB0_4:
	mov	w8, wzr
	str	w8, [sp]
	b	.LBB0_6
.LBB0_5:
	ldr	w9, [sp, #20]
	mov	w8, wzr
	subs	w8, w8, w9
	str	w8, [sp]
	b	.LBB0_6
.LBB0_6:
	ldr	w8, [sp]
	str	w8, [sp, #12]
	ldr	w8, [sp, #16]
	mov	w0, w8
	mov	w9, w0
	mov	w8, #1
	lsl	w8, w8, w9
	str	w8, [sp, #8]
	ldr	w8, [sp, #28]
	ldr	w9, [sp, #8]
	mul	w0, w8, w9
	ldr	w1, [sp, #24]
	bl	saturating_rounding_doubling_high_mul
	ldr	w1, [sp, #12]
	bl	rounding_divide_by_pot
	ldr	x30, [sp, #32]
	add	sp, sp, #48
	ret
.Lfunc_end0:
	.size	MultiplyByQuantizedMultiplier, .Lfunc_end0-MultiplyByQuantizedMultiplier

	.p2align	2
	.type	rounding_divide_by_pot,@function
rounding_divide_by_pot:
	sub	sp, sp, #32
	str	w0, [sp, #28]
	str	w1, [sp, #24]
	ldr	w8, [sp, #24]
	mov	w9, w8
	mov	w8, #1
	lsl	x8, x8, x9
	subs	w8, w8, #1
	str	w8, [sp, #20]
	ldr	w8, [sp, #28]
	ldr	w9, [sp, #20]
	and	w8, w8, w9
	str	w8, [sp, #16]
	ldr	w8, [sp, #20]
	asr	w8, w8, #1
	ldr	w9, [sp, #28]
	add	w8, w8, w9, lsr #31
	str	w8, [sp, #12]
	ldr	w8, [sp, #28]
	ldr	w9, [sp, #24]
	mov	w0, w9
	mov	w9, w0
	asr	w8, w8, w9
	ldr	w9, [sp, #16]
	ldr	w10, [sp, #12]
	subs	w9, w9, w10
	cinc	w0, w8, gt
	add	sp, sp, #32
	ret
.Lfunc_end1:
	.size	rounding_divide_by_pot, .Lfunc_end1-rounding_divide_by_pot

	.p2align	2
	.type	saturating_rounding_doubling_high_mul,@function
saturating_rounding_doubling_high_mul:
	sub	sp, sp, #64
	str	w0, [sp, #60]
	str	w1, [sp, #56]
	ldr	w9, [sp, #60]
	ldr	w10, [sp, #56]
	mov	w8, wzr
	subs	w9, w9, w10
	str	w8, [sp, #12]
	b.ne	.LBB2_2
	b	.LBB2_1
.LBB2_1:
	ldr	w8, [sp, #60]
	mov	w9, #-2147483648
	subs	w8, w8, w9
	cset	w8, eq
	str	w8, [sp, #12]
	b	.LBB2_2
.LBB2_2:
	ldr	w8, [sp, #12]
	and	w8, w8, #0x1
	strb	w8, [sp, #52]
	ldrsw	x8, [sp, #60]
	str	x8, [sp, #40]
	ldrsw	x8, [sp, #56]
	str	x8, [sp, #32]
	ldr	x8, [sp, #40]
	ldr	x9, [sp, #32]
	mul	x8, x8, x9
	str	x8, [sp, #24]
	ldr	x8, [sp, #24]
	subs	x8, x8, #0
	mov	w9, #-1073741823
	mov	w8, #1073741824
	csel	w8, w8, w9, ge
	str	w8, [sp, #20]
	ldr	x8, [sp, #24]
	ldrsw	x9, [sp, #20]
	add	x9, x8, x9
	mov	w8, #2147483647
	add	x8, x9, x8
	subs	x10, x9, #0
	csel	x8, x8, x9, lt
	lsr	x8, x8, #31
	str	w8, [sp, #16]
	ldrb	w8, [sp, #52]
	tbz	w8, #0, .LBB2_4
	b	.LBB2_3
.LBB2_3:
	mov	w0, #2147483647
	str	w0, [sp, #8]
	b	.LBB2_5
.LBB2_4:
	ldr	w0, [sp, #16]
	str	w0, [sp, #8]
	b	.LBB2_5
.LBB2_5:
	ldr	w0, [sp, #8]
	add	sp, sp, #64
	ret
.Lfunc_end2:
	.size	saturating_rounding_doubling_high_mul, .Lfunc_end2-saturating_rounding_doubling_high_mul

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
	.addrsig_sym rounding_divide_by_pot
	.addrsig_sym saturating_rounding_doubling_high_mul
