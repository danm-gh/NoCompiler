	.text
	.file	"pairs.c"
	.globl	sum
	.p2align	2
	.type	sum,@function
sum:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	xzr, [sp, #8]
	str	xzr, [sp]
	b	.LBB0_1
.LBB0_1:
	ldr	x8, [sp]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, ge
	tbnz	w8, #0, .LBB0_4
	b	.LBB0_2
.LBB0_2:
	ldr	x8, [sp, #24]
	ldr	x9, [sp]
	ldr	x9, [x8, x9, lsl #3]
	ldr	x8, [sp, #8]
	add	x8, x8, x9
	str	x8, [sp, #8]
	b	.LBB0_3
.LBB0_3:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB0_1
.LBB0_4:
	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
.Lfunc_end0:
	.size	sum, .Lfunc_end0-sum

	.globl	dot
	.p2align	2
	.type	dot,@function
dot:
	sub	sp, sp, #48
	str	x0, [sp, #40]
	str	x1, [sp, #32]
	str	x2, [sp, #24]
	str	xzr, [sp, #16]
	str	xzr, [sp, #8]
	b	.LBB1_1
.LBB1_1:
	ldr	x8, [sp, #8]
	ldr	x9, [sp, #24]
	subs	x8, x8, x9
	cset	w8, ge
	tbnz	w8, #0, .LBB1_4
	b	.LBB1_2
.LBB1_2:
	ldr	x8, [sp, #40]
	ldr	x9, [sp, #8]
	ldr	x8, [x8, x9, lsl #3]
	ldr	x9, [sp, #32]
	ldr	x10, [sp, #8]
	ldr	x9, [x9, x10, lsl #3]
	mul	x9, x8, x9
	ldr	x8, [sp, #16]
	add	x8, x8, x9
	str	x8, [sp, #16]
	b	.LBB1_3
.LBB1_3:
	ldr	x8, [sp, #8]
	add	x8, x8, #1
	str	x8, [sp, #8]
	b	.LBB1_1
.LBB1_4:
	ldr	x0, [sp, #16]
	add	sp, sp, #48
	ret
.Lfunc_end1:
	.size	dot, .Lfunc_end1-dot

	.globl	fill
	.p2align	2
	.type	fill,@function
fill:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	x2, [sp, #8]
	str	xzr, [sp]
	b	.LBB2_1
.LBB2_1:
	ldr	x8, [sp]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, ge
	tbnz	w8, #0, .LBB2_4
	b	.LBB2_2
.LBB2_2:
	ldr	x8, [sp, #8]
	ldr	x9, [sp, #24]
	ldr	x10, [sp]
	str	x8, [x9, x10, lsl #3]
	b	.LBB2_3
.LBB2_3:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB2_1
.LBB2_4:
	add	sp, sp, #32
	ret
.Lfunc_end2:
	.size	fill, .Lfunc_end2-fill

	.globl	absdiff
	.p2align	2
	.type	absdiff,@function
absdiff:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	ldr	x8, [sp, #24]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, le
	tbnz	w8, #0, .LBB3_2
	b	.LBB3_1
.LBB3_1:
	ldr	x8, [sp, #24]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	str	x8, [sp, #8]
	b	.LBB3_3
.LBB3_2:
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #24]
	subs	x8, x8, x9
	str	x8, [sp, #8]
	b	.LBB3_3
.LBB3_3:
	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
.Lfunc_end3:
	.size	absdiff, .Lfunc_end3-absdiff

	.globl	clamp
	.p2align	2
	.type	clamp,@function
clamp:
	sub	sp, sp, #32
	str	x0, [sp, #16]
	str	x1, [sp, #8]
	str	x2, [sp]
	ldr	x8, [sp, #16]
	ldr	x9, [sp, #8]
	subs	x8, x8, x9
	cset	w8, ge
	tbnz	w8, #0, .LBB4_2
	b	.LBB4_1
.LBB4_1:
	ldr	x8, [sp, #8]
	str	x8, [sp, #24]
	b	.LBB4_5
.LBB4_2:
	ldr	x8, [sp, #16]
	ldr	x9, [sp]
	subs	x8, x8, x9
	cset	w8, le
	tbnz	w8, #0, .LBB4_4
	b	.LBB4_3
.LBB4_3:
	ldr	x8, [sp]
	str	x8, [sp, #24]
	b	.LBB4_5
.LBB4_4:
	ldr	x8, [sp, #16]
	str	x8, [sp, #24]
	b	.LBB4_5
.LBB4_5:
	ldr	x0, [sp, #24]
	add	sp, sp, #32
	ret
.Lfunc_end4:
	.size	clamp, .Lfunc_end4-clamp

	.globl	sel
	.p2align	2
	.type	sel,@function
sel:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	x2, [sp, #8]
	ldr	x8, [sp, #24]
	subs	x8, x8, #0
	cset	w8, eq
	tbnz	w8, #0, .LBB5_2
	b	.LBB5_1
.LBB5_1:
	ldr	x8, [sp, #16]
	str	x8, [sp]
	b	.LBB5_3
.LBB5_2:
	ldr	x8, [sp, #8]
	str	x8, [sp]
	b	.LBB5_3
.LBB5_3:
	ldr	x0, [sp]
	add	sp, sp, #32
	ret
.Lfunc_end5:
	.size	sel, .Lfunc_end5-sel

	.globl	mul3add
	.p2align	2
	.type	mul3add,@function
mul3add:
	sub	sp, sp, #16
	str	x0, [sp, #8]
	str	x1, [sp]
	ldr	x9, [sp, #8]
	mov	x8, #3
	mul	x8, x8, x9
	ldr	x9, [sp]
	add	x0, x8, x9
	add	sp, sp, #16
	ret
.Lfunc_end6:
	.size	mul3add, .Lfunc_end6-mul3add

	.globl	isum
	.p2align	2
	.type	isum,@function
isum:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	w1, [sp, #20]
	str	wzr, [sp, #16]
	str	wzr, [sp, #12]
	b	.LBB7_1
.LBB7_1:
	ldr	w8, [sp, #12]
	ldr	w9, [sp, #20]
	subs	w8, w8, w9
	cset	w8, ge
	tbnz	w8, #0, .LBB7_4
	b	.LBB7_2
.LBB7_2:
	ldr	x8, [sp, #24]
	ldrsw	x9, [sp, #12]
	ldr	w9, [x8, x9, lsl #2]
	ldr	w8, [sp, #16]
	add	w8, w8, w9
	str	w8, [sp, #16]
	b	.LBB7_3
.LBB7_3:
	ldr	w8, [sp, #12]
	add	w8, w8, #1
	str	w8, [sp, #12]
	b	.LBB7_1
.LBB7_4:
	ldr	w0, [sp, #16]
	add	sp, sp, #32
	ret
.Lfunc_end7:
	.size	isum, .Lfunc_end7-isum

	.globl	count_lt
	.p2align	2
	.type	count_lt,@function
count_lt:
	sub	sp, sp, #48
	str	x0, [sp, #40]
	str	x1, [sp, #32]
	str	x2, [sp, #24]
	str	xzr, [sp, #16]
	str	xzr, [sp, #8]
	b	.LBB8_1
.LBB8_1:
	ldr	x8, [sp, #8]
	ldr	x9, [sp, #32]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB8_4
	b	.LBB8_2
.LBB8_2:
	ldr	x8, [sp, #40]
	ldr	x9, [sp, #8]
	ldr	x8, [x8, x9, lsl #3]
	ldr	x9, [sp, #24]
	subs	x8, x8, x9
	cset	w9, lt
	mov	w8, w9
	and	x9, x8, #0x1
	ldr	x8, [sp, #16]
	add	x8, x8, x9
	str	x8, [sp, #16]
	b	.LBB8_3
.LBB8_3:
	ldr	x8, [sp, #8]
	add	x8, x8, #1
	str	x8, [sp, #8]
	b	.LBB8_1
.LBB8_4:
	ldr	x0, [sp, #16]
	add	sp, sp, #48
	ret
.Lfunc_end8:
	.size	count_lt, .Lfunc_end8-count_lt

	.globl	bytesum
	.p2align	2
	.type	bytesum,@function
bytesum:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	wzr, [sp, #12]
	str	xzr, [sp]
	b	.LBB9_1
.LBB9_1:
	ldr	x8, [sp]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, hs
	tbnz	w8, #0, .LBB9_4
	b	.LBB9_2
.LBB9_2:
	ldr	x8, [sp, #24]
	ldr	x9, [sp]
	ldrb	w9, [x8, x9]
	ldr	w8, [sp, #12]
	add	w8, w8, w9
	str	w8, [sp, #12]
	b	.LBB9_3
.LBB9_3:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB9_1
.LBB9_4:
	ldr	w0, [sp, #12]
	add	sp, sp, #32
	ret
.Lfunc_end9:
	.size	bytesum, .Lfunc_end9-bytesum

	.globl	maxv
	.p2align	2
	.type	maxv,@function
maxv:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	ldr	x8, [sp, #24]
	ldr	x8, [x8]
	str	x8, [sp, #8]
	mov	x8, #1
	str	x8, [sp]
	b	.LBB10_1
.LBB10_1:
	ldr	x8, [sp]
	ldr	x9, [sp, #16]
	subs	x8, x8, x9
	cset	w8, ge
	tbnz	w8, #0, .LBB10_6
	b	.LBB10_2
.LBB10_2:
	ldr	x8, [sp, #24]
	ldr	x9, [sp]
	ldr	x8, [x8, x9, lsl #3]
	ldr	x9, [sp, #8]
	subs	x8, x8, x9
	cset	w8, le
	tbnz	w8, #0, .LBB10_4
	b	.LBB10_3
.LBB10_3:
	ldr	x8, [sp, #24]
	ldr	x9, [sp]
	ldr	x8, [x8, x9, lsl #3]
	str	x8, [sp, #8]
	b	.LBB10_4
.LBB10_4:
	b	.LBB10_5
.LBB10_5:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB10_1
.LBB10_6:
	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
.Lfunc_end10:
	.size	maxv, .Lfunc_end10-maxv

	.globl	copy
	.p2align	2
	.type	copy,@function
copy:
	sub	sp, sp, #32
	str	x0, [sp, #24]
	str	x1, [sp, #16]
	str	x2, [sp, #8]
	str	xzr, [sp]
	b	.LBB11_1
.LBB11_1:
	ldr	x8, [sp]
	ldr	x9, [sp, #8]
	subs	x8, x8, x9
	cset	w8, ge
	tbnz	w8, #0, .LBB11_4
	b	.LBB11_2
.LBB11_2:
	ldr	x8, [sp, #16]
	ldr	x9, [sp]
	ldr	x8, [x8, x9, lsl #3]
	ldr	x9, [sp, #24]
	ldr	x10, [sp]
	str	x8, [x9, x10, lsl #3]
	b	.LBB11_3
.LBB11_3:
	ldr	x8, [sp]
	add	x8, x8, #1
	str	x8, [sp]
	b	.LBB11_1
.LBB11_4:
	add	sp, sp, #32
	ret
.Lfunc_end11:
	.size	copy, .Lfunc_end11-copy

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
