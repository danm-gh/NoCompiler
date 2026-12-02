	.text
	.file	"pairs.c"
	.globl	sum
	.p2align	4
	.type	sum,@function
sum:
	subs	x10, x1, #1
	b.lt	.LBB0_3
	mov	x8, x0
	and	x9, x1, #0x3
	cmp	x10, #3
	b.hs	.LBB0_4
	mov	x10, xzr
	mov	x0, xzr
	b	.LBB0_6
.LBB0_3:
	mov	x0, xzr
	ret
.LBB0_4:
	mov	x10, xzr
	mov	x0, xzr
	and	x11, x1, #0xfffffffffffffffc
	.p2align	5, 0x0, 16
.LBB0_5:
	add	x12, x8, x10, lsl #3
	add	x10, x10, #4
	cmp	x11, x10
	ldp	x13, x14, [x12]
	add	x13, x13, x0
	add	x13, x14, x13
	ldp	x14, x12, [x12, #16]
	add	x13, x14, x13
	add	x0, x12, x13
	b.ne	.LBB0_5
.LBB0_6:
	cbz	x9, .LBB0_9
	add	x8, x8, x10, lsl #3
	.p2align	5, 0x0, 16
.LBB0_8:
	ldr	x10, [x8], #8
	subs	x9, x9, #1
	add	x0, x10, x0
	b.ne	.LBB0_8
.LBB0_9:
	ret
.Lfunc_end0:
	.size	sum, .Lfunc_end0-sum

	.globl	dot
	.p2align	4
	.type	dot,@function
dot:
	cmp	x2, #1
	b.lt	.LBB1_3
	cmp	x2, #1
	b.ne	.LBB1_4
	mov	x9, xzr
	mov	x8, xzr
	b	.LBB1_6
.LBB1_3:
	mov	x0, xzr
	ret
.LBB1_4:
	mov	x9, xzr
	mov	x8, xzr
	and	x10, x2, #0xfffffffffffffffe
	.p2align	5, 0x0, 16
.LBB1_5:
	lsl	x11, x9, #3
	add	x9, x9, #2
	add	x12, x0, x11
	add	x11, x1, x11
	ldp	x13, x12, [x12]
	ldp	x14, x11, [x11]
	cmp	x10, x9
	madd	x8, x14, x13, x8
	madd	x8, x11, x12, x8
	b.ne	.LBB1_5
.LBB1_6:
	tbz	w2, #0, .LBB1_8
	lsl	x9, x9, #3
	ldr	x10, [x0, x9]
	ldr	x9, [x1, x9]
	madd	x8, x9, x10, x8
.LBB1_8:
	mov	x0, x8
	ret
.Lfunc_end1:
	.size	dot, .Lfunc_end1-dot

	.globl	fill
	.p2align	4
	.type	fill,@function
fill:
	subs	x9, x1, #1
	b.lt	.LBB2_8
	and	x8, x1, #0x3
	cmp	x9, #3
	b.hs	.LBB2_3
	mov	x9, xzr
	b	.LBB2_5
.LBB2_3:
	mov	x9, xzr
	and	x10, x1, #0xfffffffffffffffc
	.p2align	5, 0x0, 16
.LBB2_4:
	add	x11, x0, x9, lsl #3
	add	x9, x9, #4
	cmp	x10, x9
	stp	x2, x2, [x11]
	stp	x2, x2, [x11, #16]
	b.ne	.LBB2_4
.LBB2_5:
	cbz	x8, .LBB2_8
	add	x9, x0, x9, lsl #3
	.p2align	5, 0x0, 16
.LBB2_7:
	subs	x8, x8, #1
	str	x2, [x9], #8
	b.ne	.LBB2_7
.LBB2_8:
	ret
.Lfunc_end2:
	.size	fill, .Lfunc_end2-fill

	.globl	absdiff
	.p2align	4
	.type	absdiff,@function
absdiff:
	sub	x8, x1, x0
	subs	x9, x0, x1
	csel	x0, x9, x8, gt
	ret
.Lfunc_end3:
	.size	absdiff, .Lfunc_end3-absdiff

	.globl	clamp
	.p2align	4
	.type	clamp,@function
clamp:
	cmp	x0, x2
	csel	x8, x0, x2, lt
	cmp	x0, x1
	csel	x0, x1, x8, lt
	ret
.Lfunc_end4:
	.size	clamp, .Lfunc_end4-clamp

	.globl	sel
	.p2align	4
	.type	sel,@function
sel:
	cmp	x0, #0
	csel	x0, x2, x1, eq
	ret
.Lfunc_end5:
	.size	sel, .Lfunc_end5-sel

	.globl	mul3add
	.p2align	4
	.type	mul3add,@function
mul3add:
	add	x8, x0, x0, lsl #1
	add	x0, x8, x1
	ret
.Lfunc_end6:
	.size	mul3add, .Lfunc_end6-mul3add

	.globl	isum
	.p2align	4
	.type	isum,@function
isum:
	cmp	w1, #1
	b.lt	.LBB7_3
	mov	w11, w1
	mov	x8, x0
	sub	x10, x11, #1
	and	x9, x11, #0x3
	cmp	x10, #3
	b.hs	.LBB7_4
	mov	x10, xzr
	mov	w0, wzr
	b	.LBB7_6
.LBB7_3:
	mov	w0, wzr
	ret
.LBB7_4:
	mov	x10, xzr
	mov	w0, wzr
	and	x11, x11, #0xfffffffc
	.p2align	5, 0x0, 16
.LBB7_5:
	add	x12, x8, x10, lsl #2
	add	x10, x10, #4
	cmp	x11, x10
	ldp	w13, w14, [x12]
	add	w13, w13, w0
	add	w13, w14, w13
	ldp	w14, w12, [x12, #8]
	add	w13, w14, w13
	add	w0, w12, w13
	b.ne	.LBB7_5
.LBB7_6:
	cbz	x9, .LBB7_9
	add	x8, x8, x10, lsl #2
	.p2align	5, 0x0, 16
.LBB7_8:
	ldr	w10, [x8], #4
	subs	x9, x9, #1
	add	w0, w10, w0
	b.ne	.LBB7_8
.LBB7_9:
	ret
.Lfunc_end7:
	.size	isum, .Lfunc_end7-isum

	.globl	count_lt
	.p2align	4
	.type	count_lt,@function
count_lt:
	cbz	x1, .LBB8_3
	cmp	x1, #1
	b.ne	.LBB8_4
	mov	x9, xzr
	mov	x8, xzr
	b	.LBB8_6
.LBB8_3:
	mov	x0, xzr
	ret
.LBB8_4:
	mov	x9, xzr
	mov	x8, xzr
	and	x10, x1, #0xfffffffffffffffe
	.p2align	5, 0x0, 16
.LBB8_5:
	add	x11, x0, x9, lsl #3
	add	x9, x9, #2
	ldp	x12, x11, [x11]
	cmp	x12, x2
	cinc	x8, x8, lt
	cmp	x11, x2
	cinc	x8, x8, lt
	cmp	x10, x9
	b.ne	.LBB8_5
.LBB8_6:
	tbz	w1, #0, .LBB8_8
	ldr	x9, [x0, x9, lsl #3]
	cmp	x9, x2
	cinc	x8, x8, lt
.LBB8_8:
	mov	x0, x8
	ret
.Lfunc_end8:
	.size	count_lt, .Lfunc_end8-count_lt

	.globl	bytesum
	.p2align	4
	.type	bytesum,@function
bytesum:
	cbz	x1, .LBB9_3
	sub	x10, x1, #1
	mov	x8, x0
	and	x9, x1, #0x3
	cmp	x10, #3
	b.hs	.LBB9_4
	mov	x10, xzr
	mov	w0, wzr
	b	.LBB9_6
.LBB9_3:
	mov	w0, wzr
	ret
.LBB9_4:
	mov	x10, xzr
	mov	w0, wzr
	and	x11, x1, #0xfffffffffffffffc
	.p2align	5, 0x0, 16
.LBB9_5:
	add	x12, x8, x10
	add	x10, x10, #4
	ldrb	w13, [x12]
	ldrb	w14, [x12, #1]
	cmp	x11, x10
	add	w13, w0, w13
	add	w13, w13, w14
	ldrb	w14, [x12, #2]
	ldrb	w12, [x12, #3]
	add	w13, w13, w14
	add	w0, w13, w12
	b.ne	.LBB9_5
.LBB9_6:
	cbz	x9, .LBB9_9
	add	x8, x8, x10
	.p2align	5, 0x0, 16
.LBB9_8:
	ldrb	w10, [x8], #1
	subs	x9, x9, #1
	add	w0, w0, w10
	b.ne	.LBB9_8
.LBB9_9:
	ret
.Lfunc_end9:
	.size	bytesum, .Lfunc_end9-bytesum

	.globl	maxv
	.p2align	4
	.type	maxv,@function
maxv:
	mov	x8, x0
	ldr	x0, [x0]
	cmp	x1, #2
	b.lt	.LBB10_7
	sub	x9, x1, #1
	cmp	x1, #2
	b.ne	.LBB10_3
	mov	w10, #1
	tbnz	w9, #0, .LBB10_6
	b	.LBB10_7
.LBB10_3:
	mov	x12, xzr
	and	x10, x9, #0xfffffffffffffffe
	.p2align	5, 0x0, 16
.LBB10_4:
	mov	x11, x12
	add	x12, x8, x12, lsl #3
	ldp	x13, x12, [x12, #8]
	cmp	x13, x0
	csel	x13, x13, x0, gt
	cmp	x12, x13
	csel	x0, x12, x13, gt
	add	x12, x11, #2
	cmp	x10, x12
	b.ne	.LBB10_4
	add	x10, x11, #3
	tbz	w9, #0, .LBB10_7
.LBB10_6:
	ldr	x8, [x8, x10, lsl #3]
	cmp	x8, x0
	csel	x0, x8, x0, gt
.LBB10_7:
	ret
.Lfunc_end10:
	.size	maxv, .Lfunc_end10-maxv

	.globl	copy
	.p2align	4
	.type	copy,@function
copy:
	subs	x9, x2, #1
	b.lt	.LBB11_8
	and	x8, x2, #0x3
	cmp	x9, #3
	b.hs	.LBB11_3
	mov	x9, xzr
	b	.LBB11_5
.LBB11_3:
	mov	x9, xzr
	and	x10, x2, #0xfffffffffffffffc
	add	x11, x0, #16
	add	x12, x1, #16
	.p2align	5, 0x0, 16
.LBB11_4:
	ldur	x13, [x12, #-16]
	add	x9, x9, #4
	cmp	x10, x9
	stur	x13, [x11, #-16]
	ldur	x13, [x12, #-8]
	stur	x13, [x11, #-8]
	ldr	x13, [x12]
	str	x13, [x11]
	ldr	x13, [x12, #8]
	add	x12, x12, #32
	str	x13, [x11, #8]
	add	x11, x11, #32
	b.ne	.LBB11_4
.LBB11_5:
	cbz	x8, .LBB11_8
	lsl	x10, x9, #3
	add	x9, x0, x10
	add	x10, x1, x10
	.p2align	5, 0x0, 16
.LBB11_7:
	ldr	x11, [x10], #8
	subs	x8, x8, #1
	str	x11, [x9], #8
	b.ne	.LBB11_7
.LBB11_8:
	ret
.Lfunc_end11:
	.size	copy, .Lfunc_end11-copy

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
