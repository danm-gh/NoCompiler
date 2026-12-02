	.text
	.file	"pairs.c"
	.globl	sum
	.p2align	4
	.type	sum,@function
sum:
	subs	x10, x1, #1
	b.lt	.LBB0_4
	mov	x8, x0
	and	x9, x1, #0x3
	cmp	x10, #3
	b.hs	.LBB0_5
	mov	x10, xzr
	mov	x0, xzr
	cbnz	x9, .LBB0_8
.LBB0_3:
	ret
.LBB0_4:
	mov	x0, xzr
	ret
.LBB0_5:
	and	x11, x1, #0xfffffffffffffffc
	mov	x10, xzr
	mov	x0, xzr
	neg	x11, x11
	add	x12, x8, #16
	.p2align	4, 0x0, 8
.LBB0_6:
	ldp	x13, x14, [x12, #-16]
	sub	x10, x10, #4
	ldp	x15, x16, [x12], #32
	cmp	x11, x10
	add	x13, x13, x0
	add	x13, x14, x13
	add	x13, x15, x13
	add	x0, x16, x13
	b.ne	.LBB0_6
	neg	x10, x10
	cbz	x9, .LBB0_3
.LBB0_8:
	ldr	x11, [x8, x10, lsl #3]
	cmp	x9, #1
	add	x0, x11, x0
	b.eq	.LBB0_3
	add	x8, x8, x10, lsl #3
	cmp	x9, #2
	ldr	x10, [x8, #8]
	add	x0, x10, x0
	b.eq	.LBB0_3
	ldr	x8, [x8, #16]
	add	x0, x8, x0
	ret
.Lfunc_end0:
	.size	sum, .Lfunc_end0-sum

	.globl	dot
	.p2align	4
	.type	dot,@function
dot:
	subs	x8, x2, #1
	b.lt	.LBB1_4
	and	x9, x2, #0x3
	cmp	x8, #3
	b.hs	.LBB1_5
	mov	x10, xzr
	mov	x8, xzr
	cbnz	x9, .LBB1_8
.LBB1_3:
	mov	x0, x8
	ret
.LBB1_4:
	mov	x0, xzr
	ret
.LBB1_5:
	and	x11, x2, #0xfffffffffffffffc
	mov	x10, xzr
	mov	x8, xzr
	neg	x11, x11
	add	x12, x1, #16
	add	x13, x0, #16
	.p2align	4, 0x0, 8
.LBB1_6:
	ldp	x14, x17, [x12, #-16]
	sub	x10, x10, #4
	ldp	x15, x16, [x13, #-16]
	cmp	x11, x10
	madd	x8, x14, x15, x8
	ldp	x14, x15, [x13], #32
	madd	x8, x17, x16, x8
	ldp	x18, x16, [x12], #32
	madd	x8, x18, x14, x8
	madd	x8, x16, x15, x8
	b.ne	.LBB1_6
	neg	x10, x10
	cbz	x9, .LBB1_3
.LBB1_8:
	lsl	x10, x10, #3
	cmp	x9, #1
	ldr	x11, [x0, x10]
	ldr	x12, [x1, x10]
	madd	x8, x12, x11, x8
	b.eq	.LBB1_3
	add	x11, x10, #8
	cmp	x9, #2
	ldr	x12, [x0, x11]
	ldr	x11, [x1, x11]
	madd	x8, x11, x12, x8
	b.eq	.LBB1_3
	add	x9, x10, #16
	ldr	x10, [x0, x9]
	ldr	x9, [x1, x9]
	madd	x8, x9, x10, x8
	mov	x0, x8
	ret
.Lfunc_end1:
	.size	dot, .Lfunc_end1-dot

	.globl	fill
	.p2align	4
	.type	fill,@function
fill:
	subs	x9, x1, #1
	b.lt	.LBB2_3
	and	x8, x1, #0x3
	cmp	x9, #3
	b.hs	.LBB2_4
	mov	x9, xzr
	cbnz	x8, .LBB2_7
.LBB2_3:
	ret
.LBB2_4:
	and	x10, x1, #0xfffffffffffffffc
	mov	x9, xzr
	neg	x10, x10
	add	x11, x0, #16
	.p2align	4, 0x0, 8
.LBB2_5:
	sub	x9, x9, #4
	stp	x2, x2, [x11, #-16]
	cmp	x10, x9
	stp	x2, x2, [x11], #32
	b.ne	.LBB2_5
	neg	x9, x9
	cbz	x8, .LBB2_3
.LBB2_7:
	cmp	x8, #1
	str	x2, [x0, x9, lsl #3]
	b.eq	.LBB2_3
	add	x9, x0, x9, lsl #3
	cmp	x8, #2
	str	x2, [x9, #8]
	b.eq	.LBB2_3
	str	x2, [x9, #16]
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
	b.lt	.LBB7_4
	mov	w11, w1
	and	x9, x11, #0x3
	sub	x8, x11, #1
	cmp	x8, #3
	b.hs	.LBB7_5
	mov	x10, xzr
	mov	w8, wzr
	cbnz	x9, .LBB7_8
.LBB7_3:
	mov	w0, w8
	ret
.LBB7_4:
	mov	w0, wzr
	ret
.LBB7_5:
	and	x11, x11, #0xfffffffc
	mov	x10, xzr
	mov	w8, wzr
	neg	x11, x11
	add	x12, x0, #8
	.p2align	4, 0x0, 8
.LBB7_6:
	ldp	w13, w14, [x12, #-8]
	sub	x10, x10, #4
	ldp	w15, w16, [x12], #16
	cmp	x11, x10
	add	w8, w13, w8
	add	w8, w14, w8
	add	w8, w15, w8
	add	w8, w16, w8
	b.ne	.LBB7_6
	neg	x10, x10
	cbz	x9, .LBB7_3
.LBB7_8:
	ldr	w11, [x0, x10, lsl #2]
	cmp	x9, #1
	add	w8, w11, w8
	b.eq	.LBB7_3
	add	x10, x0, x10, lsl #2
	cmp	x9, #2
	ldr	w11, [x10, #4]
	add	w8, w11, w8
	b.eq	.LBB7_3
	ldr	w9, [x10, #8]
	add	w8, w9, w8
	mov	w0, w8
	ret
.Lfunc_end7:
	.size	isum, .Lfunc_end7-isum

	.globl	count_lt
	.p2align	4
	.type	count_lt,@function
count_lt:
	cbz	x1, .LBB8_4
	mov	x8, x0
	and	x9, x1, #0x3
	sub	x10, x1, #1
	cmp	x10, #3
	b.hs	.LBB8_5
	mov	x10, xzr
	mov	x0, xzr
	cbnz	x9, .LBB8_8
.LBB8_3:
	ret
.LBB8_4:
	mov	x0, xzr
	ret
.LBB8_5:
	and	x11, x1, #0xfffffffffffffffc
	mov	x10, xzr
	mov	x0, xzr
	neg	x11, x11
	add	x12, x8, #16
	.p2align	4, 0x0, 8
.LBB8_6:
	ldp	x13, x14, [x12, #-16]
	sub	x10, x10, #4
	ldp	x15, x16, [x12], #32
	cmp	x13, x2
	cinc	x13, x0, lt
	cmp	x14, x2
	cinc	x13, x13, lt
	cmp	x15, x2
	cinc	x13, x13, lt
	cmp	x16, x2
	cinc	x0, x13, lt
	cmp	x11, x10
	b.ne	.LBB8_6
	neg	x10, x10
	cbz	x9, .LBB8_3
.LBB8_8:
	ldr	x11, [x8, x10, lsl #3]
	cmp	x11, x2
	cinc	x0, x0, lt
	cmp	x9, #1
	b.eq	.LBB8_3
	add	x8, x8, x10, lsl #3
	ldr	x10, [x8, #8]
	cmp	x10, x2
	cinc	x0, x0, lt
	cmp	x9, #2
	b.eq	.LBB8_3
	ldr	x8, [x8, #16]
	cmp	x8, x2
	cinc	x0, x0, lt
	ret
.Lfunc_end8:
	.size	count_lt, .Lfunc_end8-count_lt

	.globl	bytesum
	.p2align	4
	.type	bytesum,@function
bytesum:
	cbz	x1, .LBB9_3
	and	x9, x1, #0x3
	sub	x8, x1, #1
	cmp	x8, #3
	b.hs	.LBB9_4
	mov	x10, xzr
	mov	w8, wzr
	b	.LBB9_6
.LBB9_3:
	mov	w0, wzr
	ret
.LBB9_4:
	mov	x10, xzr
	mov	w8, wzr
	and	x11, x1, #0xfffffffffffffffc
	.p2align	4, 0x0, 8
.LBB9_5:
	add	x12, x0, x10
	add	x10, x10, #4
	cmp	x11, x10
	ldrb	w13, [x12]
	ldrb	w14, [x12, #1]
	ldrb	w15, [x12, #2]
	ldrb	w12, [x12, #3]
	add	w8, w8, w13
	add	w8, w8, w14
	add	w8, w8, w15
	add	w8, w8, w12
	b.ne	.LBB9_5
.LBB9_6:
	cbz	x9, .LBB9_10
	ldrb	w11, [x0, x10]
	cmp	x9, #1
	add	w8, w8, w11
	b.eq	.LBB9_10
	add	x10, x10, x0
	cmp	x9, #2
	ldrb	w11, [x10, #1]
	add	w8, w8, w11
	b.eq	.LBB9_10
	ldrb	w9, [x10, #2]
	add	w8, w8, w9
.LBB9_10:
	mov	w0, w8
	ret
.Lfunc_end9:
	.size	bytesum, .Lfunc_end9-bytesum

	.globl	maxv
	.p2align	4
	.type	maxv,@function
maxv:
	mov	x8, x0
	ldr	x0, [x0]
	subs	x10, x1, #2
	b.lt	.LBB10_3
	sub	x11, x1, #1
	cmp	x10, #3
	and	x9, x11, #0x3
	b.hs	.LBB10_4
	mov	w10, #1
	cbnz	x9, .LBB10_7
.LBB10_3:
	ret
.LBB10_4:
	mov	x10, xzr
	and	x11, x11, #0xfffffffffffffffc
	add	x12, x8, #16
	.p2align	4, 0x0, 8
.LBB10_5:
	ldp	x13, x14, [x12, #-8]
	add	x10, x10, #4
	ldp	x15, x16, [x12, #8]
	add	x12, x12, #32
	cmp	x13, x0
	csel	x13, x13, x0, gt
	cmp	x14, x13
	csel	x13, x14, x13, gt
	cmp	x15, x13
	csel	x13, x15, x13, gt
	cmp	x16, x13
	csel	x0, x16, x13, gt
	cmp	x11, x10
	b.ne	.LBB10_5
	add	x10, x10, #1
	cbz	x9, .LBB10_3
.LBB10_7:
	ldr	x11, [x8, x10, lsl #3]
	cmp	x11, x0
	csel	x0, x11, x0, gt
	cmp	x9, #1
	b.eq	.LBB10_3
	add	x8, x8, x10, lsl #3
	ldr	x10, [x8, #8]
	cmp	x10, x0
	csel	x0, x10, x0, gt
	cmp	x9, #2
	b.eq	.LBB10_3
	ldr	x8, [x8, #16]
	cmp	x8, x0
	csel	x0, x8, x0, gt
	ret
.Lfunc_end10:
	.size	maxv, .Lfunc_end10-maxv

	.globl	copy
	.p2align	4
	.type	copy,@function
copy:
	subs	x9, x2, #1
	b.lt	.LBB11_3
	and	x8, x2, #0x3
	cmp	x9, #3
	b.hs	.LBB11_4
	mov	x9, xzr
	cbnz	x8, .LBB11_7
.LBB11_3:
	ret
.LBB11_4:
	and	x10, x2, #0xfffffffffffffffc
	mov	x9, xzr
	neg	x10, x10
	add	x11, x0, #16
	add	x12, x1, #16
	.p2align	4, 0x0, 8
.LBB11_5:
	ldur	x13, [x12, #-16]
	sub	x9, x9, #4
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
	b.ne	.LBB11_5
	neg	x9, x9
	cbz	x8, .LBB11_3
.LBB11_7:
	lsl	x9, x9, #3
	cmp	x8, #1
	ldr	x10, [x1, x9]
	str	x10, [x0, x9]
	b.eq	.LBB11_3
	add	x10, x9, #8
	cmp	x8, #2
	ldr	x11, [x1, x10]
	str	x11, [x0, x10]
	b.eq	.LBB11_3
	add	x8, x9, #16
	ldr	x9, [x1, x8]
	str	x9, [x0, x8]
	ret
.Lfunc_end11:
	.size	copy, .Lfunc_end11-copy

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
