	.text
	.file	"pairs.c"
	.globl	sum
	.p2align	2
	.type	sum,@function
sum:
	cmp	x1, #1
	b.lt	.LBB0_3
	mov	x8, xzr
.LBB0_2:
	ldr	x9, [x0], #8
	subs	x1, x1, #1
	add	x8, x9, x8
	b.ne	.LBB0_2
	b	.LBB0_4
.LBB0_3:
	mov	x8, xzr
.LBB0_4:
	mov	x0, x8
	ret
.Lfunc_end0:
	.size	sum, .Lfunc_end0-sum

	.globl	dot
	.p2align	2
	.type	dot,@function
dot:
	cmp	x2, #1
	b.lt	.LBB1_3
	mov	x8, xzr
.LBB1_2:
	ldr	x9, [x0], #8
	ldr	x10, [x1], #8
	subs	x2, x2, #1
	madd	x8, x10, x9, x8
	b.ne	.LBB1_2
	b	.LBB1_4
.LBB1_3:
	mov	x8, xzr
.LBB1_4:
	mov	x0, x8
	ret
.Lfunc_end1:
	.size	dot, .Lfunc_end1-dot

	.globl	fill
	.p2align	2
	.type	fill,@function
fill:
	cmp	x1, #1
	b.lt	.LBB2_2
.LBB2_1:
	subs	x1, x1, #1
	str	x2, [x0], #8
	b.ne	.LBB2_1
.LBB2_2:
	ret
.Lfunc_end2:
	.size	fill, .Lfunc_end2-fill

	.globl	absdiff
	.p2align	2
	.type	absdiff,@function
absdiff:
	sub	x8, x1, x0
	subs	x9, x0, x1
	csel	x0, x9, x8, gt
	ret
.Lfunc_end3:
	.size	absdiff, .Lfunc_end3-absdiff

	.globl	clamp
	.p2align	2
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
	.p2align	2
	.type	sel,@function
sel:
	cmp	x0, #0
	csel	x0, x2, x1, eq
	ret
.Lfunc_end5:
	.size	sel, .Lfunc_end5-sel

	.globl	mul3add
	.p2align	2
	.type	mul3add,@function
mul3add:
	add	x8, x0, x0, lsl #1
	add	x0, x8, x1
	ret
.Lfunc_end6:
	.size	mul3add, .Lfunc_end6-mul3add

	.globl	isum
	.p2align	2
	.type	isum,@function
isum:
	cmp	w1, #1
	b.lt	.LBB7_4
	mov	x8, x0
	mov	w0, wzr
	mov	w9, w1
.LBB7_2:
	ldr	w10, [x8], #4
	subs	x9, x9, #1
	add	w0, w10, w0
	b.ne	.LBB7_2
	ret
.LBB7_4:
	mov	w0, wzr
	ret
.Lfunc_end7:
	.size	isum, .Lfunc_end7-isum

	.globl	count_lt
	.p2align	2
	.type	count_lt,@function
count_lt:
	mov	x8, xzr
	cbz	x1, .LBB8_2
.LBB8_1:
	ldr	x9, [x0], #8
	cmp	x9, x2
	cinc	x8, x8, lt
	subs	x1, x1, #1
	b.ne	.LBB8_1
.LBB8_2:
	mov	x0, x8
	ret
.Lfunc_end8:
	.size	count_lt, .Lfunc_end8-count_lt

	.globl	bytesum
	.p2align	2
	.type	bytesum,@function
bytesum:
	mov	w8, wzr
	cbz	x1, .LBB9_2
.LBB9_1:
	ldrb	w9, [x0], #1
	subs	x1, x1, #1
	add	w8, w8, w9
	b.ne	.LBB9_1
.LBB9_2:
	mov	w0, w8
	ret
.Lfunc_end9:
	.size	bytesum, .Lfunc_end9-bytesum

	.globl	maxv
	.p2align	2
	.type	maxv,@function
maxv:
	mov	x8, x0
	ldr	x0, [x0]
	cmp	x1, #2
	b.lt	.LBB10_3
	sub	x9, x1, #1
	add	x8, x8, #8
.LBB10_2:
	ldr	x10, [x8], #8
	cmp	x10, x0
	csel	x0, x10, x0, gt
	subs	x9, x9, #1
	b.ne	.LBB10_2
.LBB10_3:
	ret
.Lfunc_end10:
	.size	maxv, .Lfunc_end10-maxv

	.globl	copy
	.p2align	2
	.type	copy,@function
copy:
	cmp	x2, #1
	b.lt	.LBB11_2
.LBB11_1:
	ldr	x8, [x1], #8
	subs	x2, x2, #1
	str	x8, [x0], #8
	b.ne	.LBB11_1
.LBB11_2:
	ret
.Lfunc_end11:
	.size	copy, .Lfunc_end11-copy

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
