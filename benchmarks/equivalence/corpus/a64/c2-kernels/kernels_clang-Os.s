	.text
	.file	"kernels.c"
	.globl	k_sum
	.p2align	2
	.type	k_sum,@function
k_sum:
	mov	x8, xzr
	cbz	x1, .LBB0_2
.LBB0_1:
	ldr	x9, [x0], #8
	subs	x1, x1, #1
	add	x8, x9, x8
	b.ne	.LBB0_1
.LBB0_2:
	mov	x0, x8
	ret
.Lfunc_end0:
	.size	k_sum, .Lfunc_end0-k_sum

	.globl	k_dot
	.p2align	2
	.type	k_dot,@function
k_dot:
	mov	x8, xzr
	cbz	x2, .LBB1_2
.LBB1_1:
	ldr	x9, [x0], #8
	ldr	x10, [x1], #8
	subs	x2, x2, #1
	madd	x8, x10, x9, x8
	b.ne	.LBB1_1
.LBB1_2:
	mov	x0, x8
	ret
.Lfunc_end1:
	.size	k_dot, .Lfunc_end1-k_dot

	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4
.LCPI2_0:
	.xword	0
	.xword	1
	.text
	.globl	k_fill
	.p2align	2
	.type	k_fill,@function
k_fill:
	cbz	x1, .LBB2_7
	adrp	x9, .LCPI2_0
	sub	x10, x1, #1
	mov	w11, #2
	add	x8, x1, #1
	and	x8, x8, #0xfffffffffffffffe
	ldr	q0, [x9, :lo12:.LCPI2_0]
	add	x9, x0, #8
	dup	v1.2d, x10
	dup	v2.2d, x11
.LBB2_2:
	cmhs	v3.2d, v1.2d, v0.2d
	xtn	v3.2s, v3.2d
	fmov	w10, s3
	tbz	w10, #0, .LBB2_4
	stur	x2, [x9, #-8]
.LBB2_4:
	mov	w10, v3.s[1]
	tbz	w10, #0, .LBB2_6
	str	x2, [x9]
.LBB2_6:
	add	x9, x9, #16
	subs	x8, x8, #2
	add	v0.2d, v0.2d, v2.2d
	b.ne	.LBB2_2
.LBB2_7:
	ret
.Lfunc_end2:
	.size	k_fill, .Lfunc_end2-k_fill

	.globl	k_copy
	.p2align	2
	.type	k_copy,@function
k_copy:
	cbz	x2, .LBB3_2
.LBB3_1:
	ldr	x8, [x1], #8
	subs	x2, x2, #1
	str	x8, [x0], #8
	b.ne	.LBB3_1
.LBB3_2:
	ret
.Lfunc_end3:
	.size	k_copy, .Lfunc_end3-k_copy

	.globl	k_strnlen
	.p2align	2
	.type	k_strnlen,@function
k_strnlen:
	cbz	x1, .LBB4_6
	mov	x8, x0
	mov	x0, xzr
.LBB4_2:
	ldrb	w9, [x8, x0]
	cbz	w9, .LBB4_5
	add	x0, x0, #1
	cmp	x1, x0
	b.ne	.LBB4_2
	mov	x0, x1
.LBB4_5:
	ret
.LBB4_6:
	mov	x0, xzr
	ret
.Lfunc_end4:
	.size	k_strnlen, .Lfunc_end4-k_strnlen

	.globl	k_clamp
	.p2align	2
	.type	k_clamp,@function
k_clamp:
	cmp	x0, x2
	csel	x8, x0, x2, lt
	cmp	x0, x1
	csel	x0, x1, x8, lt
	ret
.Lfunc_end5:
	.size	k_clamp, .Lfunc_end5-k_clamp

	.globl	k_absdiff
	.p2align	2
	.type	k_absdiff,@function
k_absdiff:
	sub	x8, x1, x0
	subs	x9, x0, x1
	csel	x0, x9, x8, gt
	ret
.Lfunc_end6:
	.size	k_absdiff, .Lfunc_end6-k_absdiff

	.globl	k_popcount
	.p2align	2
	.type	k_popcount,@function
k_popcount:
	fmov	d0, x0
	cnt	v0.8b, v0.8b
	uaddlv	h0, v0.8b
	fmov	w0, s0
	ret
.Lfunc_end7:
	.size	k_popcount, .Lfunc_end7-k_popcount

	.globl	k_maxv
	.p2align	2
	.type	k_maxv,@function
k_maxv:
	mov	x8, x0
	ldr	x0, [x0]
	cmp	x1, #2
	b.lo	.LBB8_3
	sub	x9, x1, #1
	add	x8, x8, #8
.LBB8_2:
	ldr	x10, [x8], #8
	cmp	x10, x0
	csel	x0, x10, x0, gt
	subs	x9, x9, #1
	b.ne	.LBB8_2
.LBB8_3:
	ret
.Lfunc_end8:
	.size	k_maxv, .Lfunc_end8-k_maxv

	.globl	k_bytesum
	.p2align	2
	.type	k_bytesum,@function
k_bytesum:
	mov	x8, xzr
	cbz	x1, .LBB9_2
.LBB9_1:
	ldrsb	x9, [x0], #1
	subs	x1, x1, #1
	add	x8, x8, x9
	b.ne	.LBB9_1
.LBB9_2:
	mov	x0, x8
	ret
.Lfunc_end9:
	.size	k_bytesum, .Lfunc_end9-k_bytesum

	.globl	k_axpy32
	.p2align	2
	.type	k_axpy32,@function
k_axpy32:
	cbz	x3, .LBB10_2
.LBB10_1:
	ldr	w8, [x1], #4
	ldr	w9, [x0]
	subs	x3, x3, #1
	madd	w8, w8, w2, w9
	str	w8, [x0], #4
	b.ne	.LBB10_1
.LBB10_2:
	ret
.Lfunc_end10:
	.size	k_axpy32, .Lfunc_end10-k_axpy32

	.globl	k_memcmp
	.p2align	2
	.type	k_memcmp,@function
k_memcmp:
	cbz	x2, .LBB11_3
.LBB11_1:
	ldrb	w8, [x0]
	ldrb	w9, [x1]
	cmp	w8, w9
	b.ne	.LBB11_4
	subs	x2, x2, #1
	add	x1, x1, #1
	add	x0, x0, #1
	b.ne	.LBB11_1
.LBB11_3:
	mov	w0, wzr
	ret
.LBB11_4:
	mov	w8, #-1
	cneg	w0, w8, hs
	ret
.Lfunc_end11:
	.size	k_memcmp, .Lfunc_end11-k_memcmp

	.globl	k_crc32
	.p2align	2
	.type	k_crc32,@function
k_crc32:
	cbz	x1, .LBB12_6
	mov	w10, #33568
	mov	x9, xzr
	mov	w8, #-1
	movk	w10, #60856, lsl #16
.LBB12_2:
	ldrb	w11, [x0, x9]
	eor	w8, w8, w11
	mov	w11, #8
.LBB12_3:
	sbfx	w12, w8, #0, #1
	subs	w11, w11, #1
	and	w12, w12, w10
	eor	w8, w12, w8, lsr #1
	b.ne	.LBB12_3
	add	x9, x9, #1
	cmp	x9, x1
	b.ne	.LBB12_2
	mvn	w0, w8
	ret
.LBB12_6:
	mov	w0, wzr
	ret
.Lfunc_end12:
	.size	k_crc32, .Lfunc_end12-k_crc32

	.globl	k_nibsq
	.p2align	2
	.type	k_nibsq,@function
k_nibsq:
	mov	x9, xzr
	mov	x8, xzr
	adrp	x10, sq
	add	x10, x10, :lo12:sq
.LBB13_1:
	lsr	x11, x0, x9
	add	x9, x9, #4
	and	x11, x11, #0xf
	cmp	x9, #64
	ldrb	w11, [x10, x11]
	add	x8, x8, x11
	b.ne	.LBB13_1
	mov	x0, x8
	ret
.Lfunc_end13:
	.size	k_nibsq, .Lfunc_end13-k_nibsq

	.globl	k_satadd
	.p2align	2
	.type	k_satadd,@function
k_satadd:
	adds	w8, w0, w1
	asr	w9, w8, #31
	eor	w9, w9, #0x80000000
	csel	w0, w9, w8, vs
	ret
.Lfunc_end14:
	.size	k_satadd, .Lfunc_end14-k_satadd

	.globl	k_mulhi
	.p2align	2
	.type	k_mulhi,@function
k_mulhi:
	umulh	x0, x1, x0
	ret
.Lfunc_end15:
	.size	k_mulhi, .Lfunc_end15-k_mulhi

	.type	sq,@object
	.section	.rodata.cst16,"aM",@progbits,16
sq:
	.ascii	"\000\001\004\t\020\031$1@Qdy\220\251\304\341"
	.size	sq, 16

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
