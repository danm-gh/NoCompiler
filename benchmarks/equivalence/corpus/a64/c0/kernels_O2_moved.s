	.text
	.globl	c0_pad
	.p2align	2
c0_pad:
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	.text
	.file	"kernels.c"
	.globl	k_sum
	.p2align	2
	.type	k_sum,@function
k_sum:
	cbz	x1, .LBB0_3
	cmp	x1, #4
	b.hs	.LBB0_4
	mov	x9, xzr
	mov	x8, xzr
	b	.LBB0_7
.LBB0_3:
	mov	x0, xzr
	ret
.LBB0_4:
	and	x9, x1, #0xfffffffffffffffc
	add	x8, x0, #16
	movi	v0.2d, #0000000000000000
	mov	x10, x9
	movi	v1.2d, #0000000000000000
.LBB0_5:
	ldp	q2, q3, [x8, #-16]
	add	x8, x8, #32
	subs	x10, x10, #4
	add	v0.2d, v2.2d, v0.2d
	add	v1.2d, v3.2d, v1.2d
	b.ne	.LBB0_5
	add	v0.2d, v1.2d, v0.2d
	cmp	x9, x1
	addp	d0, v0.2d
	fmov	x8, d0
	b.eq	.LBB0_9
.LBB0_7:
	sub	x10, x1, x9
	add	x9, x0, x9, lsl #3
.LBB0_8:
	ldr	x11, [x9], #8
	subs	x10, x10, #1
	add	x8, x11, x8
	b.ne	.LBB0_8
.LBB0_9:
	mov	x0, x8
	ret
.Lfunc_end0:
	.size	k_sum, .Lfunc_end0-k_sum

	.globl	k_dot
	.p2align	2
	.type	k_dot,@function
k_dot:
	cbz	x2, .LBB1_3
	cmp	x2, #1
	b.ne	.LBB1_4
	mov	x9, xzr
	mov	x8, xzr
	b	.LBB1_7
.LBB1_3:
	mov	x0, x2
	ret
.LBB1_4:
	and	x9, x2, #0xfffffffffffffffe
	mov	x8, xzr
	mov	x10, xzr
	add	x11, x0, #8
	add	x12, x1, #8
	mov	x13, x9
.LBB1_5:
	ldp	x14, x15, [x11, #-8]
	add	x11, x11, #16
	subs	x13, x13, #2
	ldp	x16, x17, [x12, #-8]
	add	x12, x12, #16
	madd	x8, x16, x14, x8
	madd	x10, x17, x15, x10
	b.ne	.LBB1_5
	add	x8, x10, x8
	cmp	x9, x2
	b.eq	.LBB1_9
.LBB1_7:
	lsl	x11, x9, #3
	sub	x10, x2, x9
	add	x9, x1, x11
	add	x11, x0, x11
.LBB1_8:
	ldr	x12, [x11], #8
	ldr	x13, [x9], #8
	subs	x10, x10, #1
	madd	x8, x13, x12, x8
	b.ne	.LBB1_8
.LBB1_9:
	mov	x0, x8
	ret
.Lfunc_end1:
	.size	k_dot, .Lfunc_end1-k_dot

	.globl	k_fill
	.p2align	2
	.type	k_fill,@function
k_fill:
	cbz	x1, .LBB2_8
	cmp	x1, #4
	b.hs	.LBB2_3
	mov	x8, xzr
	b	.LBB2_6
.LBB2_3:
	and	x8, x1, #0xfffffffffffffffc
	add	x9, x0, #16
	mov	x10, x8
	dup	v0.2d, x2
.LBB2_4:
	stp	q0, q0, [x9, #-16]
	add	x9, x9, #32
	subs	x10, x10, #4
	b.ne	.LBB2_4
	cmp	x8, x1
	b.eq	.LBB2_8
.LBB2_6:
	sub	x9, x1, x8
	add	x8, x0, x8, lsl #3
.LBB2_7:
	subs	x9, x9, #1
	str	x2, [x8], #8
	b.ne	.LBB2_7
.LBB2_8:
	ret
.Lfunc_end2:
	.size	k_fill, .Lfunc_end2-k_fill

	.globl	k_copy
	.p2align	2
	.type	k_copy,@function
k_copy:
	cbz	x2, .LBB3_8
	cmp	x2, #4
	b.hs	.LBB3_3
	mov	x8, xzr
	b	.LBB3_6
.LBB3_3:
	and	x8, x2, #0xfffffffffffffffc
	add	x9, x1, #16
	add	x10, x0, #16
	mov	x11, x8
.LBB3_4:
	ldp	q0, q1, [x9, #-16]
	add	x9, x9, #32
	subs	x11, x11, #4
	stp	q0, q1, [x10, #-16]
	add	x10, x10, #32
	b.ne	.LBB3_4
	cmp	x8, x2
	b.eq	.LBB3_8
.LBB3_6:
	lsl	x10, x8, #3
	sub	x9, x2, x8
	add	x8, x0, x10
	add	x10, x1, x10
.LBB3_7:
	ldr	x11, [x10], #8
	subs	x9, x9, #1
	str	x11, [x8], #8
	b.ne	.LBB3_7
.LBB3_8:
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
	ldr	x8, [x0]
	cmp	x1, #2
	b.lo	.LBB8_8
	sub	x10, x1, #1
	cmp	x10, #4
	b.hs	.LBB8_3
	mov	w9, #1
	b	.LBB8_6
.LBB8_3:
	and	x11, x10, #0xfffffffffffffffc
	dup	v0.2d, x8
	orr	x9, x11, #0x1
	add	x8, x0, #24
	mov	x12, x11
	mov	v1.16b, v0.16b
.LBB8_4:
	ldp	q2, q3, [x8, #-16]
	add	x8, x8, #32
	subs	x12, x12, #4
	cmgt	v4.2d, v2.2d, v0.2d
	cmgt	v5.2d, v3.2d, v1.2d
	bit	v0.16b, v2.16b, v4.16b
	bit	v1.16b, v3.16b, v5.16b
	b.ne	.LBB8_4
	cmgt	v2.2d, v0.2d, v1.2d
	cmp	x10, x11
	bif	v0.16b, v1.16b, v2.16b
	ext	v1.16b, v0.16b, v0.16b, #8
	cmgt	d2, d0, d1
	bif	v0.8b, v1.8b, v2.8b
	fmov	x8, d0
	b.eq	.LBB8_8
.LBB8_6:
	sub	x10, x1, x9
	add	x9, x0, x9, lsl #3
.LBB8_7:
	ldr	x11, [x9], #8
	cmp	x11, x8
	csel	x8, x11, x8, gt
	subs	x10, x10, #1
	b.ne	.LBB8_7
.LBB8_8:
	mov	x0, x8
	ret
.Lfunc_end8:
	.size	k_maxv, .Lfunc_end8-k_maxv

	.globl	k_bytesum
	.p2align	2
	.type	k_bytesum,@function
k_bytesum:
	cbz	x1, .LBB9_3
	cmp	x1, #8
	b.hs	.LBB9_4
	mov	x9, xzr
	mov	x8, xzr
	b	.LBB9_13
.LBB9_3:
	mov	x0, xzr
	ret
.LBB9_4:
	cmp	x1, #32
	b.hs	.LBB9_6
	mov	x8, xzr
	mov	x9, xzr
	b	.LBB9_10
.LBB9_6:
	and	x9, x1, #0xffffffffffffffe0
	add	x8, x0, #16
	movi	v0.2d, #0000000000000000
	mov	x10, x9
	movi	v4.2d, #0000000000000000
	movi	v2.2d, #0000000000000000
	movi	v7.2d, #0000000000000000
	movi	v1.2d, #0000000000000000
	movi	v5.2d, #0000000000000000
	movi	v3.2d, #0000000000000000
	movi	v17.2d, #0000000000000000
	movi	v6.2d, #0000000000000000
	movi	v20.2d, #0000000000000000
	movi	v18.2d, #0000000000000000
	movi	v22.2d, #0000000000000000
	movi	v16.2d, #0000000000000000
	movi	v21.2d, #0000000000000000
	movi	v19.2d, #0000000000000000
	movi	v23.2d, #0000000000000000
.LBB9_7:
	ldp	q24, q25, [x8, #-16]
	add	x8, x8, #32
	subs	x10, x10, #32
	sshll	v26.8h, v24.8b, #0
	sshll2	v24.8h, v24.16b, #0
	sshll	v29.8h, v25.8b, #0
	sshll2	v25.8h, v25.16b, #0
	sshll	v27.4s, v26.4h, #0
	sshll2	v28.4s, v24.8h, #0
	sshll2	v26.4s, v26.8h, #0
	sshll	v24.4s, v24.4h, #0
	sshll	v30.4s, v29.4h, #0
	sshll2	v31.4s, v25.8h, #0
	sshll2	v29.4s, v29.8h, #0
	sshll	v25.4s, v25.4h, #0
	saddw2	v7.2d, v7.2d, v26.4s
	saddw2	v5.2d, v5.2d, v24.4s
	saddw	v1.2d, v1.2d, v24.2s
	saddw	v2.2d, v2.2d, v26.2s
	saddw2	v4.2d, v4.2d, v27.4s
	saddw	v3.2d, v3.2d, v28.2s
	saddw	v0.2d, v0.2d, v27.2s
	saddw2	v17.2d, v17.2d, v28.4s
	saddw2	v22.2d, v22.2d, v29.4s
	saddw2	v21.2d, v21.2d, v25.4s
	saddw	v16.2d, v16.2d, v25.2s
	saddw	v18.2d, v18.2d, v29.2s
	saddw2	v20.2d, v20.2d, v30.4s
	saddw	v19.2d, v19.2d, v31.2s
	saddw	v6.2d, v6.2d, v30.2s
	saddw2	v23.2d, v23.2d, v31.4s
	b.ne	.LBB9_7
	add	v7.2d, v22.2d, v7.2d
	cmp	x9, x1
	add	v17.2d, v23.2d, v17.2d
	add	v4.2d, v20.2d, v4.2d
	add	v5.2d, v21.2d, v5.2d
	add	v2.2d, v18.2d, v2.2d
	add	v0.2d, v6.2d, v0.2d
	add	v1.2d, v16.2d, v1.2d
	add	v3.2d, v19.2d, v3.2d
	add	v0.2d, v0.2d, v1.2d
	add	v1.2d, v2.2d, v3.2d
	add	v2.2d, v4.2d, v5.2d
	add	v3.2d, v7.2d, v17.2d
	add	v0.2d, v0.2d, v1.2d
	add	v1.2d, v2.2d, v3.2d
	add	v0.2d, v0.2d, v1.2d
	addp	d0, v0.2d
	fmov	x8, d0
	b.eq	.LBB9_15
	tst	x1, #0x18
	b.eq	.LBB9_13
.LBB9_10:
	movi	v0.2d, #0000000000000000
	mov	x10, x9
	and	x9, x1, #0xfffffffffffffff8
	movi	v1.2d, #0000000000000000
	movi	v2.2d, #0000000000000000
	mov	v0.d[0], x8
	add	x8, x0, x10
	movi	v3.2d, #0000000000000000
	sub	x10, x10, x9
.LBB9_11:
	ldr	d4, [x8], #8
	adds	x10, x10, #8
	sshll	v4.8h, v4.8b, #0
	sshll2	v5.4s, v4.8h, #0
	sshll	v4.4s, v4.4h, #0
	saddw2	v3.2d, v3.2d, v5.4s
	saddw	v2.2d, v2.2d, v5.2s
	saddw2	v1.2d, v1.2d, v4.4s
	saddw	v0.2d, v0.2d, v4.2s
	b.ne	.LBB9_11
	add	v0.2d, v0.2d, v2.2d
	cmp	x9, x1
	add	v1.2d, v1.2d, v3.2d
	add	v0.2d, v0.2d, v1.2d
	addp	d0, v0.2d
	fmov	x8, d0
	b.eq	.LBB9_15
.LBB9_13:
	sub	x10, x1, x9
	add	x9, x0, x9
.LBB9_14:
	ldrsb	x11, [x9], #1
	subs	x10, x10, #1
	add	x8, x8, x11
	b.ne	.LBB9_14
.LBB9_15:
	mov	x0, x8
	ret
.Lfunc_end9:
	.size	k_bytesum, .Lfunc_end9-k_bytesum

	.globl	k_axpy32
	.p2align	2
	.type	k_axpy32,@function
k_axpy32:
	cbz	x3, .LBB10_8
	cmp	x3, #8
	b.hs	.LBB10_3
	mov	x8, xzr
	b	.LBB10_6
.LBB10_3:
	and	x8, x3, #0xfffffffffffffff8
	add	x9, x1, #16
	add	x10, x0, #16
	mov	x11, x8
	dup	v0.4s, w2
.LBB10_4:
	ldp	q1, q2, [x9, #-16]
	add	x9, x9, #32
	subs	x11, x11, #8
	ldp	q3, q4, [x10, #-16]
	mla	v3.4s, v1.4s, v0.4s
	mla	v4.4s, v2.4s, v0.4s
	stp	q3, q4, [x10, #-16]
	add	x10, x10, #32
	b.ne	.LBB10_4
	cmp	x8, x3
	b.eq	.LBB10_8
.LBB10_6:
	lsl	x10, x8, #2
	sub	x9, x3, x8
	add	x8, x0, x10
	add	x10, x1, x10
.LBB10_7:
	ldr	w11, [x10], #4
	ldr	w12, [x8]
	subs	x9, x9, #1
	madd	w11, w11, w2, w12
	str	w11, [x8], #4
	b.ne	.LBB10_7
.LBB10_8:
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

	.section	.rodata.cst16,"aM",@progbits,16
	.p2align	4
.LCPI12_0:
	.word	4
	.word	8
	.word	16
	.word	32
.LCPI12_1:
	.word	124634137
	.word	249268274
	.word	498536548
	.word	997073096
	.text
	.globl	k_crc32
	.p2align	2
	.type	k_crc32,@function
k_crc32:
	cbz	x1, .LBB12_4
	adrp	x9, .LCPI12_0
	adrp	x11, .LCPI12_1
	mov	w8, #33568
	mov	w10, #-1
	movk	w8, #60856, lsl #16
	ldr	q0, [x9, :lo12:.LCPI12_0]
	mov	w9, #16784
	ldr	q1, [x11, :lo12:.LCPI12_1]
	movk	w9, #30428, lsl #16
.LBB12_2:
	ldrb	w11, [x0], #1
	subs	x1, x1, #1
	eor	w10, w10, w11
	sbfx	w11, w10, #0, #1
	lsl	w12, w10, #30
	and	w11, w11, w8
	dup	v2.4s, w10
	eor	w10, w11, w10, lsr #1
	and	w11, w8, w12, asr #31
	and	v2.16b, v2.16b, v0.16b
	eor	w11, w11, w10, lsr #1
	cmeq	v2.4s, v2.4s, #0
	lsl	w10, w10, #26
	lsl	w12, w11, #26
	bic	v2.16b, v1.16b, v2.16b
	and	w10, w9, w10, asr #31
	ext	v3.16b, v2.16b, v2.16b, #8
	and	w12, w8, w12, asr #31
	eor	w10, w10, w12
	eor	w10, w10, w11, lsr #6
	eor	v2.8b, v2.8b, v3.8b
	mov	w13, v2.s[1]
	fmov	w14, s2
	eor	w12, w14, w13
	eor	w10, w12, w10
	b.ne	.LBB12_2
	mvn	w0, w10
	ret
.LBB12_4:
	mov	w0, wzr
	ret
.Lfunc_end12:
	.size	k_crc32, .Lfunc_end12-k_crc32

	.globl	k_nibsq
	.p2align	2
	.type	k_nibsq,@function
k_nibsq:
	and	x9, x0, #0xf
	ubfx	x10, x0, #4, #4
	adrp	x8, sq
	add	x8, x8, :lo12:sq
	ubfx	x11, x0, #8, #4
	ubfx	x12, x0, #12, #4
	ldrb	w9, [x8, x9]
	ubfx	x13, x0, #16, #4
	ldrb	w10, [x8, x10]
	ubfx	x14, x0, #20, #4
	ldrb	w11, [x8, x11]
	ubfx	x15, x0, #24, #4
	ldrb	w12, [x8, x12]
	ubfx	x16, x0, #28, #4
	ldrb	w13, [x8, x13]
	ldrb	w14, [x8, x14]
	add	x9, x9, x10
	ubfx	x10, x0, #32, #4
	add	x9, x9, x11
	ldrb	w11, [x8, x15]
	add	x9, x9, x12
	ldrb	w12, [x8, x16]
	add	x9, x9, x13
	ldrb	w10, [x8, x10]
	add	x9, x9, x14
	ubfx	x13, x0, #36, #4
	ubfx	x14, x0, #52, #4
	add	x9, x9, x11
	ubfx	x11, x0, #40, #4
	add	x9, x9, x12
	ubfx	x12, x0, #44, #4
	add	x9, x9, x10
	ldrb	w10, [x8, x13]
	ubfx	x13, x0, #48, #4
	ldrb	w11, [x8, x11]
	ldrb	w12, [x8, x12]
	ubfx	x15, x0, #56, #4
	lsr	x16, x0, #60
	ldrb	w13, [x8, x13]
	add	x9, x9, x10
	ldrb	w10, [x8, x14]
	add	x9, x9, x11
	ldrb	w11, [x8, x15]
	add	x9, x9, x12
	ldrb	w8, [x8, x16]
	add	x9, x9, x13
	add	x9, x9, x10
	add	x9, x9, x11
	add	x0, x9, x8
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
