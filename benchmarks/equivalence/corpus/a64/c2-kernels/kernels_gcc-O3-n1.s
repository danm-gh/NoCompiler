	.arch armv8.2-a+dotprod+crc
	.file	"kernels.c"
	.text
	.align	2
	.p2align 5,,15
	.global	k_sum
	.type	k_sum, %function
k_sum:
	cbz	x1, .L7
	sub	x2, x1, #1
	cmp	x2, 8
	bls	.L8
	lsr	x3, x1, 1
	movi	v31.4s, 0
	mov	x2, x0
	add	x3, x0, x3, lsl 4
	.p2align 5,,15
.L4:
	ldr	q30, [x2], 16
	add	v31.2d, v31.2d, v30.2d
	cmp	x3, x2
	bne	.L4
	addp	d31, v31.2d
	and	x3, x1, -2
	fmov	x2, d31
	tbz	x1, 0, .L1
.L3:
	ldr	x5, [x0, x3, lsl 3]
	add	x4, x3, 1
	add	x2, x2, x5
	cmp	x1, x4
	bls	.L1
	add	x0, x0, x3, lsl 3
	add	x4, x3, 2
	ldr	x5, [x0, 8]
	add	x2, x2, x5
	cmp	x1, x4
	bls	.L1
	ldr	x5, [x0, 16]
	add	x4, x3, 3
	add	x2, x2, x5
	cmp	x1, x4
	bls	.L1
	ldr	x5, [x0, 24]
	add	x4, x3, 4
	add	x2, x2, x5
	cmp	x1, x4
	bls	.L1
	ldr	x5, [x0, 32]
	add	x4, x3, 5
	add	x2, x2, x5
	cmp	x1, x4
	bls	.L1
	ldr	x5, [x0, 40]
	add	x4, x3, 6
	add	x2, x2, x5
	cmp	x1, x4
	bls	.L1
	ldr	x5, [x0, 48]
	add	x4, x3, 7
	add	x2, x2, x5
	cmp	x1, x4
	bls	.L1
	ldr	x4, [x0, 56]
	add	x3, x3, 8
	add	x2, x2, x4
	cmp	x1, x3
	bls	.L1
	ldr	x0, [x0, 64]
	add	x2, x2, x0
.L1:
	mov	x0, x2
	ret
	.p2align 2,,3
.L7:
	mov	x2, 0
	mov	x0, x2
	ret
.L8:
	mov	x3, 0
	mov	x2, 0
	b	.L3
	.size	k_sum, .-k_sum
	.align	2
	.p2align 5,,15
	.global	k_dot
	.type	k_dot, %function
k_dot:
	mov	x6, x0
	cbz	x2, .L17
	mov	x3, 0
	mov	x0, 0
	.p2align 5,,15
.L16:
	ldr	x5, [x6, x3, lsl 3]
	ldr	x4, [x1, x3, lsl 3]
	add	x3, x3, 1
	madd	x0, x5, x4, x0
	cmp	x2, x3
	bne	.L16
	ret
	.p2align 2,,3
.L17:
	mov	x0, 0
	ret
	.size	k_dot, .-k_dot
	.align	2
	.p2align 5,,15
	.global	k_fill
	.type	k_fill, %function
k_fill:
	fmov	d30, x2
	cbz	x1, .L19
	sub	x2, x1, #1
	cmp	x2, 14
	bls	.L24
	lsr	x3, x1, 1
	dup	v31.2d, v30.d[0]
	mov	x2, x0
	add	x3, x0, x3, lsl 4
	.p2align 5,,15
.L22:
	str	q31, [x2], 16
	cmp	x2, x3
	bne	.L22
	and	x2, x1, -2
	tbz	x1, 0, .L19
.L21:
	lsl	x4, x2, 3
	add	x3, x2, 1
	str	d30, [x0, x4]
	cmp	x1, x3
	bls	.L19
	add	x0, x0, x4
	add	x3, x2, 2
	str	d30, [x0, 8]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 3
	str	d30, [x0, 16]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 4
	str	d30, [x0, 24]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 5
	str	d30, [x0, 32]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 6
	str	d30, [x0, 40]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 7
	str	d30, [x0, 48]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 8
	str	d30, [x0, 56]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 9
	str	d30, [x0, 64]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 10
	str	d30, [x0, 72]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 11
	str	d30, [x0, 80]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 12
	str	d30, [x0, 88]
	cmp	x1, x3
	bls	.L19
	add	x3, x2, 13
	str	d30, [x0, 96]
	cmp	x1, x3
	bls	.L19
	add	x2, x2, 14
	str	d30, [x0, 104]
	cmp	x1, x2
	bls	.L19
	str	d30, [x0, 112]
.L19:
	ret
.L24:
	mov	x2, 0
	b	.L21
	.size	k_fill, .-k_fill
	.align	2
	.p2align 5,,15
	.global	k_copy
	.type	k_copy, %function
k_copy:
	cbz	x2, .L32
	cmp	x2, 1
	beq	.L37
	lsr	x4, x2, 1
	mov	x3, 0
	lsl	x4, x4, 4
	.p2align 5,,15
.L35:
	ldr	q31, [x1, x3]
	str	q31, [x0, x3]
	add	x3, x3, 16
	cmp	x3, x4
	bne	.L35
	tbz	x2, 0, .L32
	and	x2, x2, -2
.L34:
	lsl	x2, x2, 3
	ldr	x1, [x1, x2]
	str	x1, [x0, x2]
.L32:
	ret
.L37:
	mov	x2, 0
	b	.L34
	.size	k_copy, .-k_copy
	.align	2
	.p2align 5,,15
	.global	k_strnlen
	.type	k_strnlen, %function
k_strnlen:
	mov	x3, x0
	cbz	x1, .L58
	neg	x5, x0
	mov	x6, 23
	and	x2, x5, 15
	sub	x4, x1, #1
	add	x0, x2, 16
	cmp	x0, x6
	csel	x0, x0, x6, cs
	cmp	x4, x0
	bcc	.L59
	cbz	x2, .L60
	ldrb	w0, [x3]
	cbz	w0, .L58
	tst	x5, 14
	beq	.L62
	ldrb	w0, [x3, 1]
	cbz	w0, .L63
	cmp	x2, 2
	bls	.L64
	ldrb	w0, [x3, 2]
	cbz	w0, .L65
	tst	x5, 12
	beq	.L66
	ldrb	w0, [x3, 3]
	cbz	w0, .L67
	cmp	x2, 4
	bls	.L68
	ldrb	w0, [x3, 4]
	cbz	w0, .L69
	cmp	x2, 5
	beq	.L86
	ldrb	w0, [x3, 5]
	cbz	w0, .L71
	cmp	x2, 6
	beq	.L86
	ldrb	w0, [x3, 6]
	cbz	w0, .L73
	tbz	x5, 3, .L74
	ldrb	w0, [x3, 7]
	cbz	w0, .L75
	cmp	x2, 8
	bls	.L76
	ldrb	w0, [x3, 8]
	cbz	w0, .L77
	cmp	x2, 9
	beq	.L86
	ldrb	w0, [x3, 9]
	cbz	w0, .L79
	cmp	x2, 10
	beq	.L86
	ldrb	w0, [x3, 10]
	cbz	w0, .L81
	cmp	x2, 11
	beq	.L86
	ldrb	w0, [x3, 11]
	cbz	w0, .L83
	cmp	x2, 12
	beq	.L86
	ldrb	w0, [x3, 12]
	cbz	w0, .L85
	cmp	x2, 13
	beq	.L86
	ldrb	w0, [x3, 13]
	cbz	w0, .L87
	cmp	x2, 15
	bne	.L88
	ldrb	w0, [x3, 14]
	cbz	w0, .L89
.L86:
	fmov	d27, x2
.L48:
	adrp	x0, .LC0
	dup	v30.2d, v27.d[0]
	sub	x5, x1, x2
	adrp	x6, .LC1
	add	x2, x3, x2
	ldr	q31, [x0, #:lo12:.LC0]
	and	x4, x5, -16
	add	x0, x2, x4
	ldr	q28, [x6, #:lo12:.LC1]
	add	v30.2d, v30.2d, v31.2d
	b	.L51
	.p2align 2,,3
.L56:
	cmp	x2, x0
	beq	.L96
	add	v30.2d, v30.2d, v28.2d
.L51:
	ldr	q31, [x2]
	add	x2, x2, 16
	cmeq	v31.16b, v31.16b, #0
	umaxp	v31.4s, v31.4s, v31.4s
	fmov	x6, d31
	cbz	x6, .L56
	fmov	x0, d30
	b	.L54
	.p2align 2,,3
.L97:
	add	x0, x0, 1
	cmp	x1, x0
	bls	.L45
.L54:
	ldrb	w2, [x3, x0]
	cbnz	w2, .L97
.L45:
	ret
	.p2align 2,,3
.L96:
	cmp	x5, x4
	beq	.L53
	fmov	x0, d27
	add	x0, x0, x4
	b	.L54
	.p2align 2,,3
.L58:
	mov	x0, 0
	ret
	.p2align 2,,3
.L59:
	mov	x0, 0
	b	.L54
.L60:
	movi	v27.2d, #0
	b	.L48
.L69:
	mov	x0, 4
	ret
.L85:
	mov	x0, 12
	ret
.L89:
	mov	x0, 14
	ret
.L62:
	mov	x0, 1
	fmov	d27, x0
	b	.L48
.L63:
	mov	x0, 1
	ret
.L64:
	mov	x0, 2
	fmov	d27, x0
	b	.L48
.L65:
	mov	x0, 2
	ret
.L66:
	mov	x0, 3
	fmov	d27, x0
	b	.L48
.L67:
	mov	x0, 3
	ret
.L68:
	mov	x0, 4
	fmov	d27, x0
	b	.L48
.L53:
	adrp	x0, .LC2
	ldr	q31, [x0, #:lo12:.LC2]
	add	v30.2d, v30.2d, v31.2d
	umov	x0, v30.d[1]
	ret
.L71:
	mov	x0, 5
	ret
.L73:
	mov	x0, 6
	ret
.L74:
	mov	x0, 7
	fmov	d27, x0
	b	.L48
.L75:
	mov	x0, 7
	ret
.L76:
	mov	x0, 8
	fmov	d27, x0
	b	.L48
.L77:
	mov	x0, 8
	ret
.L79:
	mov	x0, 9
	ret
.L81:
	mov	x0, 10
	ret
.L83:
	mov	x0, 11
	ret
.L87:
	mov	x0, 13
	ret
.L88:
	mov	x0, 14
	fmov	d27, x0
	b	.L48
	.size	k_strnlen, .-k_strnlen
	.align	2
	.p2align 5,,15
	.global	k_clamp
	.type	k_clamp, %function
k_clamp:
	cmp	x0, x1
	blt	.L99
	cmp	x0, x2
	csel	x1, x0, x2, le
.L99:
	mov	x0, x1
	ret
	.size	k_clamp, .-k_clamp
	.align	2
	.p2align 5,,15
	.global	k_absdiff
	.type	k_absdiff, %function
k_absdiff:
	subs	x2, x0, x1
	sub	x0, x1, x0
	csel	x0, x0, x2, le
	ret
	.size	k_absdiff, .-k_absdiff
	.align	2
	.p2align 5,,15
	.global	k_popcount
	.type	k_popcount, %function
k_popcount:
	fmov	d31, x0
	cmp	x0, 0
	cnt	v31.8b, v31.8b
	addv	b31, v31.8b
	fmov	x0, d31
	csel	x0, x0, xzr, ne
	ret
	.size	k_popcount, .-k_popcount
	.align	2
	.p2align 5,,15
	.global	k_maxv
	.type	k_maxv, %function
k_maxv:
	ldr	x3, [x0]
	cmp	x1, 1
	bls	.L106
	sub	x2, x1, #2
	cmp	x2, 9
	bls	.L112
	sub	x4, x1, #1
	dup	v31.2d, x3
	add	x2, x0, 8
	lsr	x3, x4, 1
	add	x3, x2, x3, lsl 4
	.p2align 5,,15
.L109:
	ldr	q1, [x2], 16
	cmgt	v0.2d, v1.2d, v31.2d
	bit	v31.16b, v1.16b, v0.16b
	cmp	x3, x2
	bne	.L109
	movi	v30.4s, 0
	orr	x2, x4, 1
	ext	v30.16b, v31.16b, v30.16b, #8
	cmgt	v29.2d, v30.2d, v31.2d
	bsl	v29.16b, v30.16b, v31.16b
	fmov	x3, d29
	tbz	x4, 0, .L106
.L108:
	ldr	x5, [x0, x2, lsl 3]
	add	x4, x2, 1
	cmp	x3, x5
	csel	x3, x3, x5, ge
	cmp	x1, x4
	bls	.L106
	add	x0, x0, x2, lsl 3
	add	x4, x2, 2
	ldr	x5, [x0, 8]
	cmp	x3, x5
	csel	x3, x3, x5, ge
	cmp	x1, x4
	bls	.L106
	ldr	x5, [x0, 16]
	add	x4, x2, 3
	cmp	x3, x5
	csel	x3, x3, x5, ge
	cmp	x1, x4
	bls	.L106
	ldr	x5, [x0, 24]
	add	x4, x2, 4
	cmp	x3, x5
	csel	x3, x3, x5, ge
	cmp	x1, x4
	bls	.L106
	ldr	x5, [x0, 32]
	add	x4, x2, 5
	cmp	x3, x5
	csel	x3, x3, x5, ge
	cmp	x1, x4
	bls	.L106
	ldr	x5, [x0, 40]
	add	x4, x2, 6
	cmp	x3, x5
	csel	x3, x3, x5, ge
	cmp	x1, x4
	bls	.L106
	ldr	x5, [x0, 48]
	add	x4, x2, 7
	cmp	x3, x5
	csel	x3, x3, x5, ge
	cmp	x1, x4
	bls	.L106
	ldr	x5, [x0, 56]
	add	x4, x2, 8
	cmp	x3, x5
	csel	x3, x3, x5, ge
	cmp	x1, x4
	bls	.L106
	ldr	x4, [x0, 64]
	add	x2, x2, 9
	cmp	x3, x4
	csel	x3, x3, x4, ge
	cmp	x1, x2
	bls	.L106
	ldr	x0, [x0, 72]
	cmp	x3, x0
	csel	x3, x3, x0, ge
.L106:
	mov	x0, x3
	ret
.L112:
	mov	x2, 1
	b	.L108
	.size	k_maxv, .-k_maxv
	.align	2
	.p2align 5,,15
	.global	k_bytesum
	.type	k_bytesum, %function
k_bytesum:
	mov	x4, x0
	cbz	x1, .L123
	sub	x0, x1, #1
	cmp	x0, 15
	bls	.L124
	movi	v31.4s, 0
	and	x3, x1, -16
	mov	x2, x4
	add	x0, x4, x3
	.p2align 5,,15
.L120:
	ldr	q30, [x2], 16
	sxtl	v29.8h, v30.8b
	sxtl2	v30.8h, v30.16b
	sxtl	v27.4s, v29.4h
	sxtl2	v29.4s, v29.8h
	sxtl	v28.4s, v30.4h
	sxtl2	v30.4s, v30.8h
	saddw	v31.2d, v31.2d, v27.2s
	saddw2	v31.2d, v31.2d, v27.4s
	saddw	v31.2d, v31.2d, v29.2s
	saddw2	v31.2d, v31.2d, v29.4s
	saddw	v31.2d, v31.2d, v28.2s
	saddw2	v31.2d, v31.2d, v28.4s
	saddw	v31.2d, v31.2d, v30.2s
	saddw2	v31.2d, v31.2d, v30.4s
	cmp	x2, x0
	bne	.L120
	addp	d31, v31.2d
	fmov	x0, d31
	cmp	x1, x3
	beq	.L117
.L119:
	ldrsb	x5, [x4, x3]
	add	x2, x3, 1
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 2
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 3
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 4
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 5
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 6
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 7
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 8
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 9
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 10
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 11
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 12
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 13
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x5, [x4, x2]
	add	x2, x3, 14
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L117
	ldrsb	x2, [x4, x2]
	add	x3, x3, 15
	add	x0, x0, x2
	cmp	x1, x3
	bls	.L117
	ldrsb	x1, [x4, x3]
	add	x0, x0, x1
.L117:
	ret
	.p2align 2,,3
.L123:
	mov	x0, 0
	ret
.L124:
	mov	x3, 0
	mov	x0, 0
	b	.L119
	.size	k_bytesum, .-k_bytesum
	.align	2
	.p2align 5,,15
	.global	k_axpy32
	.type	k_axpy32, %function
k_axpy32:
	fmov	s29, w2
	cbz	x3, .L126
	sub	x2, x3, #1
	cmp	x2, 2
	mov	x2, 0
	bls	.L128
	lsr	x4, x3, 2
	lsl	x4, x4, 4
	.p2align 5,,15
.L129:
	ldr	q31, [x0, x2]
	ldr	q30, [x1, x2]
	mla	v31.4s, v30.4s, v29.s[0]
	str	q31, [x0, x2]
	add	x2, x2, 16
	cmp	x4, x2
	bne	.L129
	tst	x3, 3
	beq	.L126
	and	x2, x3, -4
.L128:
	sub	x4, x3, x2
	sub	x5, x4, #1
	cmp	x5, 1
	bls	.L131
	lsl	x5, x2, 2
	ldr	d31, [x0, x5]
	ldr	d30, [x1, x5]
	mla	v31.2s, v30.2s, v29.s[0]
	str	d31, [x0, x5]
	tbz	x4, 0, .L126
	and	x4, x4, -2
	add	x2, x2, x4
.L131:
	fmov	w7, s29
	lsl	x4, x2, 2
	ldr	w6, [x0, x4]
	add	x2, x2, 1
	ldr	w5, [x1, x4]
	madd	w5, w7, w5, w6
	str	w5, [x0, x4]
	cmp	x3, x2
	bls	.L126
	add	x4, x4, 4
	ldr	w2, [x1, x4]
	ldr	w1, [x0, x4]
	madd	w1, w7, w2, w1
	str	w1, [x0, x4]
.L126:
	ret
	.size	k_axpy32, .-k_axpy32
	.align	2
	.p2align 5,,15
	.global	k_memcmp
	.type	k_memcmp, %function
k_memcmp:
	cbz	x2, .L171
	sub	x3, x2, #1
	cmp	x3, 14
	bls	.L154
	orr	x3, x0, x1
	tst	x3, 15
	bne	.L154
	adrp	x3, .LC0
	adrp	x5, .LC1
	and	x4, x2, -16
	ldr	q30, [x3, #:lo12:.LC0]
	mov	x3, 0
	ldr	q28, [x5, #:lo12:.LC1]
	b	.L151
	.p2align 2,,3
.L149:
	add	v30.2d, v30.2d, v28.2d
	cmp	x4, x3
	beq	.L175
.L151:
	ldr	q31, [x0, x3]
	ldr	q29, [x1, x3]
	add	x3, x3, 16
	cmeq	v31.16b, v31.16b, v29.16b
	not	v31.16b, v31.16b
	umaxp	v31.4s, v31.4s, v31.4s
	fmov	x5, d31
	cbz	x5, .L149
	fmov	x4, d30
.L150:
	ldrb	w5, [x0, x4]
	ldrb	w3, [x1, x4]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 1
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 2
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w3, w5
	bne	.L152
	add	x3, x4, 3
	cmp	x3, x2
	bcs	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 4
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 5
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 6
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 7
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 8
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 9
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 10
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 11
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 12
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 13
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x3, x4, 14
	cmp	x2, x3
	bls	.L171
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L152
	add	x4, x4, 15
	cmp	x2, x4
	bls	.L171
	ldrb	w5, [x0, x4]
	ldrb	w3, [x1, x4]
	cmp	w5, w3
	bne	.L152
.L171:
	mov	w0, 0
.L144:
	ret
	.p2align 2,,3
.L154:
	mov	x4, 0
	b	.L148
	.p2align 2,,3
.L176:
	cmp	x2, x4
	beq	.L171
.L148:
	ldrb	w5, [x0, x4]
	ldrb	w3, [x1, x4]
	add	x4, x4, 1
	cmp	w5, w3
	beq	.L176
.L152:
	cmp	w3, w5
	mov	w0, -1
	csinc	w0, w0, wzr, hi
	ret
	.p2align 2,,3
.L175:
	cmp	x4, x2
	bne	.L150
	mov	w0, 0
	b	.L144
	.size	k_memcmp, .-k_memcmp
	.align	2
	.p2align 5,,15
	.global	k_crc32
	.type	k_crc32, %function
k_crc32:
	cbz	x1, .L180
	mov	w2, 33568
	mov	w3, -1
	add	x4, x0, x1
	movk	w2, 0xedb8, lsl 16
	.p2align 5,,15
.L179:
	ldrb	w1, [x0], 1
	eor	w1, w1, w3
	sbfx	x3, x1, 0, 1
	and	w3, w3, w2
	eor	w1, w3, w1, lsr 1
	sbfx	x3, x1, 0, 1
	and	w3, w3, w2
	eor	w1, w3, w1, lsr 1
	sbfx	x3, x1, 0, 1
	and	w3, w3, w2
	eor	w1, w3, w1, lsr 1
	sbfx	x3, x1, 0, 1
	and	w3, w3, w2
	eor	w1, w3, w1, lsr 1
	sbfx	x3, x1, 0, 1
	and	w3, w3, w2
	eor	w1, w3, w1, lsr 1
	sbfx	x3, x1, 0, 1
	and	w3, w3, w2
	eor	w1, w3, w1, lsr 1
	sbfx	x3, x1, 0, 1
	and	w3, w3, w2
	eor	w1, w3, w1, lsr 1
	sbfx	x3, x1, 0, 1
	and	w3, w3, w2
	eor	w3, w3, w1, lsr 1
	cmp	x4, x0
	bne	.L179
	mvn	w0, w3
	ret
.L180:
	mov	w0, 0
	ret
	.size	k_crc32, .-k_crc32
	.align	2
	.p2align 5,,15
	.global	k_nibsq
	.type	k_nibsq, %function
k_nibsq:
	adrp	x1, .LANCHOR0
	ubfx	x4, x0, 8, 4
	add	x1, x1, :lo12:.LANCHOR0
	ubfx	x3, x0, 4, 4
	ldrb	w16, [x1, x4]
	ubfx	x14, x0, 16, 4
	ubfx	x12, x0, 24, 4
	ubfx	x10, x0, 32, 4
	and	x5, x0, 15
	ldrb	w3, [x1, x3]
	lsr	x2, x0, 60
	ubfx	x8, x0, 40, 4
	ubfx	x13, x0, 12, 4
	ubfx	x4, x0, 48, 4
	ldrb	w14, [x1, x14]
	ubfx	x11, x0, 20, 4
	lsr	w9, w0, 28
	ubfx	x7, x0, 36, 4
	ubfx	x6, x0, 44, 4
	ldrb	w12, [x1, x12]
	add	x3, x3, x16
	ldrb	w10, [x1, x10]
	add	x3, x3, x14
	ldrb	w15, [x1, x5]
	ubfx	x5, x0, 56, 4
	ubfx	x0, x0, 52, 4
	add	x3, x3, x12
	ldrb	w2, [x1, x2]
	add	x3, x3, x10
	ldrb	w8, [x1, x8]
	ldrb	w4, [x1, x4]
	add	x2, x2, x15
	ldrb	w13, [x1, x13]
	add	x3, x3, x8
	ldrb	w11, [x1, x11]
	add	x3, x3, x4
	ldrb	w9, [x1, x9]
	add	x2, x2, x13
	ldrb	w7, [x1, x7]
	add	x2, x2, x11
	ldrb	w6, [x1, x6]
	add	x2, x2, x9
	ldrb	w4, [x1, x0]
	add	x2, x2, x7
	ldrb	w5, [x1, x5]
	add	x0, x2, x6
	add	x0, x0, x4
	add	x3, x3, x5
	add	x0, x3, x0
	ret
	.size	k_nibsq, .-k_nibsq
	.align	2
	.p2align 5,,15
	.global	k_satadd
	.type	k_satadd, %function
k_satadd:
	mov	x2, 2147483647
	sxtw	x1, w1
	add	x0, x1, w0, sxtw
	cmp	x0, x2
	bgt	.L185
	mov	x2, -2147483648
	cmp	x0, x2
	csel	w0, w2, w0, lt
	ret
	.p2align 2,,3
.L185:
	mov	w0, w2
	ret
	.size	k_satadd, .-k_satadd
	.align	2
	.p2align 5,,15
	.global	k_mulhi
	.type	k_mulhi, %function
k_mulhi:
	umulh	x0, x0, x1
	ret
	.size	k_mulhi, .-k_mulhi
	.section	.rodata.cst16,"aM",@progbits,16
	.align	4
.LC0:
	.xword	0
	.xword	1
	.align	4
.LC1:
	.xword	16
	.xword	16
	.align	4
.LC2:
	.xword	15
	.xword	15
	.section	.rodata
	.align	4
	.set	.LANCHOR0,. + 0
	.type	sq, %object
	.size	sq, 16
sq:
	.byte	0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225
	.ident	"GCC: (xPack GNU AArch64 Embedded GCC x86_64) 15.2.1 20251203"
