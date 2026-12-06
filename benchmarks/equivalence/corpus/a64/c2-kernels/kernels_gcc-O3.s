	.arch armv8.2-a+dotprod+crc
	.file	"kernels.c"
	.text
	.align	2
	.p2align 5,,15
	.global	k_sum
	.type	k_sum, %function
k_sum:
	mov	x4, x0
	cbz	x1, .L7
	sub	x0, x1, #1
	cmp	x0, 1
	bls	.L8
	lsr	x3, x1, 1
	mov	x2, x4
	movi	v31.4s, 0
	add	x3, x4, x3, lsl 4
	.p2align 5,,15
.L4:
	ldr	q30, [x2], 16
	add	v31.2d, v31.2d, v30.2d
	cmp	x2, x3
	bne	.L4
	addp	d31, v31.2d
	and	x2, x1, -2
	fmov	x0, d31
	tbz	x1, 0, .L1
.L3:
	ldr	x5, [x4, x2, lsl 3]
	add	x3, x2, 1
	add	x0, x0, x5
	cmp	x1, x3
	bhi	.L14
.L1:
	ret
	.p2align 2,,3
.L14:
	add	x2, x4, x2, lsl 3
	ldr	x1, [x2, 8]
	add	x0, x0, x1
	ret
	.p2align 2,,3
.L7:
	mov	x0, 0
	ret
.L8:
	mov	x2, 0
	mov	x0, 0
	b	.L3
	.size	k_sum, .-k_sum
	.align	2
	.p2align 5,,15
	.global	k_dot
	.type	k_dot, %function
k_dot:
	mov	x6, x0
	cbz	x2, .L18
	mov	x3, 0
	mov	x0, 0
	.p2align 5,,15
.L17:
	ldr	x5, [x6, x3, lsl 3]
	ldr	x4, [x1, x3, lsl 3]
	add	x3, x3, 1
	madd	x0, x5, x4, x0
	cmp	x2, x3
	bne	.L17
	ret
	.p2align 2,,3
.L18:
	mov	x0, 0
	ret
	.size	k_dot, .-k_dot
	.align	2
	.p2align 5,,15
	.global	k_fill
	.type	k_fill, %function
k_fill:
	fmov	d30, x2
	cbz	x1, .L20
	cmp	x1, 1
	beq	.L25
	lsr	x3, x1, 1
	mov	x2, x0
	dup	v31.2d, v30.d[0]
	add	x3, x0, x3, lsl 4
	.p2align 5,,15
.L23:
	str	q31, [x2], 16
	cmp	x3, x2
	bne	.L23
	tbz	x1, 0, .L20
	and	x1, x1, -2
	str	d30, [x0, x1, lsl 3]
.L20:
	ret
.L25:
	mov	x1, 0
	str	d30, [x0, x1, lsl 3]
	b	.L20
	.size	k_fill, .-k_fill
	.align	2
	.p2align 5,,15
	.global	k_copy
	.type	k_copy, %function
k_copy:
	cbz	x2, .L33
	cmp	x2, 1
	beq	.L38
	lsr	x4, x2, 1
	mov	x3, 0
	lsl	x4, x4, 4
	.p2align 5,,15
.L36:
	ldr	q31, [x1, x3]
	str	q31, [x0, x3]
	add	x3, x3, 16
	cmp	x3, x4
	bne	.L36
	tbz	x2, 0, .L33
	and	x2, x2, -2
.L35:
	lsl	x2, x2, 3
	ldr	x1, [x1, x2]
	str	x1, [x0, x2]
.L33:
	ret
.L38:
	mov	x2, 0
	b	.L35
	.size	k_copy, .-k_copy
	.align	2
	.p2align 5,,15
	.global	k_strnlen
	.type	k_strnlen, %function
k_strnlen:
	mov	x3, x0
	cbz	x1, .L59
	neg	x5, x0
	mov	x6, 23
	and	x2, x5, 15
	sub	x4, x1, #1
	add	x0, x2, 16
	cmp	x0, x6
	csel	x0, x0, x6, cs
	cmp	x4, x0
	bcc	.L60
	cbz	x2, .L61
	ldrb	w0, [x3]
	cbz	w0, .L59
	tst	x5, 14
	beq	.L63
	ldrb	w0, [x3, 1]
	cbz	w0, .L64
	cmp	x2, 2
	bls	.L65
	ldrb	w0, [x3, 2]
	cbz	w0, .L66
	tst	x5, 12
	beq	.L67
	ldrb	w0, [x3, 3]
	cbz	w0, .L68
	cmp	x2, 4
	bls	.L69
	ldrb	w0, [x3, 4]
	cbz	w0, .L70
	cmp	x2, 5
	beq	.L87
	ldrb	w0, [x3, 5]
	cbz	w0, .L72
	cmp	x2, 6
	beq	.L87
	ldrb	w0, [x3, 6]
	cbz	w0, .L74
	tbz	x5, 3, .L75
	ldrb	w0, [x3, 7]
	cbz	w0, .L76
	cmp	x2, 8
	bls	.L77
	ldrb	w0, [x3, 8]
	cbz	w0, .L78
	cmp	x2, 9
	beq	.L87
	ldrb	w0, [x3, 9]
	cbz	w0, .L80
	cmp	x2, 10
	beq	.L87
	ldrb	w0, [x3, 10]
	cbz	w0, .L82
	cmp	x2, 11
	beq	.L87
	ldrb	w0, [x3, 11]
	cbz	w0, .L84
	cmp	x2, 12
	beq	.L87
	ldrb	w0, [x3, 12]
	cbz	w0, .L86
	cmp	x2, 13
	beq	.L87
	ldrb	w0, [x3, 13]
	cbz	w0, .L88
	cmp	x2, 15
	bne	.L89
	ldrb	w0, [x3, 14]
	cbz	w0, .L90
.L87:
	fmov	d27, x2
.L49:
	adrp	x0, .LC0
	sub	x5, x1, x2
	dup	v30.2d, v27.d[0]
	adrp	x6, .LC1
	ldr	q31, [x0, #:lo12:.LC0]
	add	x2, x3, x2
	and	x4, x5, -16
	ldr	q28, [x6, #:lo12:.LC1]
	add	x0, x2, x4
	add	v30.2d, v30.2d, v31.2d
	b	.L52
	.p2align 2,,3
.L57:
	cmp	x2, x0
	beq	.L97
	add	v30.2d, v30.2d, v28.2d
.L52:
	ldr	q31, [x2]
	add	x2, x2, 16
	cmeq	v31.16b, v31.16b, #0
	umaxp	v31.4s, v31.4s, v31.4s
	fmov	x6, d31
	cbz	x6, .L57
	fmov	x0, d30
	b	.L55
	.p2align 2,,3
.L98:
	add	x0, x0, 1
	cmp	x1, x0
	bls	.L46
.L55:
	ldrb	w2, [x3, x0]
	cbnz	w2, .L98
.L46:
	ret
	.p2align 2,,3
.L97:
	cmp	x5, x4
	beq	.L54
	fmov	x0, d27
	add	x0, x0, x4
	b	.L55
	.p2align 2,,3
.L59:
	mov	x0, 0
	ret
	.p2align 2,,3
.L60:
	mov	x0, 0
	b	.L55
.L61:
	movi	v27.2d, #0
	b	.L49
.L70:
	mov	x0, 4
	ret
.L86:
	mov	x0, 12
	ret
.L90:
	mov	x0, 14
	ret
.L63:
	mov	x0, 1
	fmov	d27, x0
	b	.L49
.L64:
	mov	x0, 1
	ret
.L65:
	mov	x0, 2
	fmov	d27, x0
	b	.L49
.L66:
	mov	x0, 2
	ret
.L67:
	mov	x0, 3
	fmov	d27, x0
	b	.L49
.L68:
	mov	x0, 3
	ret
.L69:
	mov	x0, 4
	fmov	d27, x0
	b	.L49
.L54:
	adrp	x0, .LC2
	ldr	q31, [x0, #:lo12:.LC2]
	add	v30.2d, v30.2d, v31.2d
	umov	x0, v30.d[1]
	ret
.L72:
	mov	x0, 5
	ret
.L74:
	mov	x0, 6
	ret
.L75:
	mov	x0, 7
	fmov	d27, x0
	b	.L49
.L76:
	mov	x0, 7
	ret
.L77:
	mov	x0, 8
	fmov	d27, x0
	b	.L49
.L78:
	mov	x0, 8
	ret
.L80:
	mov	x0, 9
	ret
.L82:
	mov	x0, 10
	ret
.L84:
	mov	x0, 11
	ret
.L88:
	mov	x0, 13
	ret
.L89:
	mov	x0, 14
	fmov	d27, x0
	b	.L49
	.size	k_strnlen, .-k_strnlen
	.align	2
	.p2align 5,,15
	.global	k_clamp
	.type	k_clamp, %function
k_clamp:
	cmp	x0, x1
	blt	.L100
	cmp	x0, x2
	csel	x1, x0, x2, le
.L100:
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
	bls	.L107
	sub	x2, x1, #2
	cmp	x2, 2
	bls	.L113
	sub	x4, x1, #1
	dup	v31.2d, x3
	add	x2, x0, 8
	lsr	x3, x4, 1
	add	x3, x2, x3, lsl 4
	.p2align 5,,15
.L110:
	ldr	q1, [x2], 16
	cmgt	v0.2d, v1.2d, v31.2d
	bit	v31.16b, v1.16b, v0.16b
	cmp	x2, x3
	bne	.L110
	movi	v30.4s, 0
	ext	v30.16b, v31.16b, v30.16b, #8
	cmgt	v29.2d, v30.2d, v31.2d
	bsl	v29.16b, v30.16b, v31.16b
	fmov	x3, d29
	tbz	x4, 0, .L107
	orr	x4, x4, 1
.L109:
	ldr	x5, [x0, x4, lsl 3]
	add	x2, x4, 1
	cmp	x3, x5
	csel	x3, x3, x5, ge
	cmp	x1, x2
	bls	.L107
	add	x0, x0, x4, lsl 3
	add	x4, x4, 2
	ldr	x2, [x0, 8]
	cmp	x3, x2
	csel	x3, x3, x2, ge
	cmp	x1, x4
	bls	.L107
	ldr	x0, [x0, 16]
	cmp	x3, x0
	csel	x3, x3, x0, ge
.L107:
	mov	x0, x3
	ret
.L113:
	mov	x4, 1
	b	.L109
	.size	k_maxv, .-k_maxv
	.align	2
	.p2align 5,,15
	.global	k_bytesum
	.type	k_bytesum, %function
k_bytesum:
	mov	x4, x0
	cbz	x1, .L124
	sub	x0, x1, #1
	cmp	x0, 14
	bls	.L125
	and	x3, x1, -16
	mov	x2, x4
	movi	v31.4s, 0
	add	x0, x4, x3
	.p2align 5,,15
.L121:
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
	bne	.L121
	addp	d31, v31.2d
	fmov	x0, d31
	cmp	x1, x3
	beq	.L118
.L120:
	ldrsb	x5, [x4, x3]
	add	x2, x3, 1
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 2
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 3
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 4
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 5
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 6
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 7
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 8
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 9
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 10
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 11
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 12
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x5, [x4, x2]
	add	x2, x3, 13
	add	x0, x0, x5
	cmp	x1, x2
	bls	.L118
	ldrsb	x2, [x4, x2]
	add	x3, x3, 14
	add	x0, x0, x2
	cmp	x1, x3
	bls	.L118
	ldrsb	x1, [x4, x3]
	add	x0, x0, x1
.L118:
	ret
	.p2align 2,,3
.L124:
	mov	x0, 0
	ret
.L125:
	mov	x3, 0
	mov	x0, 0
	b	.L120
	.size	k_bytesum, .-k_bytesum
	.align	2
	.p2align 5,,15
	.global	k_axpy32
	.type	k_axpy32, %function
k_axpy32:
	fmov	s29, w2
	cbz	x3, .L127
	sub	x2, x3, #1
	cmp	x2, 2
	bls	.L132
	lsr	x4, x3, 2
	mov	x2, 0
	lsl	x4, x4, 4
	.p2align 5,,15
.L130:
	ldr	q31, [x0, x2]
	ldr	q30, [x1, x2]
	mla	v31.4s, v30.4s, v29.s[0]
	str	q31, [x0, x2]
	add	x2, x2, 16
	cmp	x2, x4
	bne	.L130
	and	x4, x3, -4
	tst	x3, 3
	beq	.L127
.L129:
	lsl	x2, x4, 2
	fmov	w8, s29
	add	x5, x4, 1
	ldr	w7, [x0, x2]
	ldr	w6, [x1, x2]
	madd	w6, w8, w6, w7
	str	w6, [x0, x2]
	cmp	x3, x5
	bls	.L127
	add	x5, x2, 4
	add	x4, x4, 2
	ldr	w7, [x0, x5]
	ldr	w6, [x1, x5]
	madd	w6, w8, w6, w7
	str	w6, [x0, x5]
	cmp	x3, x4
	bls	.L127
	add	x2, x2, 8
	ldr	w3, [x1, x2]
	ldr	w1, [x0, x2]
	madd	w1, w8, w3, w1
	str	w1, [x0, x2]
.L127:
	ret
.L132:
	mov	x4, 0
	b	.L129
	.size	k_axpy32, .-k_axpy32
	.align	2
	.p2align 5,,15
	.global	k_memcmp
	.type	k_memcmp, %function
k_memcmp:
	cbz	x2, .L167
	sub	x3, x2, #1
	cmp	x3, 14
	bls	.L150
	orr	x3, x0, x1
	tst	x3, 15
	bne	.L150
	adrp	x5, .LC0
	and	x4, x2, -16
	mov	x3, 0
	ldr	q30, [x5, #:lo12:.LC0]
	adrp	x5, .LC1
	ldr	q28, [x5, #:lo12:.LC1]
	b	.L147
	.p2align 2,,3
.L145:
	add	v30.2d, v30.2d, v28.2d
	cmp	x4, x3
	beq	.L171
.L147:
	ldr	q31, [x0, x3]
	ldr	q29, [x1, x3]
	add	x3, x3, 16
	cmeq	v31.16b, v31.16b, v29.16b
	not	v31.16b, v31.16b
	umaxp	v31.4s, v31.4s, v31.4s
	fmov	x5, d31
	cbz	x5, .L145
	fmov	x4, d30
.L146:
	ldrb	w5, [x0, x4]
	ldrb	w3, [x1, x4]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 1
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 2
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w3, w5
	bne	.L148
	add	x3, x4, 3
	cmp	x3, x2
	bcs	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 4
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 5
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 6
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 7
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 8
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 9
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 10
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 11
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 12
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 13
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x3, x4, 14
	cmp	x2, x3
	bls	.L167
	ldrb	w5, [x0, x3]
	ldrb	w3, [x1, x3]
	cmp	w5, w3
	bne	.L148
	add	x4, x4, 15
	cmp	x2, x4
	bls	.L167
	ldrb	w5, [x0, x4]
	ldrb	w3, [x1, x4]
	cmp	w5, w3
	bne	.L148
.L167:
	mov	w0, 0
.L140:
	ret
	.p2align 2,,3
.L150:
	mov	x4, 0
	b	.L144
	.p2align 2,,3
.L172:
	cmp	x2, x4
	beq	.L167
.L144:
	ldrb	w5, [x0, x4]
	ldrb	w3, [x1, x4]
	add	x4, x4, 1
	cmp	w5, w3
	beq	.L172
.L148:
	cmp	w3, w5
	mov	w0, -1
	csinc	w0, w0, wzr, hi
	ret
	.p2align 2,,3
.L171:
	cmp	x4, x2
	bne	.L146
	mov	w0, 0
	b	.L140
	.size	k_memcmp, .-k_memcmp
	.align	2
	.p2align 5,,15
	.global	k_crc32
	.type	k_crc32, %function
k_crc32:
	cbz	x1, .L176
	mov	w2, 33568
	add	x4, x0, x1
	mov	w3, -1
	movk	w2, 0xedb8, lsl 16
	.p2align 5,,15
.L175:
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
	bne	.L175
	mvn	w0, w3
	ret
.L176:
	mov	w0, 0
	ret
	.size	k_crc32, .-k_crc32
	.align	2
	.p2align 5,,15
	.global	k_nibsq
	.type	k_nibsq, %function
k_nibsq:
	and	x8, x0, 15
	ubfx	x5, x0, 8, 4
	ubfx	x3, x0, 4, 4
	lsr	x2, x0, 60
	adrp	x1, .LANCHOR0
	add	x1, x1, :lo12:.LANCHOR0
	ubfx	x4, x0, 16, 4
	ubfx	x13, x0, 12, 4
	ubfx	x7, x0, 24, 4
	ubfx	x6, x0, 20, 4
	ldrb	w12, [x1, x5]
	lsr	w9, w0, 28
	ldrb	w11, [x1, x8]
	ubfx	x5, x0, 32, 4
	ldrb	w3, [x1, x3]
	ubfx	x8, x0, 40, 4
	ldrb	w2, [x1, x2]
	ldrb	w10, [x1, x4]
	ubfx	x4, x0, 36, 4
	ldrb	w13, [x1, x13]
	add	x3, x3, x12
	add	x2, x2, x11
	ldrb	w12, [x1, x7]
	ldrb	w11, [x1, x6]
	ubfx	x7, x0, 48, 4
	ubfx	x6, x0, 44, 4
	ldrb	w9, [x1, x9]
	add	x3, x3, x10
	add	x2, x2, x13
	ldrb	w10, [x1, x5]
	ubfx	x5, x0, 56, 4
	ubfx	x0, x0, 52, 4
	ldrb	w4, [x1, x4]
	ldrb	w8, [x1, x8]
	add	x3, x3, x12
	add	x2, x2, x11
	ldrb	w6, [x1, x6]
	ldrb	w7, [x1, x7]
	add	x3, x3, x10
	add	x2, x2, x9
	ldrb	w5, [x1, x5]
	add	x2, x2, x4
	add	x3, x3, x8
	ldrb	w4, [x1, x0]
	add	x1, x3, x7
	add	x0, x2, x6
	add	x1, x1, x5
	add	x0, x0, x4
	add	x0, x1, x0
	ret
	.size	k_nibsq, .-k_nibsq
	.align	2
	.p2align 5,,15
	.global	k_satadd
	.type	k_satadd, %function
k_satadd:
	sxtw	x1, w1
	mov	x2, 2147483647
	add	x0, x1, w0, sxtw
	cmp	x0, x2
	bgt	.L181
	mov	x2, -2147483648
	cmp	x0, x2
	csel	w0, w2, w0, lt
	ret
	.p2align 2,,3
.L181:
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
