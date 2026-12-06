	.arch armv8.2-a+dotprod+crc
	.file	"kernels.c"
	.text
	.align	2
	.p2align 5,,15
	.global	k_sum
	.type	k_sum, %function
k_sum:
	cbz	x1, .L4
	mov	x2, x0
	add	x1, x0, x1, lsl 3
	mov	x0, 0
	.p2align 5,,15
.L3:
	ldr	x3, [x2], 8
	add	x0, x0, x3
	cmp	x2, x1
	bne	.L3
	ret
	.p2align 2,,3
.L4:
	mov	x0, 0
	ret
	.size	k_sum, .-k_sum
	.align	2
	.p2align 5,,15
	.global	k_dot
	.type	k_dot, %function
k_dot:
	mov	x6, x0
	cbz	x2, .L10
	mov	x3, 0
	mov	x0, 0
	.p2align 5,,15
.L9:
	ldr	x5, [x6, x3, lsl 3]
	ldr	x4, [x1, x3, lsl 3]
	add	x3, x3, 1
	madd	x0, x5, x4, x0
	cmp	x2, x3
	bne	.L9
	ret
	.p2align 2,,3
.L10:
	mov	x0, 0
	ret
	.size	k_dot, .-k_dot
	.align	2
	.p2align 5,,15
	.global	k_fill
	.type	k_fill, %function
k_fill:
	cbz	x1, .L12
	add	x1, x0, x1, lsl 3
	.p2align 5,,15
.L14:
	str	x2, [x0], 8
	cmp	x0, x1
	bne	.L14
.L12:
	ret
	.size	k_fill, .-k_fill
	.align	2
	.p2align 5,,15
	.global	k_copy
	.type	k_copy, %function
k_copy:
	cbz	x2, .L19
	mov	x3, 0
	.p2align 5,,15
.L21:
	ldr	x4, [x1, x3, lsl 3]
	str	x4, [x0, x3, lsl 3]
	add	x3, x3, 1
	cmp	x2, x3
	bne	.L21
.L19:
	ret
	.size	k_copy, .-k_copy
	.align	2
	.p2align 5,,15
	.global	k_strnlen
	.type	k_strnlen, %function
k_strnlen:
	mov	x2, 0
	cbnz	x1, .L27
	b	.L28
	.p2align 2,,3
.L29:
	add	x2, x2, 1
	cmp	x1, x2
	beq	.L28
.L27:
	ldrb	w3, [x0, x2]
	cbnz	w3, .L29
	mov	x1, x2
.L28:
	mov	x0, x1
	ret
	.size	k_strnlen, .-k_strnlen
	.align	2
	.p2align 5,,15
	.global	k_clamp
	.type	k_clamp, %function
k_clamp:
	cmp	x0, x1
	blt	.L33
	cmp	x0, x2
	csel	x1, x0, x2, le
.L33:
	mov	x0, x1
	ret
	.size	k_clamp, .-k_clamp
	.align	2
	.p2align 5,,15
	.global	k_absdiff
	.type	k_absdiff, %function
k_absdiff:
	sub	x2, x0, x1
	sub	x3, x1, x0
	cmp	x0, x1
	csel	x0, x3, x2, le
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
	fmov	x1, d31
	csel	x0, x1, xzr, ne
	ret
	.size	k_popcount, .-k_popcount
	.align	2
	.p2align 5,,15
	.global	k_maxv
	.type	k_maxv, %function
k_maxv:
	ldr	x2, [x0]
	cmp	x1, 1
	bls	.L40
	add	x3, x0, 8
	add	x1, x0, x1, lsl 3
	.p2align 5,,15
.L42:
	ldr	x4, [x3], 8
	cmp	x2, x4
	csel	x2, x2, x4, ge
	cmp	x3, x1
	bne	.L42
.L40:
	mov	x0, x2
	ret
	.size	k_maxv, .-k_maxv
	.align	2
	.p2align 5,,15
	.global	k_bytesum
	.type	k_bytesum, %function
k_bytesum:
	cbz	x1, .L47
	mov	x2, x0
	add	x1, x0, x1
	mov	x0, 0
	.p2align 5,,15
.L46:
	ldrsb	x3, [x2], 1
	add	x0, x0, x3
	cmp	x2, x1
	bne	.L46
	ret
	.p2align 2,,3
.L47:
	mov	x0, 0
	ret
	.size	k_bytesum, .-k_bytesum
	.align	2
	.p2align 5,,15
	.global	k_axpy32
	.type	k_axpy32, %function
k_axpy32:
	cbz	x3, .L49
	mov	x4, 0
	.p2align 5,,15
.L51:
	ldr	w6, [x0, x4, lsl 2]
	ldr	w5, [x1, x4, lsl 2]
	madd	w5, w2, w5, w6
	str	w5, [x0, x4, lsl 2]
	add	x4, x4, 1
	cmp	x3, x4
	bne	.L51
.L49:
	ret
	.size	k_axpy32, .-k_axpy32
	.align	2
	.p2align 5,,15
	.global	k_memcmp
	.type	k_memcmp, %function
k_memcmp:
	cbz	x2, .L60
	mov	x3, 0
	b	.L59
	.p2align 2,,3
.L58:
	add	x3, x3, 1
	cmp	x2, x3
	beq	.L60
.L59:
	ldrb	w5, [x0, x3]
	ldrb	w4, [x1, x3]
	cmp	w5, w4
	beq	.L58
	mov	w0, -1
	csinc	w0, w0, wzr, cc
	ret
	.p2align 2,,3
.L60:
	mov	w0, 0
	ret
	.size	k_memcmp, .-k_memcmp
	.align	2
	.p2align 5,,15
	.global	k_crc32
	.type	k_crc32, %function
k_crc32:
	cbz	x1, .L67
	mov	w4, 33568
	add	x5, x0, x1
	mov	w2, -1
	movk	w4, 0xedb8, lsl 16
	.p2align 5,,15
.L66:
	ldrb	w1, [x0]
	mov	w3, 8
	eor	w2, w2, w1
	.p2align 5,,15
.L65:
	sbfx	x1, x2, 0, 1
	subs	w3, w3, #1
	and	w1, w1, w4
	eor	w2, w1, w2, lsr 1
	bne	.L65
	add	x0, x0, 1
	cmp	x0, x5
	bne	.L66
	mvn	w0, w2
	ret
.L67:
	mov	w0, 0
	ret
	.size	k_crc32, .-k_crc32
	.align	2
	.p2align 5,,15
	.global	k_nibsq
	.type	k_nibsq, %function
k_nibsq:
	adrp	x3, .LANCHOR0
	add	x3, x3, :lo12:.LANCHOR0
	mov	x4, x0
	mov	w1, 0
	mov	x0, 0
	.p2align 5,,15
.L71:
	lsr	x2, x4, x1
	and	x2, x2, 15
	add	w1, w1, 4
	ldrb	w2, [x3, x2]
	add	x0, x0, x2
	cmp	w1, 64
	bne	.L71
	ret
	.size	k_nibsq, .-k_nibsq
	.align	2
	.p2align 5,,15
	.global	k_satadd
	.type	k_satadd, %function
k_satadd:
	sxtw	x1, w1
	add	x1, x1, w0, sxtw
	mov	x0, 2147483647
	cmp	x1, x0
	bgt	.L73
	mov	x0, -2147483648
	cmp	x1, x0
	csel	w0, w0, w1, lt
.L73:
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
	.section	.rodata
	.align	4
	.set	.LANCHOR0,. + 0
	.type	sq, %object
	.size	sq, 16
sq:
	.byte	0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225
	.ident	"GCC: (xPack GNU AArch64 Embedded GCC x86_64) 15.2.1 20251203"
