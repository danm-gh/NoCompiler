	.arch armv8.2-a+dotprod+crc
	.file	"kernels.c"
	.text
	.align	2
	.global	k_sum
	.type	k_sum, %function
k_sum:
	cbz	x1, .L4
	mov	x2, x0
	add	x3, x0, x1, lsl 3
	mov	x0, 0
.L3:
	ldr	x1, [x2], 8
	add	x0, x0, x1
	cmp	x2, x3
	bne	.L3
.L1:
	ret
.L4:
	mov	x0, x1
	b	.L1
	.size	k_sum, .-k_sum
	.align	2
	.global	k_dot
	.type	k_dot, %function
k_dot:
	mov	x6, x0
	cbz	x2, .L9
	mov	x3, 0
	mov	x0, 0
.L8:
	ldr	x5, [x6, x3, lsl 3]
	ldr	x4, [x1, x3, lsl 3]
	madd	x0, x5, x4, x0
	add	x3, x3, 1
	cmp	x2, x3
	bne	.L8
.L6:
	ret
.L9:
	mov	x0, x2
	b	.L6
	.size	k_dot, .-k_dot
	.align	2
	.global	k_fill
	.type	k_fill, %function
k_fill:
	cbz	x1, .L11
	mov	x3, x0
	add	x0, x0, x1, lsl 3
.L13:
	str	x2, [x3], 8
	cmp	x3, x0
	bne	.L13
.L11:
	ret
	.size	k_fill, .-k_fill
	.align	2
	.global	k_copy
	.type	k_copy, %function
k_copy:
	cbz	x2, .L15
	mov	x3, 0
.L17:
	ldr	x4, [x1, x3, lsl 3]
	str	x4, [x0, x3, lsl 3]
	add	x3, x3, 1
	cmp	x2, x3
	bne	.L17
.L15:
	ret
	.size	k_copy, .-k_copy
	.align	2
	.global	k_strnlen
	.type	k_strnlen, %function
k_strnlen:
	mov	x4, x0
	mov	x0, x1
	mov	x2, 0
	cbz	x1, .L21
.L20:
	ldrb	w3, [x4, x2]
	cbz	w3, .L25
	add	x2, x2, 1
	cmp	x0, x2
	bne	.L20
	b	.L21
.L25:
	mov	x0, x2
.L21:
	ret
	.size	k_strnlen, .-k_strnlen
	.align	2
	.global	k_clamp
	.type	k_clamp, %function
k_clamp:
	mov	x3, x0
	mov	x0, x1
	cmp	x3, x1
	blt	.L27
	cmp	x3, x2
	csel	x0, x3, x2, le
.L27:
	ret
	.size	k_clamp, .-k_clamp
	.align	2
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
	.global	k_popcount
	.type	k_popcount, %function
k_popcount:
	cbz	x0, .L34
	mov	x1, x0
.L33:
	sub	x2, x1, #1
	ands	x1, x1, x2
	bne	.L33
	fmov	d31, x0
	cnt	v31.8b, v31.8b
	addv	b31, v31.8b
.L31:
	fmov	x0, d31
	ret
.L34:
	fmov	d31, x0
	b	.L31
	.size	k_popcount, .-k_popcount
	.align	2
	.global	k_maxv
	.type	k_maxv, %function
k_maxv:
	mov	x3, x0
	ldr	x0, [x0]
	cmp	x1, 1
	bls	.L36
	add	x2, x3, 8
	add	x3, x3, x1, lsl 3
.L38:
	ldr	x1, [x2], 8
	cmp	x0, x1
	csel	x0, x0, x1, ge
	cmp	x2, x3
	bne	.L38
.L36:
	ret
	.size	k_maxv, .-k_maxv
	.align	2
	.global	k_bytesum
	.type	k_bytesum, %function
k_bytesum:
	cbz	x1, .L43
	mov	x2, x0
	add	x3, x0, x1
	mov	x0, 0
.L42:
	ldrsb	x1, [x2], 1
	add	x0, x0, x1
	cmp	x2, x3
	bne	.L42
.L40:
	ret
.L43:
	mov	x0, 0
	b	.L40
	.size	k_bytesum, .-k_bytesum
	.align	2
	.global	k_axpy32
	.type	k_axpy32, %function
k_axpy32:
	cbz	x3, .L45
	mov	x4, 0
.L47:
	ldr	w5, [x1, x4, lsl 2]
	ldr	w6, [x0, x4, lsl 2]
	madd	w5, w2, w5, w6
	str	w5, [x0, x4, lsl 2]
	add	x4, x4, 1
	cmp	x3, x4
	bne	.L47
.L45:
	ret
	.size	k_axpy32, .-k_axpy32
	.align	2
	.global	k_memcmp
	.type	k_memcmp, %function
k_memcmp:
	cbz	x2, .L53
	mov	x3, 0
.L52:
	ldrb	w5, [x0, x3]
	ldrb	w4, [x1, x3]
	cmp	w5, w4
	bne	.L56
	add	x3, x3, 1
	cmp	x2, x3
	bne	.L52
	mov	w0, 0
	b	.L49
.L56:
	mov	w0, -1
	csneg	w0, w0, w0, cc
.L49:
	ret
.L53:
	mov	w0, 0
	b	.L49
	.size	k_memcmp, .-k_memcmp
	.align	2
	.global	k_crc32
	.type	k_crc32, %function
k_crc32:
	cbz	x1, .L61
	mov	x4, x0
	add	x5, x0, x1
	mov	w0, -1
	mov	w3, 33568
	movk	w3, 0xedb8, lsl 16
.L60:
	ldrb	w1, [x4]
	eor	w0, w0, w1
	mov	w2, 8
.L59:
	sbfx	x1, x0, 0, 1
	and	w1, w1, w3
	eor	w0, w1, w0, lsr 1
	subs	w2, w2, #1
	bne	.L59
	add	x4, x4, 1
	cmp	x4, x5
	bne	.L60
.L58:
	mvn	w0, w0
	ret
.L61:
	mov	w0, -1
	b	.L58
	.size	k_crc32, .-k_crc32
	.align	2
	.global	k_nibsq
	.type	k_nibsq, %function
k_nibsq:
	mov	x4, x0
	mov	w1, 0
	mov	x0, 0
	adrp	x3, .LANCHOR0
	add	x3, x3, :lo12:.LANCHOR0
.L65:
	lsr	x2, x4, x1
	and	x2, x2, 15
	ldrb	w2, [x3, x2]
	add	x0, x0, x2
	add	w1, w1, 4
	cmp	w1, 64
	bne	.L65
	ret
	.size	k_nibsq, .-k_nibsq
	.align	2
	.global	k_satadd
	.type	k_satadd, %function
k_satadd:
	sxtw	x1, w1
	add	x0, x1, w0, sxtw
	mov	x1, 2147483647
	cmp	x0, x1
	bgt	.L69
	mov	x1, -2147483648
	cmp	x0, x1
	csel	w0, w0, w1, ge
.L67:
	ret
.L69:
	mov	w0, 2147483647
	b	.L67
	.size	k_satadd, .-k_satadd
	.align	2
	.global	k_mulhi
	.type	k_mulhi, %function
k_mulhi:
	umulh	x0, x0, x1
	ret
	.size	k_mulhi, .-k_mulhi
	.section	.rodata
	.align	3
	.set	.LANCHOR0,. + 0
	.type	sq, %object
	.size	sq, 16
sq:
	.byte	0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225
	.ident	"GCC: (xPack GNU AArch64 Embedded GCC x86_64) 15.2.1 20251203"
