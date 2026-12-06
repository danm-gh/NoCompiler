	.arch armv8.2-a+dotprod+crc
	.file	"kernels.c"
	.text
	.align	2
	.global	k_sum
	.type	k_sum, %function
k_sum:
	mov	x3, x0
	mov	x2, 0
	mov	x0, 0
.L2:
	cmp	x2, x1
	bne	.L3
	ret
.L3:
	ldr	x4, [x3, x2, lsl 3]
	add	x2, x2, 1
	add	x0, x0, x4
	b	.L2
	.size	k_sum, .-k_sum
	.align	2
	.global	k_dot
	.type	k_dot, %function
k_dot:
	mov	x4, x0
	mov	x3, 0
	mov	x0, 0
.L5:
	cmp	x3, x2
	bne	.L6
	ret
.L6:
	ldr	x6, [x4, x3, lsl 3]
	ldr	x5, [x1, x3, lsl 3]
	add	x3, x3, 1
	madd	x0, x6, x5, x0
	b	.L5
	.size	k_dot, .-k_dot
	.align	2
	.global	k_fill
	.type	k_fill, %function
k_fill:
	mov	x3, 0
.L8:
	cmp	x3, x1
	bne	.L9
	ret
.L9:
	str	x2, [x0, x3, lsl 3]
	add	x3, x3, 1
	b	.L8
	.size	k_fill, .-k_fill
	.align	2
	.global	k_copy
	.type	k_copy, %function
k_copy:
	mov	x3, 0
.L11:
	cmp	x3, x2
	bne	.L12
	ret
.L12:
	ldr	x4, [x1, x3, lsl 3]
	str	x4, [x0, x3, lsl 3]
	add	x3, x3, 1
	b	.L11
	.size	k_copy, .-k_copy
	.align	2
	.global	k_strnlen
	.type	k_strnlen, %function
k_strnlen:
	mov	x3, x0
	mov	x0, 0
.L14:
	cmp	x0, x1
	beq	.L13
	ldrb	w2, [x3, x0]
	cbnz	w2, .L16
.L13:
	ret
.L16:
	add	x0, x0, 1
	b	.L14
	.size	k_strnlen, .-k_strnlen
	.align	2
	.global	k_clamp
	.type	k_clamp, %function
k_clamp:
	cmp	x0, x1
	blt	.L19
	cmp	x0, x2
	csel	x1, x0, x2, le
.L19:
	mov	x0, x1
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
	fmov	d31, x0
	cnt	v31.8b, v31.8b
	addv	b31, v31.8b
	fmov	x0, d31
	ret
	.size	k_popcount, .-k_popcount
	.align	2
	.global	k_maxv
	.type	k_maxv, %function
k_maxv:
	mov	x3, x0
	mov	x2, 1
	ldr	x0, [x0]
.L25:
	cmp	x2, x1
	bcc	.L26
	ret
.L26:
	ldr	x4, [x3, x2, lsl 3]
	add	x2, x2, 1
	cmp	x0, x4
	csel	x0, x0, x4, ge
	b	.L25
	.size	k_maxv, .-k_maxv
	.align	2
	.global	k_bytesum
	.type	k_bytesum, %function
k_bytesum:
	mov	x3, x0
	mov	x2, 0
	mov	x0, 0
.L28:
	cmp	x2, x1
	bne	.L29
	ret
.L29:
	ldrsb	x4, [x3, x2]
	add	x2, x2, 1
	add	x0, x0, x4
	b	.L28
	.size	k_bytesum, .-k_bytesum
	.align	2
	.global	k_axpy32
	.type	k_axpy32, %function
k_axpy32:
	mov	x4, 0
.L31:
	cmp	x4, x3
	bne	.L32
	ret
.L32:
	ldr	w6, [x0, x4, lsl 2]
	ldr	w5, [x1, x4, lsl 2]
	madd	w5, w2, w5, w6
	str	w5, [x0, x4, lsl 2]
	add	x4, x4, 1
	b	.L31
	.size	k_axpy32, .-k_axpy32
	.align	2
	.global	k_memcmp
	.type	k_memcmp, %function
k_memcmp:
	mov	x3, 0
.L34:
	cmp	x3, x2
	bne	.L37
	mov	w0, 0
	b	.L33
.L37:
	ldrb	w5, [x0, x3]
	ldrb	w4, [x1, x3]
	cmp	w5, w4
	beq	.L35
	mov	w0, -1
	csinc	w0, w0, wzr, cc
.L33:
	ret
.L35:
	add	x3, x3, 1
	b	.L34
	.size	k_memcmp, .-k_memcmp
	.align	2
	.global	k_crc32
	.type	k_crc32, %function
k_crc32:
	mov	w6, 33568
	mov	x3, 0
	mov	w2, -1
	movk	w6, 0xedb8, lsl 16
.L40:
	cmp	x3, x1
	bne	.L42
	mvn	w0, w2
	ret
.L42:
	ldrb	w4, [x0, x3]
	eor	w2, w2, w4
	mov	w4, 8
.L41:
	sbfx	x5, x2, 0, 1
	subs	w4, w4, #1
	and	w5, w5, w6
	eor	w2, w5, w2, lsr 1
	bne	.L41
	add	x3, x3, 1
	b	.L40
	.size	k_crc32, .-k_crc32
	.align	2
	.global	k_nibsq
	.type	k_nibsq, %function
k_nibsq:
	adrp	x3, .LANCHOR0
	add	x3, x3, :lo12:.LANCHOR0
	mov	x4, x0
	mov	w1, 0
	mov	x0, 0
.L45:
	lsr	x2, x4, x1
	and	x2, x2, 15
	add	w1, w1, 4
	ldrb	w2, [x3, x2]
	add	x0, x0, x2
	cmp	w1, 64
	bne	.L45
	ret
	.size	k_nibsq, .-k_nibsq
	.align	2
	.global	k_satadd
	.type	k_satadd, %function
k_satadd:
	sxtw	x1, w1
	add	x1, x1, w0, sxtw
	mov	x0, 2147483647
	cmp	x1, x0
	bgt	.L47
	mov	x0, -2147483648
	cmp	x1, x0
	csel	w0, w0, w1, lt
.L47:
	ret
	.size	k_satadd, .-k_satadd
	.align	2
	.global	k_mulhi
	.type	k_mulhi, %function
k_mulhi:
	umulh	x0, x0, x1
	ret
	.size	k_mulhi, .-k_mulhi
	.section	.rodata
	.set	.LANCHOR0,. + 0
	.type	sq, %object
	.size	sq, 16
sq:
	.byte	0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225
	.ident	"GCC: (xPack GNU AArch64 Embedded GCC x86_64) 15.2.1 20251203"
