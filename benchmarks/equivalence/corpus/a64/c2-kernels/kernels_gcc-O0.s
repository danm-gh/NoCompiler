	.arch armv8.2-a+dotprod+crc
	.file	"kernels.c"
	.text
	.align	2
	.global	k_sum
	.type	k_sum, %function
k_sum:
	sub	sp, sp, #32
	str	x0, [sp, 8]
	str	x1, [sp]
	str	xzr, [sp, 24]
	str	xzr, [sp, 16]
	b	.L2
.L3:
	ldr	x0, [sp, 16]
	lsl	x0, x0, 3
	ldr	x1, [sp, 8]
	add	x0, x1, x0
	ldr	x0, [x0]
	ldr	x1, [sp, 24]
	add	x0, x1, x0
	str	x0, [sp, 24]
	ldr	x0, [sp, 16]
	add	x0, x0, 1
	str	x0, [sp, 16]
.L2:
	ldr	x1, [sp, 16]
	ldr	x0, [sp]
	cmp	x1, x0
	bcc	.L3
	ldr	x0, [sp, 24]
	add	sp, sp, 32
	ret
	.size	k_sum, .-k_sum
	.align	2
	.global	k_dot
	.type	k_dot, %function
k_dot:
	sub	sp, sp, #48
	str	x0, [sp, 24]
	str	x1, [sp, 16]
	str	x2, [sp, 8]
	str	xzr, [sp, 40]
	str	xzr, [sp, 32]
	b	.L6
.L7:
	ldr	x0, [sp, 32]
	lsl	x0, x0, 3
	ldr	x1, [sp, 24]
	add	x0, x1, x0
	ldr	x1, [x0]
	ldr	x0, [sp, 32]
	lsl	x0, x0, 3
	ldr	x2, [sp, 16]
	add	x0, x2, x0
	ldr	x0, [x0]
	mul	x0, x1, x0
	ldr	x1, [sp, 40]
	add	x0, x1, x0
	str	x0, [sp, 40]
	ldr	x0, [sp, 32]
	add	x0, x0, 1
	str	x0, [sp, 32]
.L6:
	ldr	x1, [sp, 32]
	ldr	x0, [sp, 8]
	cmp	x1, x0
	bcc	.L7
	ldr	x0, [sp, 40]
	add	sp, sp, 48
	ret
	.size	k_dot, .-k_dot
	.align	2
	.global	k_fill
	.type	k_fill, %function
k_fill:
	sub	sp, sp, #48
	str	x0, [sp, 24]
	str	x1, [sp, 16]
	str	x2, [sp, 8]
	str	xzr, [sp, 40]
	b	.L10
.L11:
	ldr	x0, [sp, 40]
	lsl	x0, x0, 3
	ldr	x1, [sp, 24]
	add	x0, x1, x0
	ldr	x1, [sp, 8]
	str	x1, [x0]
	ldr	x0, [sp, 40]
	add	x0, x0, 1
	str	x0, [sp, 40]
.L10:
	ldr	x1, [sp, 40]
	ldr	x0, [sp, 16]
	cmp	x1, x0
	bcc	.L11
	nop
	nop
	add	sp, sp, 48
	ret
	.size	k_fill, .-k_fill
	.align	2
	.global	k_copy
	.type	k_copy, %function
k_copy:
	sub	sp, sp, #48
	str	x0, [sp, 24]
	str	x1, [sp, 16]
	str	x2, [sp, 8]
	str	xzr, [sp, 40]
	b	.L13
.L14:
	ldr	x0, [sp, 40]
	lsl	x0, x0, 3
	ldr	x1, [sp, 16]
	add	x1, x1, x0
	ldr	x0, [sp, 40]
	lsl	x0, x0, 3
	ldr	x2, [sp, 24]
	add	x0, x2, x0
	ldr	x1, [x1]
	str	x1, [x0]
	ldr	x0, [sp, 40]
	add	x0, x0, 1
	str	x0, [sp, 40]
.L13:
	ldr	x1, [sp, 40]
	ldr	x0, [sp, 8]
	cmp	x1, x0
	bcc	.L14
	nop
	nop
	add	sp, sp, 48
	ret
	.size	k_copy, .-k_copy
	.align	2
	.global	k_strnlen
	.type	k_strnlen, %function
k_strnlen:
	sub	sp, sp, #32
	str	x0, [sp, 8]
	str	x1, [sp]
	str	xzr, [sp, 24]
	b	.L16
.L18:
	ldr	x0, [sp, 24]
	add	x0, x0, 1
	str	x0, [sp, 24]
.L16:
	ldr	x1, [sp, 24]
	ldr	x0, [sp]
	cmp	x1, x0
	bcs	.L17
	ldr	x1, [sp, 8]
	ldr	x0, [sp, 24]
	add	x0, x1, x0
	ldrb	w0, [x0]
	cmp	w0, 0
	bne	.L18
.L17:
	ldr	x0, [sp, 24]
	add	sp, sp, 32
	ret
	.size	k_strnlen, .-k_strnlen
	.align	2
	.global	k_clamp
	.type	k_clamp, %function
k_clamp:
	sub	sp, sp, #32
	str	x0, [sp, 24]
	str	x1, [sp, 16]
	str	x2, [sp, 8]
	ldr	x1, [sp, 24]
	ldr	x0, [sp, 16]
	cmp	x1, x0
	blt	.L21
	ldr	x0, [sp, 8]
	ldr	x2, [sp, 24]
	ldr	x1, [sp, 24]
	cmp	x2, x0
	csel	x0, x1, x0, le
	b	.L23
.L21:
	ldr	x0, [sp, 16]
.L23:
	add	sp, sp, 32
	ret
	.size	k_clamp, .-k_clamp
	.align	2
	.global	k_absdiff
	.type	k_absdiff, %function
k_absdiff:
	sub	sp, sp, #16
	str	x0, [sp, 8]
	str	x1, [sp]
	ldr	x1, [sp, 8]
	ldr	x0, [sp]
	cmp	x1, x0
	ble	.L25
	ldr	x1, [sp, 8]
	ldr	x0, [sp]
	sub	x0, x1, x0
	b	.L27
.L25:
	ldr	x1, [sp]
	ldr	x0, [sp, 8]
	sub	x0, x1, x0
.L27:
	add	sp, sp, 16
	ret
	.size	k_absdiff, .-k_absdiff
	.align	2
	.global	k_popcount
	.type	k_popcount, %function
k_popcount:
	sub	sp, sp, #32
	str	x0, [sp, 8]
	str	xzr, [sp, 24]
	b	.L29
.L30:
	ldr	x0, [sp, 8]
	sub	x0, x0, #1
	ldr	x1, [sp, 8]
	and	x0, x1, x0
	str	x0, [sp, 8]
	ldr	x0, [sp, 24]
	add	x0, x0, 1
	str	x0, [sp, 24]
.L29:
	ldr	x0, [sp, 8]
	cmp	x0, 0
	bne	.L30
	ldr	x0, [sp, 24]
	add	sp, sp, 32
	ret
	.size	k_popcount, .-k_popcount
	.align	2
	.global	k_maxv
	.type	k_maxv, %function
k_maxv:
	sub	sp, sp, #32
	str	x0, [sp, 8]
	str	x1, [sp]
	ldr	x0, [sp, 8]
	ldr	x0, [x0]
	str	x0, [sp, 24]
	mov	x0, 1
	str	x0, [sp, 16]
	b	.L33
.L35:
	ldr	x0, [sp, 16]
	lsl	x0, x0, 3
	ldr	x1, [sp, 8]
	add	x0, x1, x0
	ldr	x0, [x0]
	ldr	x1, [sp, 24]
	cmp	x1, x0
	bge	.L34
	ldr	x0, [sp, 16]
	lsl	x0, x0, 3
	ldr	x1, [sp, 8]
	add	x0, x1, x0
	ldr	x0, [x0]
	str	x0, [sp, 24]
.L34:
	ldr	x0, [sp, 16]
	add	x0, x0, 1
	str	x0, [sp, 16]
.L33:
	ldr	x1, [sp, 16]
	ldr	x0, [sp]
	cmp	x1, x0
	bcc	.L35
	ldr	x0, [sp, 24]
	add	sp, sp, 32
	ret
	.size	k_maxv, .-k_maxv
	.align	2
	.global	k_bytesum
	.type	k_bytesum, %function
k_bytesum:
	sub	sp, sp, #32
	str	x0, [sp, 8]
	str	x1, [sp]
	str	xzr, [sp, 24]
	str	xzr, [sp, 16]
	b	.L38
.L39:
	ldr	x1, [sp, 8]
	ldr	x0, [sp, 16]
	add	x0, x1, x0
	ldrsb	w0, [x0]
	sxtb	x0, w0
	ldr	x1, [sp, 24]
	add	x0, x1, x0
	str	x0, [sp, 24]
	ldr	x0, [sp, 16]
	add	x0, x0, 1
	str	x0, [sp, 16]
.L38:
	ldr	x1, [sp, 16]
	ldr	x0, [sp]
	cmp	x1, x0
	bcc	.L39
	ldr	x0, [sp, 24]
	add	sp, sp, 32
	ret
	.size	k_bytesum, .-k_bytesum
	.align	2
	.global	k_axpy32
	.type	k_axpy32, %function
k_axpy32:
	sub	sp, sp, #48
	str	x0, [sp, 24]
	str	x1, [sp, 16]
	str	w2, [sp, 12]
	str	x3, [sp]
	str	xzr, [sp, 40]
	b	.L42
.L43:
	ldr	x0, [sp, 40]
	lsl	x0, x0, 2
	ldr	x1, [sp, 24]
	add	x0, x1, x0
	ldr	w2, [x0]
	ldr	x0, [sp, 40]
	lsl	x0, x0, 2
	ldr	x1, [sp, 16]
	add	x0, x1, x0
	ldr	w1, [x0]
	ldr	w0, [sp, 12]
	mul	w1, w1, w0
	ldr	x0, [sp, 40]
	lsl	x0, x0, 2
	ldr	x3, [sp, 24]
	add	x0, x3, x0
	add	w1, w2, w1
	str	w1, [x0]
	ldr	x0, [sp, 40]
	add	x0, x0, 1
	str	x0, [sp, 40]
.L42:
	ldr	x1, [sp, 40]
	ldr	x0, [sp]
	cmp	x1, x0
	bcc	.L43
	nop
	nop
	add	sp, sp, 48
	ret
	.size	k_axpy32, .-k_axpy32
	.align	2
	.global	k_memcmp
	.type	k_memcmp, %function
k_memcmp:
	sub	sp, sp, #48
	str	x0, [sp, 24]
	str	x1, [sp, 16]
	str	x2, [sp, 8]
	str	xzr, [sp, 40]
	b	.L45
.L50:
	ldr	x1, [sp, 24]
	ldr	x0, [sp, 40]
	add	x0, x1, x0
	ldrb	w1, [x0]
	ldr	x2, [sp, 16]
	ldr	x0, [sp, 40]
	add	x0, x2, x0
	ldrb	w0, [x0]
	cmp	w1, w0
	beq	.L46
	ldr	x1, [sp, 24]
	ldr	x0, [sp, 40]
	add	x0, x1, x0
	ldrb	w1, [x0]
	ldr	x2, [sp, 16]
	ldr	x0, [sp, 40]
	add	x0, x2, x0
	ldrb	w0, [x0]
	cmp	w1, w0
	bcs	.L47
	mov	w0, -1
	b	.L49
.L47:
	mov	w0, 1
	b	.L49
.L46:
	ldr	x0, [sp, 40]
	add	x0, x0, 1
	str	x0, [sp, 40]
.L45:
	ldr	x1, [sp, 40]
	ldr	x0, [sp, 8]
	cmp	x1, x0
	bcc	.L50
	mov	w0, 0
.L49:
	add	sp, sp, 48
	ret
	.size	k_memcmp, .-k_memcmp
	.align	2
	.global	k_crc32
	.type	k_crc32, %function
k_crc32:
	sub	sp, sp, #48
	str	x0, [sp, 8]
	str	x1, [sp]
	mov	w0, -1
	str	w0, [sp, 44]
	str	xzr, [sp, 32]
	b	.L52
.L55:
	ldr	x1, [sp, 8]
	ldr	x0, [sp, 32]
	add	x0, x1, x0
	ldrb	w0, [x0]
	mov	w1, w0
	ldr	w0, [sp, 44]
	eor	w0, w0, w1
	str	w0, [sp, 44]
	str	wzr, [sp, 28]
	b	.L53
.L54:
	ldr	w0, [sp, 44]
	lsr	w1, w0, 1
	ldr	w0, [sp, 44]
	and	w0, w0, 1
	neg	w2, w0
	mov	w0, 33568
	movk	w0, 0xedb8, lsl 16
	and	w0, w2, w0
	eor	w0, w1, w0
	str	w0, [sp, 44]
	ldr	w0, [sp, 28]
	add	w0, w0, 1
	str	w0, [sp, 28]
.L53:
	ldr	w0, [sp, 28]
	cmp	w0, 7
	ble	.L54
	ldr	x0, [sp, 32]
	add	x0, x0, 1
	str	x0, [sp, 32]
.L52:
	ldr	x1, [sp, 32]
	ldr	x0, [sp]
	cmp	x1, x0
	bcc	.L55
	ldr	w0, [sp, 44]
	mvn	w0, w0
	add	sp, sp, 48
	ret
	.size	k_crc32, .-k_crc32
	.section	.rodata
	.align	3
	.type	sq, %object
	.size	sq, 16
sq:
	.byte	0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225
	.text
	.align	2
	.global	k_nibsq
	.type	k_nibsq, %function
k_nibsq:
	sub	sp, sp, #32
	str	x0, [sp, 8]
	str	xzr, [sp, 24]
	str	wzr, [sp, 20]
	b	.L58
.L59:
	ldr	w0, [sp, 20]
	lsl	w0, w0, 2
	ldr	x1, [sp, 8]
	lsr	x0, x1, x0
	and	x0, x0, 15
	adrp	x1, sq
	add	x1, x1, :lo12:sq
	ldrb	w0, [x1, x0]
	and	x0, x0, 255
	ldr	x1, [sp, 24]
	add	x0, x1, x0
	str	x0, [sp, 24]
	ldr	w0, [sp, 20]
	add	w0, w0, 1
	str	w0, [sp, 20]
.L58:
	ldr	w0, [sp, 20]
	cmp	w0, 15
	ble	.L59
	ldr	x0, [sp, 24]
	add	sp, sp, 32
	ret
	.size	k_nibsq, .-k_nibsq
	.align	2
	.global	k_satadd
	.type	k_satadd, %function
k_satadd:
	sub	sp, sp, #32
	str	w0, [sp, 12]
	str	w1, [sp, 8]
	ldrsw	x1, [sp, 12]
	ldrsw	x0, [sp, 8]
	add	x0, x1, x0
	str	x0, [sp, 24]
	ldr	x1, [sp, 24]
	mov	x0, 2147483647
	cmp	x1, x0
	bgt	.L62
	ldr	x1, [sp, 24]
	mov	x0, -2147483648
	cmp	x1, x0
	blt	.L63
	ldr	x0, [sp, 24]
	b	.L65
.L63:
	mov	w0, -2147483648
	b	.L65
.L62:
	mov	w0, 2147483647
.L65:
	add	sp, sp, 32
	ret
	.size	k_satadd, .-k_satadd
	.align	2
	.global	k_mulhi
	.type	k_mulhi, %function
k_mulhi:
	sub	sp, sp, #16
	str	x0, [sp, 8]
	str	x1, [sp]
	ldr	x0, [sp, 8]
	mov	x4, x0
	mov	x5, 0
	ldr	x0, [sp]
	mov	x2, x0
	mov	x3, 0
	mul	x1, x4, x2
	umulh	x0, x4, x2
	madd	x0, x5, x2, x0
	madd	x0, x4, x3, x0
	mov	x8, x1
	mov	x9, x0
	mov	x6, x9
	mov	x7, 0
	mov	x0, x6
	add	sp, sp, 16
	ret
	.size	k_mulhi, .-k_mulhi
	.ident	"GCC: (xPack GNU AArch64 Embedded GCC x86_64) 15.2.1 20251203"
