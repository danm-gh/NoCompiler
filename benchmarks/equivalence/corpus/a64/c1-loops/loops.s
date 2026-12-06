// C1 loop transformations (AArch64). NAME_l original, NAME_r transformed, NAME_bad wrong.
	.text
	.p2align 2

	.globl sum_l
sum_l:
	mov	x2, #0
	mov	x3, #0
1:	cmp	x3, x1
	b.hs	2f
	ldr	x9, [x0, x3, lsl #3]
	add	x2, x2, x9
	add	x3, x3, #1
	b	1b
2:	mov	x0, x2
	ret

	.globl rotate_r
rotate_r:
	mov	x2, #0
	cbz	x1, 2f
	mov	x3, #0
1:	ldr	x9, [x0, x3, lsl #3]
	add	x2, x2, x9
	add	x3, x3, #1
	cmp	x3, x1
	b.lo	1b
2:	mov	x0, x2
	ret

	.globl endptr_r
endptr_r:
	add	x1, x0, x1, lsl #3
	mov	x2, #0
	cmp	x0, x1
	b.hs	2f
1:	ldr	x9, [x0], #8
	add	x2, x2, x9
	cmp	x0, x1
	b.lo	1b
2:	mov	x0, x2
	ret

	.globl bound_bad
bound_bad:
	mov	x2, #0
	mov	x3, #0
1:	cmp	x1, x3
	b.lo	2f
	ldr	x9, [x0, x3, lsl #3]
	add	x2, x2, x9
	add	x3, x3, #1
	b	1b
2:	mov	x0, x2
	ret

	.globl unroll2_r
unroll2_r:
	mov	x2, #0
	lsr	x1, x1, #1
	cbz	x1, 2f
1:	ldp	x9, x10, [x0], #16
	add	x2, x2, x9
	add	x2, x2, x10
	subs	x1, x1, #1
	b.ne	1b
2:	mov	x0, x2
	ret

	.globl unroll4_r
unroll4_r:
	mov	x2, #0
	lsr	x3, x1, #2
	and	x1, x1, #3
	cbz	x3, 2f
1:	ldp	x9, x10, [x0]
	ldp	x11, x12, [x0, #16]
	add	x9, x9, x10
	add	x11, x11, x12
	add	x2, x2, x9
	add	x2, x2, x11
	add	x0, x0, #32
	subs	x3, x3, #1
	b.ne	1b
2:	cbz	x1, 4f
3:	ldr	x9, [x0], #8
	add	x2, x2, x9
	subs	x1, x1, #1
	b.ne	3b
4:	mov	x0, x2
	ret

	.globl licm_l
licm_l:
	mov	x3, #0
	cbz	x1, 2f
1:	ldr	x9, [x0], #8
	mul	x10, x2, x2
	add	x10, x10, #1
	madd	x3, x9, x10, x3
	subs	x1, x1, #1
	b.ne	1b
2:	mov	x0, x3
	ret
	.globl licm_r
licm_r:
	mov	x3, #0
	madd	x10, x2, x2, xzr
	add	x10, x10, #1
	cbz	x1, 2f
1:	ldr	x9, [x0], #8
	madd	x3, x9, x10, x3
	subs	x1, x1, #1
	b.ne	1b
2:	mov	x0, x3
	ret

	.globl ivsr_l
ivsr_l:
	mov	x2, #0
	mov	x3, #0
	cbz	x0, 2f
1:	madd	x2, x3, x1, x2
	add	x3, x3, #1
	cmp	x3, x0
	b.ne	1b
2:	mov	x0, x2
	ret
	.globl ivsr_r
ivsr_r:
	mov	x2, #0
	mov	x9, #0
	cbz	x0, 2f
1:	add	x2, x2, x9
	add	x9, x9, x1
	subs	x0, x0, #1
	b.ne	1b
2:	mov	x0, x2
	ret

	.globl gauss_l
gauss_l:
	mov	x1, #0
	mov	x2, #0
	cbz	x0, 2f
1:	add	x1, x1, x2
	add	x2, x2, #1
	cmp	x2, x0
	b.ne	1b
2:	mov	x0, x1
	ret
	.globl gauss_r
gauss_r:
	sub	x1, x0, #1
	tbnz	x0, #0, 1f
	lsr	x0, x0, #1
	mul	x0, x0, x1
	ret
1:	lsr	x1, x1, #1
	mul	x0, x0, x1
	ret

	.globl fuse_l
fuse_l:
	mov	x3, #0
	mov	x10, x2
	mov	x11, x0
	cbz	x10, 2f
1:	ldr	x9, [x11], #8
	add	x3, x3, x9
	subs	x10, x10, #1
	b.ne	1b
2:	mov	x4, #0
	mov	x10, x2
	cbz	x10, 4f
3:	ldr	x9, [x1], #8
	add	x4, x4, x9
	subs	x10, x10, #1
	b.ne	3b
4:	eor	x0, x3, x4
	ret
	.globl fuse_r
fuse_r:
	mov	x3, #0
	mov	x4, #0
	cbz	x2, 2f
1:	ldr	x9, [x0], #8
	ldr	x10, [x1], #8
	add	x3, x3, x9
	add	x4, x4, x10
	subs	x2, x2, #1
	b.ne	1b
2:	eor	x0, x3, x4
	ret
	.globl fuse_bad
fuse_bad:
	mov	x3, #0
	mov	x4, #0
	cbz	x2, 2f
1:	ldr	x9, [x0], #8
	ldr	x10, [x1], #8
	add	x3, x3, x9
	add	x4, x4, x10
	subs	x2, x2, #1
	b.ne	1b
2:	add	x0, x3, x4
	ret
