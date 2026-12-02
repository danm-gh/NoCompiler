	.text
	.globl sumL
	.p2align 2
sumL:
	cbz	x1, .LBB0_3
	mov	x8, x0
	mov	x0, xzr
.LBB0_2:
	ldr	x9, [x8], #8
	subs	x1, x1, #1
	add	x0, x9, x0
	b.ne	.LBB0_2
	ret
.LBB0_3:
	mov	x0, xzr
	ret
	.globl sumR
	.p2align 2
sumR:
	cbz	x1, .LR3
	mov	x8, #0
	mov	x9, #0
.LR2:
	ldr	x10, [x0, x8, lsl #3]
	add	x8, x8, #1
	add	x9, x9, x10
	cmp	x1, x8
	b.ne	.LR2
	mov	x0, x9
	ret
.LR3:
	mov	x0, #0
	ret
