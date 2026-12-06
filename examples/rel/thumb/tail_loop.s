	.syntax unified
	.thumb
	.text
	.globl sum
	.thumb_func
sum:
	movs	r2, #0
	cbz	r1, 2f
1:	ldr	r3, [r0], #4
	add	r2, r2, r3
	subs	r1, r1, #1
	bne	1b
2:	mov	r0, r2
	bx	lr
	.globl tail_l
	.thumb_func
tail_l:
	b.w	sum
	.globl tail_r
	.thumb_func
tail_r:
	movs	r2, #0
	cbz	r1, 2f
1:	ldr	r3, [r0], #4
	add	r2, r2, r3
	subs	r1, r1, #1
	bne	1b
2:	mov	r0, r2
	bx	lr
	.globl tail_bad
	.thumb_func
tail_bad:
	movs	r2, #1
	cbz	r1, 2f
1:	ldr	r3, [r0], #4
	add	r2, r2, r3
	subs	r1, r1, #1
	bne	1b
2:	mov	r0, r2
	bx	lr
