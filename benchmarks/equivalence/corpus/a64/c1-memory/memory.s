// C1 memory layout and memory operations (AArch64). NAME_l original, NAME_r transformed, NAME_bad wrong.
	.text
	.p2align 2

	.globl storeswap_l
storeswap_l:
	str	x1, [x0]
	str	x2, [x0, #8]
	ret
	.globl storeswap_r
storeswap_r:
	stp	x1, x2, [x0]
	ret

	.globl storeptr_l
storeptr_l:
	str	x2, [x0]
	str	x3, [x1]
	ret
	.globl storeptr_r
storeptr_r:
	str	x3, [x1]
	str	x2, [x0]
	ret

	.globl forward_l
forward_l:
	str	x1, [x0]
	ldr	x0, [x0]
	ret
	.globl forward_r
forward_r:
	str	x1, [x0]
	mov	x0, x1
	ret

	.globl rle_l
rle_l:
	ldr	x1, [x0]
	ldr	x2, [x0]
	mul	x0, x1, x2
	ret
	.globl rle_r
rle_r:
	ldr	x1, [x0]
	mul	x0, x1, x1
	ret

	.globl reuse_l
reuse_l:
	ldr	x3, [x1]
	str	x2, [x0]
	ldr	x4, [x1]
	add	x0, x3, x4
	ret
	.globl reuse_r
reuse_r:
	ldr	x3, [x1]
	str	x2, [x0]
	lsl	x0, x3, #1
	ret

	.globl storemerge_l
storemerge_l:
	strb	w1, [x0]
	lsr	x9, x1, #8
	strb	w9, [x0, #1]
	lsr	x9, x1, #16
	strb	w9, [x0, #2]
	lsr	x9, x1, #24
	strb	w9, [x0, #3]
	lsr	x9, x1, #32
	strb	w9, [x0, #4]
	lsr	x9, x1, #40
	strb	w9, [x0, #5]
	lsr	x9, x1, #48
	strb	w9, [x0, #6]
	lsr	x9, x1, #56
	strb	w9, [x0, #7]
	ret
	.globl storemerge_r
storemerge_r:
	str	x1, [x0]
	ret
	.globl storemerge_bad
storemerge_bad:
	str	w1, [x0]
	ret

	.globl loadwiden_l
loadwiden_l:
	ldrb	w1, [x0]
	ldrb	w2, [x0, #1]
	orr	x0, x1, x2, lsl #8
	ret
	.globl loadwiden_r
loadwiden_r:
	ldrh	w0, [x0]
	ret
	.globl loadwiden_bad
loadwiden_bad:
	ldrsh	x0, [x0]
	ret

	.globl frame_l
frame_l:
	sub	sp, sp, #16
	str	x0, [sp]
	str	x1, [sp, #8]
	ldr	x2, [sp]
	ldr	x3, [sp, #8]
	sub	x0, x2, x3
	add	sp, sp, #16
	ret
	.globl frame_r
frame_r:
	sub	sp, sp, #32
	stp	x1, x0, [sp, #16]
	ldp	x3, x2, [sp, #16]
	sub	x0, x2, x3
	add	sp, sp, #32
	ret

	.globl copy8_l
copy8_l:
	cbz	x2, 2f
1:	ldrb	w9, [x1], #1
	strb	w9, [x0], #1
	subs	x2, x2, #1
	b.ne	1b
2:	ret
	.globl copy8_r
copy8_r:
	lsr	x2, x2, #3
	cbz	x2, 2f
1:	ldr	x9, [x1], #8
	str	x9, [x0], #8
	subs	x2, x2, #1
	b.ne	1b
2:	ret
