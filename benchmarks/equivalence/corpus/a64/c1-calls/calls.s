// C1 calls inside one image (AArch64). helper(a, b) = 3a - b.
	.text
	.p2align 2
	.globl helper
helper:
	add	x0, x0, x0, lsl #1
	sub	x0, x0, x1
	ret

	.globl inline_l
inline_l:
	stp	x29, x30, [sp, #-32]!
	mov	x29, sp
	str	x19, [sp, #16]
	mov	x19, x2
	bl	helper
	add	x0, x0, x19
	ldr	x19, [sp, #16]
	ldp	x29, x30, [sp], #32
	ret
	.globl inline_r
inline_r:
	add	x0, x0, x0, lsl #1
	sub	x0, x0, x1
	add	x0, x0, x2
	ret
	.globl inline_bad
inline_bad:
	stp	x29, x30, [sp, #-32]!
	mov	x29, sp
	str	x19, [sp, #16]
	mov	x19, x2
	mov	x9, x0
	mov	x0, x1
	mov	x1, x9
	bl	helper
	add	x0, x0, x19
	ldr	x19, [sp, #16]
	ldp	x29, x30, [sp], #32
	ret

	.globl tail_l
tail_l:
	stp	x29, x30, [sp, #-16]!
	add	x0, x0, #1
	bl	helper
	ldp	x29, x30, [sp], #16
	ret
	.globl tail_r
tail_r:
	add	x0, x0, #1
	b	helper

	.globl outline_l
outline_l:
	add	x0, x0, x0, lsl #1
	sub	x0, x0, x1
	add	x0, x0, x2
	ret

	.globl twice_l
twice_l:
	stp	x29, x30, [sp, #-32]!
	str	x19, [sp, #16]
	mov	x19, x0
	bl	helper
	mov	x1, x19
	bl	helper
	ldr	x19, [sp, #16]
	ldp	x29, x30, [sp], #32
	ret
	.globl twice_r
twice_r:
	add	x9, x0, x0, lsl #1
	sub	x9, x9, x1
	add	x9, x9, x9, lsl #1
	sub	x0, x9, x0
	ret

	.globl frame_l
frame_l:
	mul	x0, x0, x1
	add	x0, x0, #5
	ret
	.globl frame_r
frame_r:
	stp	x29, x30, [sp, #-16]!
	mov	x29, sp
	mul	x0, x0, x1
	add	x0, x0, #5
	ldp	x29, x30, [sp], #16
	ret
