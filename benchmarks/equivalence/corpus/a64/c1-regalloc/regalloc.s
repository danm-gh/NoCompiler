// C1 register allocation (AArch64). NAME_l original, NAME_r transformed, NAME_bad wrong.
	.text
	.p2align 2

	.globl rename_l
rename_l:
	add	x2, x0, x1
	mul	x3, x2, x2
	sub	x0, x3, x0
	ret
	.globl rename_r
rename_r:
	add	x9, x1, x0
	mul	x10, x9, x9
	sub	x0, x10, x0
	ret
	.globl rename_bad
rename_bad:
	add	x9, x1, x0
	mul	x10, x9, x9
	sub	x0, x10, x1
	ret

	.globl spill_l
spill_l:
	add	x2, x0, x1
	eor	x3, x0, x1
	mul	x0, x2, x3
	ret
	.globl spill_r
spill_r:
	sub	sp, sp, #16
	add	x2, x0, x1
	str	x2, [sp, #8]
	eor	x2, x0, x1
	str	x2, [sp]
	ldr	x3, [sp, #8]
	ldr	x2, [sp]
	mul	x0, x3, x2
	add	sp, sp, #16
	ret

	.globl calleesaved_l
calleesaved_l:
	lsl	x2, x0, #3
	sub	x0, x2, x1
	ret
	.globl calleesaved_r
calleesaved_r:
	str	x19, [sp, #-16]!
	lsl	x19, x0, #3
	sub	x0, x19, x1
	ldr	x19, [sp], #16
	ret
	.globl calleesaved_bad
calleesaved_bad:
	lsl	x19, x0, #3
	sub	x0, x19, x1
	ret

	.globl loopregs_l
loopregs_l:
	mov	x2, #0
	cbz	x1, 2f
1:	ldr	x3, [x0], #8
	add	x2, x2, x3
	subs	x1, x1, #1
	b.ne	1b
2:	mov	x0, x2
	ret
	.globl loopregs_r
loopregs_r:
	mov	x10, x0
	mov	x0, xzr
	cbz	x1, 2f
1:	ldr	x9, [x10]
	add	x10, x10, #8
	add	x0, x9, x0
	sub	x1, x1, #1
	cbnz	x1, 1b
2:	ret

	.globl loopspill_r
loopspill_r:
	sub	sp, sp, #32
	str	xzr, [sp, #8]
	str	x0, [sp, #16]
	cbz	x1, 2f
1:	ldr	x9, [sp, #16]
	ldr	x10, [x9]
	ldr	x11, [sp, #8]
	add	x11, x11, x10
	str	x11, [sp, #8]
	add	x9, x9, #8
	str	x9, [sp, #16]
	sub	x1, x1, #1
	cbnz	x1, 1b
2:	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
	.globl loopspill_bad
loopspill_bad:
	sub	sp, sp, #32
	str	xzr, [sp, #8]
	str	x0, [sp, #16]
	cbz	x1, 2f
1:	ldr	x9, [sp, #16]
	ldr	x10, [x9]
	ldr	x11, [sp, #8]
	add	x11, x11, x10
	str	x11, [sp, #16]
	add	x9, x9, #8
	str	x9, [sp, #16]
	sub	x1, x1, #1
	cbnz	x1, 1b
2:	ldr	x0, [sp, #8]
	add	sp, sp, #32
	ret
