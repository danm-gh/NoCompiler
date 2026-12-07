# Multi-region L4 example (AArch64; `verify caller2_a64.elf:inc3,mul5 …`): `_start` calls
# `inc3` and `mul5` and exits via `svc #0` (Linux exit 93); both functions are replaced in one file.
	.text
	.globl	_start
	.p2align	2
_start:
	mov	x0, #5
	bl	inc3
	bl	mul5
	bl	inc3
	mov	x8, #93
	svc	#0
	.globl	inc3
	.type	inc3,%function
	.p2align	2
inc3:
	add	x0, x0, #1
	add	x0, x0, #2
	ret
	.size	inc3, .-inc3
	.globl	mul5
	.type	mul5,%function
	.p2align	2
mul5:
	lsl	x1, x0, #2
	add	x0, x1, x0
	ret
	.size	mul5, .-mul5
