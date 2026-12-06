# Multi-region L4 example (`verify caller2.elf:inc3,mul5 …`, docs/implementation/multi-region.md): `_start` calls
# `inc3` and `mul5` and exits with the result; both functions are replaced in one file.
	.text
	.globl	_start
	.p2align	2
_start:
	addi	a0, zero, 5
	call	inc3
	call	mul5
	call	inc3
	addi	a7, zero, 93
	ecall
	.globl	inc3
	.type	inc3,@function
	.p2align	2
inc3:
	addi	a0, a0, 1
	addi	a0, a0, 2
	ret
	.size	inc3, .-inc3
	.globl	mul5
	.type	mul5,@function
	.p2align	2
mul5:
	slli	t0, a0, 2
	add	a0, t0, a0
	ret
	.size	mul5, .-mul5
