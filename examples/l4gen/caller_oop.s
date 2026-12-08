# Out-of-place L4 example (RV64; `verify caller_oop.elf:inc3 inc3_big.s`): `_start` calls `inc3`
# and `mul5`; `unused_helper` is a dead 64-byte function in `.text` where a candidate larger than
# `inc3`'s 12-byte slot is placed automatically without changing the ELF layout.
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
	.globl	unused_helper
	.type	unused_helper,@function
	.p2align	2
unused_helper:
	addi	a0, a0, 10
	addi	a0, a0, 20
	addi	a0, a0, 30
	addi	a0, a0, 40
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	ret
	.size	unused_helper, .-unused_helper
