# Out-of-place L4 example (AArch64; `verify caller_oop_a64.elf:inc3 inc3_big_a64.s`): `_start` calls
# `inc3` and `mul5`; `unused_helper` is a dead 64-byte function in `.text` where a candidate larger
# than `inc3`'s 12-byte slot is placed automatically without changing the ELF layout.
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
	.globl	unused_helper
	.type	unused_helper,%function
	.p2align	2
unused_helper:
	add	x0, x0, #10
	add	x0, x0, #20
	add	x0, x0, #30
	add	x0, x0, #40
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	nop
	ret
	.size	unused_helper, .-unused_helper
