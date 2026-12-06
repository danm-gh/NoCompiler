# L4 generator example (nocompiler verify ORIG.elf:FUNC CAND.s, docs/implementation/replacement-notes.md §18): `_start` calls `inc3`
# twice and exits with the result; `inc3` (3 words) is the replaced function.
	.text
	.globl	_start
	.p2align	2
_start:
	addi	a0, zero, 5
	call	inc3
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
