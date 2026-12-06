# Level-2 in-place example (build.sh): as inplace_r, but twice changed (outside the slot).
	.text
	.globl	add3
	.p2align	4
	.type	add3,@function
add3:
	addi	a0, a0, 1
	addi	a0, a0, 2
	ret
	.p2align	4	# the slot: the symbol covers 16 bytes in every version
	.size	add3, .-add3
	.p2align	4
	.globl	twice
	.type	twice,@function
twice:
	add	a0, a0, a0
	ret
	.size	twice, .-twice
	.section	.rodata
	.globl	k
k:
	.word	42
