# Level-2 in-place example (build.sh): add3 in a 16-byte slot, unchanged code (twice) and data (k) after it; the original.
	.text
	.globl	add3
	.p2align	4
	.type	add3,@function
add3:
	addi	a0, a0, 3
	ret
	.p2align	4	# the slot: the symbol covers 16 bytes in every version
	.size	add3, .-add3
	.p2align	4
	.globl	twice
	.type	twice,@function
twice:
	slli	a0, a0, 1
	ret
	.size	twice, .-twice
	.section	.rodata
	.globl	k
k:
	.word	42
