# Level-2 example (build.sh): a0 + 4, not a replacement of add3.
	.text
	.globl	add3
	.p2align	2
	.type	add3,@function
add3:
	addi	a0, a0, 4
	ret
	.size	add3, .-add3
