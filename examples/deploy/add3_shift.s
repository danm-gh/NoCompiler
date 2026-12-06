# Level-2 example (build.sh): add3_l.s one word higher (a nop before it), for the check that a
# proof for one file fails on another.
	.text
	nop
	.globl	add3
	.p2align	2
	.type	add3,@function
add3:
	addi	a0, a0, 3
	ret
	.size	add3, .-add3
