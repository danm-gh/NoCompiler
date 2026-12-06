# Candidate for `mul5` in caller2.elf: the same shift, the add's operands swapped (3 words, in place).
#: fn mul5 [x]
#:   in     a0: int(x)
#:   out    a0: int
#:   stack  0
	.text
	.globl	mul5
	.p2align	2
mul5:
	slli	t0, a0, 2
	add	a0, a0, t0
	ret
