# Candidate for `mul5` in caller2_a64.elf: the same shift, the add's operands swapped (3 words, in place).
#: fn mul5 [x]
#:   in     x0: int(x)
#:   out    x0: int
#:   stack  0
	.text
	.globl	mul5
	.p2align	2
mul5:
	lsl	x1, x0, #2
	add	x0, x0, x1
	ret
