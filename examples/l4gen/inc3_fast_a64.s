# Candidate for `inc3` in caller2_a64.elf: one add, then a no-op to keep the size (3 words, in place).
#: fn inc3 [x]
#:   in     x0: int(x)
#:   out    x0: int
#:   stack  0
	.text
	.globl	inc3
	.p2align	2
inc3:
	add	x0, x0, #3
	nop
	ret
