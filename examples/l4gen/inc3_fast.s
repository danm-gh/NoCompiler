# Candidate for `inc3` in caller.elf: one add, then a no-op to keep the size (3 words, in place).
#: fn inc3 [x]
#:   in     a0: int(x)
#:   out    a0: int
#:   stack  0
	.text
	.globl	inc3
	.p2align	2
inc3:
	addi	a0, a0, 3
	addi	zero, zero, 0
	ret
