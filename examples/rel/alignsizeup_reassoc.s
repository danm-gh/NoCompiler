# Candidate for tflite::micro::AlignSizeUp(size_t, size_t) in person-orig (20 B at 0x87db4):
# size + alignment - 1 reassociated (the decrement first); the remainder and the result as in the
# original (5 words, in place).
#: fn align [n, a]
#:   in     a0: int(n), a1: int(a)
#:   out    a0: int
#:   stack  0
	.text
	.globl	align
	.p2align	2
align:
	addi	a0, a0, -1
	add	a0, a0, a1
	remu	a1, a0, a1
	sub	a0, a0, a1
	jalr	zero, 0(ra)
