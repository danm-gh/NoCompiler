# Out-of-place candidate for `inc3` in caller_oop.elf: 5 words (20 bytes), strictly larger than
# `inc3`'s 12-byte slot; placed automatically into dead `.text` space (`unused_helper`).
#: fn inc3 [x]
#:   in     a0: int(x)
#:   out    a0: int
#:   stack  0
	.text
	.globl	inc3
	.p2align	2
inc3:
	addi	a0, a0, 1
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	a0, a0, 2
	ret
