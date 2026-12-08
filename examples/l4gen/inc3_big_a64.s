# Out-of-place candidate for `inc3` in caller_oop_a64.elf: 5 words (20 bytes), strictly larger than
# `inc3`'s 12-byte slot; placed automatically into dead `.text` space (`unused_helper`).
#: fn inc3 [x]
#:   in     x0: int(x)
#:   out    x0: int
#:   stack  0
	.text
	.globl	inc3
	.p2align	2
inc3:
	add	x0, x0, #1
	nop
	nop
	add	x0, x0, #2
	ret
