# The low bit of x·x is the low bit of x. The path checker's arithmetic is linear, so it cannot
# decide the equality of the results; parity.lem names a hand proof of that goal (parity.lean).
	.text
	.globl	parity_l
	.p2align	2
	.type	parity_l,@function
parity_l:
	mul	a0, a0, a0
	andi	a0, a0, 1
	ret
.Lfunc_end0:
	.size	parity_l, .Lfunc_end0-parity_l
