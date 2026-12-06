# The low bit of x (parity_l.s computes it as the low bit of x·x).
	.text
	.globl	parity_r
	.p2align	2
	.type	parity_r,@function
parity_r:
	andi	a0, a0, 1
	ret
.Lfunc_end0:
	.size	parity_r, .Lfunc_end0-parity_r
