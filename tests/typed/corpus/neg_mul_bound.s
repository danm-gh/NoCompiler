# i, j < 4 allow the product 9, one past the 9-byte region.
#! expect mul_bad: reject mem-bounds
#: fn mul_bad [p, i, j] in a0: int(p), a1: int(i), a2: int(j) borrow p |-> bytes[9] ro where 0 <= i < 4, 0 <= j < 4 out a0: int stack 0
	.text
	.globl mul_bad
	.type mul_bad,@function
mul_bad:
	mul a1, a1, a2
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size mul_bad, .-mul_bad
