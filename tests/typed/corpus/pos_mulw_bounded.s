# mulw of bounded operands: the product i*j < 2^31 is the result, an in-bounds index.
#! expect f: accept
#: fn f [p, i, j] in a0: int(p), a1: int(i), a2: int(j) borrow p |-> bytes[998001] ro where 0 <= i < 999, 0 <= j < 999 out a0: int stack 0
	.text
	.globl f
	.type f,@function
f:
	mulw	a1, a1, a2
	add	a0, a0, a1
	lbu	a0, 0(a0)
	ret
	.size f, .-f
