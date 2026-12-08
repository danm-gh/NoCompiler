# mulw of operands whose product can exceed 2^31: the low word wraps, not an in-bounds index.
#! expect f: reject mem-bounds
#: fn f [p, i, j] in a0: int(p), a1: int(i), a2: int(j) borrow p |-> bytes[2^40] ro where 0 <= i < 2^20, 0 <= j < 2^20 out a0: int stack 0
	.text
	.globl f
	.type f,@function
f:
	mulw	a1, a1, a2
	add	a0, a0, a1
	lbu	a0, 0(a0)
	ret
	.size f, .-f
