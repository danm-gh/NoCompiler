# i + j may be 6, one past the 6-byte region.
#! expect w_bad: reject mem-bounds
#: fn w_bad [p, i, j] in a0: int(p), a1: int(i), a2: int(j) borrow p |-> bytes[6] ro where 0 <= i < 4, 0 <= j < 4 out a0: int stack 0
	.text
	.globl w_bad
	.type w_bad,@function
w_bad:
	addw a1, a1, a2
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size w_bad, .-w_bad
