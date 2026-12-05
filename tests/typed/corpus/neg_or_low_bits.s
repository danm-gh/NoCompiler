# i | -8 = i - 8 for i < 8, so the access at +8 reaches byte 7, one past the 7-byte region.
#! expect or_bad: reject mem-bounds
#: fn or_bad [p, i] in a0: int(p), a1: int(i) borrow p |-> bytes[7] ro where 0 <= i < 8 out a0: int stack 0
	.text
	.globl or_bad
	.type or_bad,@function
or_bad:
	ori a1, a1, -8
	add a0, a0, a1
	lbu a0, 8(a0)
	ret
	.size or_bad, .-or_bad
