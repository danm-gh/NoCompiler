# i may be −1, so srai by 63 may give −1 (one byte before the region).
#! expect sm_bad: reject mem-bounds
#: fn sm_bad [p, i] in a0: int(p), a1: int(i) borrow p |-> bytes[1] ro where -1 <= i < 4 out a0: int stack 0
	.text
	.globl sm_bad
	.type sm_bad,@function
sm_bad:
	srai a1, a1, 63
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size sm_bad, .-sm_bad
