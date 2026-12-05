# i may be 8, so the branch is taken and the access at p + i is out of bounds.
#! expect ie_bad: reject mem-bounds
#: fn ie_bad [p, i] in a0: int(p), a1: int(i) borrow p |-> bytes[8] ro where 0 <= i < 9 out a0: int stack 0
	.text
	.globl ie_bad
	.type ie_bad,@function
ie_bad:
	li t0, 4
	bgeu a1, t0, .Lbad_ie_bad
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
.Lbad_ie_bad:
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size ie_bad, .-ie_bad
