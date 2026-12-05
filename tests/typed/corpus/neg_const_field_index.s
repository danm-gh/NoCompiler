# The constant byte field is 16, one past the 16-byte region.
#! expect cf_bad: reject mem-bounds
#: fn cf_bad [p] in a0: int(p) borrow p |-> bytes[16] ro {0: u8(16)} out a0: int stack 0
	.text
	.globl cf_bad
	.type cf_bad,@function
cf_bad:
	lbu a1, 0(a0)
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size cf_bad, .-cf_bad
