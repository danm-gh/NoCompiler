# The index is not checked against the length in the header field (I43).
#! expect rd: reject mem-bounds
#: fn rd [p, b0, b1, b2, b3, i] in a0: int(p), a1: u64(i) borrow p |-> bytes[40] ro {4: u8(b0), 5: u8(b1), 6: u8(b2), 7: u8(b3)}, p |-> bytes[16777216*b0 + 65536*b1 + 256*b2 + b3] ro where 0 <= b0 < 256, 0 <= b1 < 256, 0 <= b2 < 256, 0 <= b3 < 256 out a0: int stack 0
	.text
	.globl rd
	.type rd,@function
rd:
	add	a0, a0, a1
	lbu	a0, 0(a0)
	ret
	.size rd, .-rd
