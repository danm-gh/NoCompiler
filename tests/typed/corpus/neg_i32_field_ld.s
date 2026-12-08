# An 8-byte load at a 4-byte field does not read the field's value: the result is not n.
#! expect f: reject ret-out
#: fn f [p, n] in a0: int(p) borrow p |-> bytes[8] ro {0: i32(n)} where 8 | p out a0: int(n) stack 0
	.text
	.globl f
	.type f,@function
f:
	ld	a0, 0(a0)
	ret
	.size f, .-f
