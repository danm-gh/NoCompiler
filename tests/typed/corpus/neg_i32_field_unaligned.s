# A 4-byte field must be at a 4-byte aligned offset.
#! expect f: reject sig
#: fn f [p, n] in a0: int(p) borrow p |-> bytes[8] ro {2: i32(n)} out a0: int stack 0
	.text
	.globl f
	.type f,@function
f:
	ret
	.size f, .-f
