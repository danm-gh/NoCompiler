# A byte field is only allowed on a read-only capability (I43).
#! expect f: reject sig
#: fn f [p, b] in a0: int(p) borrow p |-> bytes[8] rw {0: u8(b)} out a0: int stack 0
	.text
	.globl f
	.type f,@function
f:
	ret
	.size f, .-f
