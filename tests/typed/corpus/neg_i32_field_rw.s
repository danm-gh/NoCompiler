# A 4-byte field is only allowed on a read-only capability.
#! expect f: reject sig
#: fn f [p, n] in a0: int(p) borrow p |-> bytes[8] rw {0: i32(n)} out a0: int stack 0
	.text
	.globl f
	.type f,@function
f:
	ret
	.size f, .-f
