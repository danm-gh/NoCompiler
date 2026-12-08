# One stack argument declared: the second word above sp is not the function's to read.
#! expect f: reject mem-bounds
#: fn f [sa, b]
#:   in sp: int(sa)
#:   borrow sa |-> bytes[8] ro {0: int(b)}
#:   where sa <= 18446744073709551608
#:   out a0: int
#:   stack 0
	.text
	.globl f
	.type f,@function
f:
	ld a0, 8(sp)
	ret
	.size f, .-f
