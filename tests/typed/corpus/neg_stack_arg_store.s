# The argument area is borrowed read-only: no store into it.
#! expect f: reject mem-write
#: fn f [sa, b]
#:   in a0: int(b), sp: int(sa)
#:   borrow sa |-> bytes[8] ro {0: int(b)}
#:   where sa <= 18446744073709551608
#:   stack 0
	.text
	.globl f
	.type f,@function
f:
	sd a0, 0(sp)
	ret
	.size f, .-f
