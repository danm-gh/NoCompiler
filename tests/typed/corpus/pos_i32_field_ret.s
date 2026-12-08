# lw at a 4-byte field i32(n) gives n.
#! expect f: accept
#: fn f [p, n] in a0: int(p) borrow p |-> bytes[8] ro {4: i32(n)} where 4 | p out a0: int(n) stack 0
	.text
	.globl f
	.type f,@function
f:
	lw	a0, 4(a0)
	ret
	.size f, .-f
