# A 4-byte signed field i32(n): the region after an 8-byte header holds n bytes, n read
# with lw (sign-extended) and used as the bound of an index check.
#! expect rd: accept
#: fn rd [p, n, i] in a0: int(p), a1: u64(i) borrow p |-> bytes[8] ro {4: i32(n)}, p |-> bytes[8 + n] ro where 0 <= n, 4 | p out a0: int stack 0
	.text
	.globl rd
	.type rd,@function
rd:
	lw	a2, 4(a0)
	bgeu	a1, a2, .Lout
	add	a0, a0, a1
	lbu	a0, 8(a0)
	ret
.Lout:
	li	a0, 0
	ret
	.size rd, .-rd
