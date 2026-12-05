#: fn memcmp [l, r, n]
#:   in     a0: int(l), a1: int(r), a2: int(n)
#:   borrow l |-> bytes[n] ro
#:   borrow r |-> bytes[n] ro
#:   out    a0: int
#:   stack  16
#:   frame  16 slots 8
#: fn bcmp [l, r, n]
#:   in     a0: int(l), a1: int(r), a2: int(n)
#:   borrow l |-> bytes[n] ro
#:   borrow r |-> bytes[n] ro
#:   out    a0: int
#:   stack  16
	.section .text.bcmp,"ax",@progbits
	.globl bcmp
	.p2align 2
	.type bcmp,@function
bcmp:
	tail	memcmp                  # 0: 00000317 00030067
	.size bcmp, .-bcmp
