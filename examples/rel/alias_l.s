# Two loads of *p around a store to *q: the second load sees the first one's value only when
# the bytes of q miss those of p, which the signature's capabilities say (q is writable, so it
# meets no other capability).
#: fn alias_l [p, q]
#:   in     a0: int(p), a1: int(q)
#:   borrow p ↦ bytes[8] ro
#:   borrow q ↦ bytes[8] rw
#:   where  8 ∣ p, 8 ∣ q
#:   out    a0: int
#:   stack  0
	.text
	.globl	alias_l
	.p2align	2
	.type	alias_l,@function
alias_l:
	ld	a2, 0(a0)
	li	a3, 1
	sd	a3, 0(a1)
	ld	a4, 0(a0)
	add	a0, a2, a4
	ret
.Lfunc_end0:
	.size	alias_l, .Lfunc_end0-alias_l
