# alias_l with the second load reused from the first (store-to-load forwarding past *q).
#: fn alias_r [p, q]
#:   in     a0: int(p), a1: int(q)
#:   borrow p ↦ bytes[8] ro
#:   borrow q ↦ bytes[8] rw
#:   where  8 ∣ p, 8 ∣ q
#:   out    a0: int
#:   stack  0
	.text
	.globl	alias_r
	.p2align	2
	.type	alias_r,@function
alias_r:
	ld	a2, 0(a0)
	li	a3, 1
	sd	a3, 0(a1)
	slli	a0, a2, 1
	ret
.Lfunc_end0:
	.size	alias_r, .Lfunc_end0-alias_r
