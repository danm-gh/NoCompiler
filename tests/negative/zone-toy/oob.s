#: fn f [ρ, x]
#:   in     a0: int(ρ), a1: int(x)
#:   borrow ρ ↦ bytes[8] ro
#:   where  8 ∣ ρ
#:   out    a0: int
#:   stack  16
#:   frame  16 slots 0, 8
	.text
	.globl	f
	.p2align	2
f:
	addi	sp, sp, -16
	sd	a1, 0(sp)
	ld	t0, 0(a0)
	ld	t1, 8(a0)
	add	a0, t0, a1
	addi	sp, sp, 16
	ret
