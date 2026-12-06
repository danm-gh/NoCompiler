# Entry-zone example: f′ of zone_l.s, spilling to 0(sp) and loading into t0.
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
	ld	a1, 0(sp)
	add	a0, t0, a1
	addi	sp, sp, 16
	ret
