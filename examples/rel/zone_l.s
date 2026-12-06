# Entry-zone example (--entry-zone 16): f spills a1 to 8(sp); f′ (zone_r.s) to 0(sp).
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
	sd	a1, 8(sp)
	ld	a0, 0(a0)
	ld	a1, 8(sp)
	add	a0, a0, a1
	addi	sp, sp, 16
	ret
