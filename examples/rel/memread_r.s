# Two loads from a borrowed buffer (multi-region test of a memory-reading candidate:
# docs/implementation/multi-region.md); the right side swaps the loads.
#: fn rd2 [ρ]
#:   in     a0: int(ρ)
#:   borrow ρ ↦ bytes[16] ro
#:   where  8 ∣ ρ
#:   out    a0: int
#:   stack  0
	.text
	.globl	rd2
	.p2align	2
	.type	rd2,@function
rd2:
	ld	a2, 8(a0)
	ld	a1, 0(a0)
	add	a0, a1, a2
	ret
.Lfunc_end0:
	.size	rd2, .Lfunc_end0-rd2
