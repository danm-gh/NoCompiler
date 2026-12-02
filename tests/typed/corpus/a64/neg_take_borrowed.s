# A-8 negative: o1_take_give whose `pass` only borrowed the buffer it hands to `sink` to keep.
#! expect sink: assumed
#! expect pass: reject call-cap
#: unsafe fn sink [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   take   ρ ↦ bytes[n] rw
#:   where  0 ≤ n
#:   stack  0
#: fn pass [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[n] rw
#:   where  0 ≤ n
#:   stack  0
	.text

	.globl	sink
	.p2align	2
	.type	sink,@function
sink:
	ret
.Lfunc_end2:
	.size	sink, .Lfunc_end2-sink

	.globl	pass
	.p2align	2
	.type	pass,@function
pass:
	b	sink
.Lfunc_end1:
	.size	pass, .Lfunc_end1-pass
