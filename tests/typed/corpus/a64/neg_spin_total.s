# A-8 negative: o1_partial_spin declared total: its loop has no measure.
#! expect put: assumed
#! expect spin: reject loop-decreases
#: unsafe fn put [c]
#:   in     x0: int(c)
#:   stack  0
#: fn spin
#:   stack  32
	.text
	.globl	put
	.p2align	2
	.type	put,@function
put:
	ret
.Lfunc_end1:
	.size	put, .Lfunc_end1-put
	.globl	spin
	.p2align	2
	.type	spin,@function
spin:
	stp	x29, x30, [sp, #-32]!
	str	x19, [sp, #16]
	mov	x19, xzr
	mov	x29, sp
.LBB0_1:
	#: inv [i] x19: int(i)
	mov	x0, x19
	bl	put
	add	x19, x19, #1
	b	.LBB0_1
.Lfunc_end0:
	.size	spin, .Lfunc_end0-spin

