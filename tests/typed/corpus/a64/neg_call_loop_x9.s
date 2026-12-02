# A-8 negative: o1_call_loop with the loop counter in x9, which a callee need not keep: after
# the call x9 is unknown and the invariant does not hold after an iteration.
#! expect put: assumed
#! expect emit: reject loop-inv
#: unsafe fn put [c]
#:   in     x0: int(c)
#:   stack  0
#: fn emit [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[n] ro
#:   stack  32
	.text
	.globl	put
	.p2align	2
	.type	put,@function
put:
	ret
.Lfunc_end1:
	.size	put, .Lfunc_end1-put
	.globl	emit
	.p2align	2
	.type	emit,@function
emit:
	stp	x29, x30, [sp, #-32]!
	cmp	x1, #1
	stp	x20, x19, [sp, #16]
	mov	x29, sp
	b.lt	.LBB0_3
	mov	x9, x1
	mov	x20, x0
.LBB0_2:
	#: inv [k] x20: int(ρ + n − k), x9: int(k) where 1 ≤ k ≤ n decreases k
	ldrb	w0, [x20], #1
	bl	put
	subs	x9, x9, #1
	b.ne	.LBB0_2
.LBB0_3:
	ldp	x20, x19, [sp, #16]
	ldp	x29, x30, [sp], #32
	ret
.Lfunc_end0:
	.size	emit, .Lfunc_end0-emit

