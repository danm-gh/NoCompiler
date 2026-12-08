# The taken unit is freed, then given back: no own unit is left to give.
#! target aarch64
#! expect free: assumed
#! expect give_freed: reject ret-out
#: unsafe fn free [p, n]
#:   in     x0: int(p)
#:   take   p ↦ bytes[n] rw heap
#:   borrow Heap
#:   stack  64
#: fn give_freed [p]
#:   in     x0: int(p)
#:   borrow Heap
#:   take   p ↦ bytes[8] rw heap
#:   out    x0: int(q)
#:   give   q ↦ bytes[8] rw heap
#:   stack  96
	.text
	.globl	free
	.p2align	2
	.type	free,@function
free:
	ret
	.size	free, .-free
	.globl	give_freed
	.p2align	2
	.type	give_freed,@function
give_freed:
	stp	x29, x30, [sp, #-16]!
	stp	x19, x20, [sp, #-16]!
	mov	x19, x0
	bl	free
	mov	x0, x19
	ldp	x19, x20, [sp], #16
	ldp	x29, x30, [sp], #16
	ret
	.size	give_freed, .-give_freed
