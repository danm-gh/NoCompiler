# Tokens negative: o1_heap with a load through the pointer after free (use after free). The
# heap unit went to free with the call; no capability holds the bytes any more.
#! expect malloc: assumed
#! expect free: assumed
#! expect use_heap: reject mem-bounds
#: unsafe fn malloc [n]
#:   in     x0: int(n)
#:   borrow Heap
#:   where  0 ≤ n < 2^64
#:   out    x0: int(p)
#:   give   p ≠ 0 ⇒ p ↦ bytes[n] rw heap
#:   where  0 ≤ p < 2^64, 16 ∣ p
#:   stack  64
#: unsafe fn free [p, n]
#:   in     x0: int(p)
#:   take   p ↦ bytes[n] rw heap
#:   borrow Heap
#:   stack  64
#: fn use_heap []
#:   borrow Heap
#:   out    x0: int
#:   stack  96
	.text
	.globl	malloc
	.p2align	2
	.type	malloc,@function
malloc:
	mov	x0, xzr
	ret
	.size	malloc, .-malloc
	.globl	free
	.p2align	2
	.type	free,@function
free:
	ret
	.size	free, .-free
	.globl	use_heap
	.p2align	2
	.type	use_heap,@function
use_heap:
	stp	x29, x30, [sp, #-16]!
	stp	x19, x20, [sp, #-16]!
	mov	w0, #32
	bl	malloc
	cbz	x0, .LBB0_2
	mov	x19, x0
	str	xzr, [x0]
	bl	free
	ldr	x0, [x19]
	ldp	x19, x20, [sp], #16
	ldp	x29, x30, [sp], #16
	ret
.LBB0_2:
	mov	x0, #-1
	ldp	x19, x20, [sp], #16
	ldp	x29, x30, [sp], #16
	ret
