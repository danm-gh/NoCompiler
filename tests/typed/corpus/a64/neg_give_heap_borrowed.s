# a heap give from a borrowed (not heap) range: no own unit
#! target aarch64
#! expect give_heap_borrowed: reject ret-out
#: fn give_heap_borrowed [p]
#:   in     x0: int(p)
#:   borrow Heap
#:   borrow p ↦ bytes[8] rw
#:   out    x0: int(q)
#:   give   q ↦ bytes[8] rw heap
#:   stack  0
	.text
	.globl	give_heap_borrowed
	.p2align	2
	.type	give_heap_borrowed,@function
give_heap_borrowed:
	ret
	.size	give_heap_borrowed, .-give_heap_borrowed
