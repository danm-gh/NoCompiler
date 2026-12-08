# one taken heap unit given twice (x0 and x1 the same unit)
#! target aarch64
#! expect give_heap_twice: reject ret-out
#: fn give_heap_twice [p]
#:   in     x0: int(p)
#:   borrow Heap
#:   take   p ↦ bytes[8] rw heap
#:   out    x0: int(q), x1: int(r)
#:   give   q ↦ bytes[8] rw heap
#:   give   r ↦ bytes[8] rw heap
#:   stack  0
	.text
	.globl	give_heap_twice
	.p2align	2
	.type	give_heap_twice,@function
give_heap_twice:
	mov	x1, x0
	ret
	.size	give_heap_twice, .-give_heap_twice
