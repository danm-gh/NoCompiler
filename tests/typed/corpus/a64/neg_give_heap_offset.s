# the give starts 8 bytes into the unit
#! target aarch64
#! expect give_heap_offset: reject ret-out
#: fn give_heap_offset [p]
#:   in     x0: int(p)
#:   borrow Heap
#:   take   p ↦ bytes[16] rw heap
#:   out    x0: int(q)
#:   give   q ↦ bytes[8] rw heap
#:   stack  0
	.text
	.globl	give_heap_offset
	.p2align	2
	.type	give_heap_offset,@function
give_heap_offset:
	add	x0, x0, #8
	ret
	.size	give_heap_offset, .-give_heap_offset
