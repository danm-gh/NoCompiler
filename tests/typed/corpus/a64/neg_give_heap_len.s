# the give claims 8 bytes of a 16-byte unit: not the whole unit
#! target aarch64
#! expect give_heap_len: reject ret-out
#: fn give_heap_len [p]
#:   in     x0: int(p)
#:   borrow Heap
#:   take   p ↦ bytes[16] rw heap
#:   out    x0: int(q)
#:   give   q ↦ bytes[8] rw heap
#:   stack  0
	.text
	.globl	give_heap_len
	.p2align	2
	.type	give_heap_len,@function
give_heap_len:
	ret
	.size	give_heap_len, .-give_heap_len
