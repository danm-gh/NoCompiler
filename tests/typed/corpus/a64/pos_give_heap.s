# A taken heap unit given back whole (Rust's Box moved through a function: global_alloc_probe's
# boxed_transfer): the give is the own unit, its base and length equal.
#! target aarch64
#! expect box_transfer: accept
#! expect box_keep: accept
#: fn box_transfer [p, v]
#:   in     x0: int(p), x1: int(v)
#:   borrow Heap
#:   take   p ↦ bytes[8] rw heap
#:   where  p ≠ 0, 8 ∣ p
#:   out    x0: int(q)
#:   give   q ↦ bytes[8] rw heap
#:   where  q ≠ 0, 8 ∣ q
#:   stack  0
#: fn box_keep [p, n]
#:   in     x0: int(p), x1: int(n)
#:   borrow Heap
#:   take   p ↦ bytes[n] rw heap
#:   where  0 ≤ n
#:   out    x0: int(q), x1: int(m)
#:   give   q ↦ bytes[m] rw heap
#:   stack  0
	.text
	.globl	box_transfer
	.p2align	2
	.type	box_transfer,@function
box_transfer:
	str	x1, [x0]
	ret
	.size	box_transfer, .-box_transfer
	.globl	box_keep
	.p2align	2
	.type	box_keep,@function
box_keep:
	ret
	.size	box_keep, .-box_keep
