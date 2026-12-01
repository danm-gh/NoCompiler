# A-8 negative: o2_tail with a frame pushed and not given back before the tail call (sp is not sp₀).
#! expect put: assumed
#! expect put1: reject ret-preserved
#: unsafe fn put [c]
#:   in     x0: int(c)
#:   stack  0
#: fn put1 [c]
#:   in     x0: int(c)
#:   stack  16
	.text
	.globl	put
	.p2align	2
	.type	put,@function
put:
	ret
.Lfunc_end1:
	.size	put, .Lfunc_end1-put
	.globl	put1
	.p2align	2
	.type	put1,@function
put1:
	stp	x29, x30, [sp, #-16]!
	add	x0, x0, #1
	b	put
.Lfunc_end0:
	.size	put1, .Lfunc_end0-put1

