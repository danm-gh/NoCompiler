# A-8 negative: o2_tail whose signature promises x0 = c + 1 on return, which put does not.
#! expect put: assumed
#! expect put1: reject ret-out
#: unsafe fn put [c]
#:   in     x0: int(c)
#:   stack  0
#: fn put1 [c]
#:   in     x0: int(c)
#:   out    x0: int(c + 1)
#:   stack  0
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
	add	x0, x0, #1
	b	put
.Lfunc_end0:
	.size	put1, .Lfunc_end0-put1

