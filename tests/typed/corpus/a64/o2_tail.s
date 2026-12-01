# clang 15 -O2 --target=aarch64-unknown-elf of the C in the comment, annotated (A-8: a tail call,
# `b put` with the frame already given back).
# void put(long c);
# void put1(long c){ put(c + 1); }
#! expect put: assumed
#! expect put1: accept
#: unsafe fn put [c]
#:   in     x0: int(c)
#:   stack  0
#: fn put1 [c]
#:   in     x0: int(c)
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

