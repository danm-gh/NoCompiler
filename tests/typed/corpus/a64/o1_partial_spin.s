# clang 15 -O1 --target=aarch64-unknown-elf of the C in the comment, annotated (A-8: a `partial`
# function, a loop with no exit that calls a total function; its invariant needs no measure).
# void put(long c);
# void spin(void){ for (long i=0;;i++) put(i); }
#! expect put: assumed
#! expect spin: accept
#: unsafe fn put [c]
#:   in     x0: int(c)
#:   stack  0
#: partial fn spin
#:   stack  32
	.text
	.globl	put
	.p2align	2
	.type	put,@function
put:
	ret
.Lfunc_end1:
	.size	put, .Lfunc_end1-put
	.globl	spin
	.p2align	2
	.type	spin,@function
spin:
	stp	x29, x30, [sp, #-32]!
	str	x19, [sp, #16]
	mov	x19, xzr
	mov	x29, sp
.LBB0_1:
	#: inv [i] x19: int(i)
	mov	x0, x19
	bl	put
	add	x19, x19, #1
	b	.LBB0_1
.Lfunc_end0:
	.size	spin, .Lfunc_end0-spin

