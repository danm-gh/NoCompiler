# clang 15 -O1 (and -O2, the same) --target=aarch64-unknown-elf of the C in the comment, annotated
# (A-8: a call inside a loop; the loop's values live in x19 and x20, which the callee keeps).
# void put(long c);
# void emit(const unsigned char *s, long n){ for (long i=0;i<n;i++) put(s[i]); }
#! expect put: assumed
#! expect emit: accept
#: unsafe fn put [c]
#:   in     x0: int(c)
#:   stack  0
#: fn emit [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[n] ro
#:   stack  32
	.text
	.globl	put
	.p2align	2
	.type	put,@function
put:
	ret
.Lfunc_end1:
	.size	put, .Lfunc_end1-put
	.globl	emit
	.p2align	2
	.type	emit,@function
emit:
	stp	x29, x30, [sp, #-32]!
	cmp	x1, #1
	stp	x20, x19, [sp, #16]
	mov	x29, sp
	b.lt	.LBB0_3
	mov	x19, x1
	mov	x20, x0
.LBB0_2:
	#: inv [k] x20: int(ρ + n − k), x19: int(k) where 1 ≤ k ≤ n decreases k
	ldrb	w0, [x20], #1
	bl	put
	subs	x19, x19, #1
	b.ne	.LBB0_2
.LBB0_3:
	ldp	x20, x19, [sp, #16]
	ldp	x29, x30, [sp], #32
	ret
.Lfunc_end0:
	.size	emit, .Lfunc_end0-emit

