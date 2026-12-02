# Negative: o1_pair.s with each capability one byte short or read-only (the pair needs all
# 2·bytes inside one held capability, writable for stp).
# clang 15 -O1 -fno-vectorize -mgeneral-regs-only --target=aarch64-unknown-elf of the C in the
# comment (-O2 the same), annotated: ldp/stp through a borrowed pointer (x and w registers).
# int sum2w(const int *p){ return p[0] + p[1]; }
# void swapw(int *p){ int a=p[0], b=p[1]; p[0]=b; p[1]=a; }
# long sumpairs(const long *p, long n){ long s=0; for(long i=0;i<n;i++) s+=p[2*i]+p[2*i+1]; return s; }
#! expect sum2w: reject mem-bounds
#! expect swapw: reject mem-bounds
#! expect sumpairs: reject mem-bounds
#: fn sum2w [p]
#:   in     x0: int(p)
#:   borrow p ↦ bytes[7] ro
#:   out    x0: int
#:   stack  0
#: fn swapw [p]
#:   in     x0: int(p)
#:   borrow p ↦ bytes[8] ro
#:   stack  0
#: fn sumpairs [p, n]
#:   in     x0: int(p), x1: int(n)
#:   borrow p ↦ bytes[16n - 1] ro
#:   out    x0: int
#:   stack  0
	.text
	.globl	sum2w
	.p2align	2
	.type	sum2w,@function
sum2w:
	ldp	w8, w9, [x0]
	add	w0, w9, w8
	ret
.Lfunc_end1:
	.size	sum2w, .Lfunc_end1-sum2w

	.globl	swapw
	.p2align	2
	.type	swapw,@function
swapw:
	ldp	w9, w8, [x0]
	stp	w8, w9, [x0]
	ret
.Lfunc_end2:
	.size	swapw, .Lfunc_end2-swapw

	.globl	sumpairs
	.p2align	2
	.type	sumpairs,@function
sumpairs:
	cmp	x1, #1
	b.lt	.LBB3_4
	mov	x8, x0
	mov	x0, xzr
	add	x8, x8, #8
.LBB3_2:
	#: inv [k] x8: int(p + 16n - 16k + 8), x1: int(k) where 1 ≤ k ≤ n decreases k
	ldp	x9, x10, [x8, #-8]
	subs	x1, x1, #1
	add	x8, x8, #16
	add	x9, x9, x0
	add	x0, x9, x10
	b.ne	.LBB3_2
	ret
.LBB3_4:
	mov	x0, xzr
	ret
.Lfunc_end3:
	.size	sumpairs, .Lfunc_end3-sumpairs
