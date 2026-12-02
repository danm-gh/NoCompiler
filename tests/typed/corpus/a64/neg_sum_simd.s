# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long sum(const long *p, long n){long s=0; for(long i=0;i<n;i++) s+=p[i]; return s;}
# a SIMD instruction that writes v8 (callee-saved low half; the rule types no vector register
# and keeps v8 to v15 unwritten, audit A-11): the clang output had movi v0.2d, here v8
#! expect sum: reject profile
	.text
#: fn sum [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  0
sum:
	cmp	x1, #1
	b.lt	.LBB0_4
	movi	v8.2d, #0
	mov	x8, xzr
.LBB0_2:
	#: inv [k] x0: int(ρ + 8n − 8k), x1: int(k) where 1 ≤ k ≤ n decreases k
	ldr	x9, [x0], #8
	subs	x1, x1, #1
	add	x8, x9, x8
	b.ne	.LBB0_2
	mov	x0, x8
	ret
.LBB0_4:
	mov	x8, xzr
	mov	x0, x8
	ret
