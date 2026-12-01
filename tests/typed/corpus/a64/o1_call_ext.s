# clang 15 -O1 --target=aarch64-unknown-elf of the C in the comment, annotated (A-8: a call of a function assumed to meet its signature).
# long sum(const long *p, long n){long s=0; for(long i=0;i<n;i++) s+=p[i]; return s;}
# long pair(const long *p, long n){ long a=sum(p,n); long b=sum(p+1,n-1); return a+b; }
# (pair in its own unit, so the calls stay: x30 and x19 to x21 saved by stp/str, restored by ldp/ldr)
#! expect sum: assumed
#! expect pair: accept
#: unsafe fn sum [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  0 ≤ n
#:   out    x0: int
#:   stack  0
#: fn pair [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  1 ≤ n
#:   out    x0: int
#:   stack  48
	.text
	.globl	sum
	.p2align	2
	.type	sum,@function
sum:
	cmp	x1, #1
	b.lt	.LBB0_4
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
.Lfunc_end0:
	.size	sum, .Lfunc_end0-sum
	.globl	pair
	.p2align	2
	.type	pair,@function
pair:
	stp	x29, x30, [sp, #-48]!
	str	x21, [sp, #16]
	mov	x29, sp
	stp	x20, x19, [sp, #32]
	mov	x19, x1
	mov	x20, x0
	bl	sum
	mov	x21, x0
	add	x0, x20, #8
	sub	x1, x19, #1
	bl	sum
	ldp	x20, x19, [sp, #32]
	add	x0, x0, x21
	ldr	x21, [sp, #16]
	ldp	x29, x30, [sp], #48
	ret
.Lfunc_end1:
	.size	pair, .Lfunc_end1-pair

