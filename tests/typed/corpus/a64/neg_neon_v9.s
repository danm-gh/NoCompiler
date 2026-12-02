# Negative: o3_neon_loops.s sumv loading into q9 (v8 to v15 are callee-saved).
# clang 15 -O3 -mcpu=cortex-a53 -fno-unroll-loops --target=aarch64-unknown-elf of the C in the
# comment, annotated (audit A-11): vector loops with ldr q (post-index) and str q through the
# borrowed pointers, NEON adds, the scalar tail. Vector registers are not typed.
# long sumv(const long *p, long n){ long s=0; for(long i=0;i<n;i++) s+=p[i]; return s; }
# void addv(int *restrict d, const int *restrict a, const int *restrict b, long n){
#   for(long i=0;i<n;i++) d[i]=a[i]+b[i]; }
#! expect sumv: reject ret-preserved
#: fn sumv [p, n]
#:   in     x0: int(p), x1: int(n)
#:   borrow p ↦ bytes[8n] ro
#:   where  0 ≤ n < 2^60
#:   out    x0: int
#:   stack  0
	.text
	.globl	sumv
	.p2align	4
	.type	sumv,@function
sumv:
	cmp	x1, #1
	b.lt	.LBB0_3
	b.ne	.LBB0_4
	mov	x9, xzr
	mov	x8, xzr
	b	.LBB0_7
.LBB0_3:
	mov	x0, xzr
	ret
.LBB0_4:
	movi	v0.2d, #0000000000000000
	and	x9, x1, #0xfffffffffffffffe
	mov	x8, x9
	mov	x10, x0

.LBB0_5:
	#: inv [m, y] x9: int(y), x8: int(m), x10: int(p + 8y - 8m) where 2 ≤ m ≤ y, 2 | m, y ≤ n, n ≤ y + 1 decreases m
	ldr	q9, [x10], #16
	subs	x8, x8, #2
	add	v0.2d, v1.2d, v0.2d
	b.ne	.LBB0_5
	addp	d0, v0.2d
	cmp	x9, x1
	fmov	x8, d0
	b.eq	.LBB0_9
.LBB0_7:
	#: join [y] x9: int(y), x8: int where 0 ≤ y < n, n ≤ y + 1
	sub	x10, x1, x9
	add	x9, x0, x9, lsl #3

.LBB0_8:
	#: inv [j] x10: int(j), x9: int(p + 8n - 8j), x8: int where 1 ≤ j ≤ n decreases j
	ldr	x11, [x9], #8
	subs	x10, x10, #1
	add	x8, x11, x8
	b.ne	.LBB0_8
.LBB0_9:
	mov	x0, x8
	ret
.Lfunc_end0:
	.size	sumv, .Lfunc_end0-sumv

