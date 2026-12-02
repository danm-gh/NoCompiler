# clang 15 -O3 -mcpu=cortex-a53 -fno-unroll-loops --target=aarch64-unknown-elf of the C in the
# comment, annotated (audit A-11): vector loops with ldr q (post-index) and str q through the
# borrowed pointers, NEON adds, the scalar tail. Vector registers are not typed.
# long sumv(const long *p, long n){ long s=0; for(long i=0;i<n;i++) s+=p[i]; return s; }
# void addv(int *restrict d, const int *restrict a, const int *restrict b, long n){
#   for(long i=0;i<n;i++) d[i]=a[i]+b[i]; }
#! expect sumv: accept
#! expect addv: accept
#: fn sumv [p, n]
#:   in     x0: int(p), x1: int(n)
#:   borrow p ↦ bytes[8n] ro
#:   where  0 ≤ n < 2^60
#:   out    x0: int
#:   stack  0
#: fn addv [d, a, b, n]
#:   in     x0: int(d), x1: int(a), x2: int(b), x3: int(n)
#:   borrow d ↦ bytes[4n] rw, a ↦ bytes[4n] ro, b ↦ bytes[4n] ro
#:   where  0 ≤ n < 2^60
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
	.p2align	4, 0x0, 8
.LBB0_5:
	#: inv [m, y] x9: int(y), x8: int(m), x10: int(p + 8y - 8m) where 2 ≤ m ≤ y, 2 | m, y ≤ n, n ≤ y + 1 decreases m
	ldr	q1, [x10], #16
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
	.p2align	4, 0x0, 8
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

	.globl	addv
	.p2align	4
	.type	addv,@function
addv:
	cmp	x3, #1
	b.lt	.LBB1_8
	cmp	x3, #4
	b.hs	.LBB1_3
	mov	x8, xzr
	b	.LBB1_6
.LBB1_3:
	and	x8, x3, #0xfffffffffffffffc
	mov	x9, x0
	mov	x10, x8
	mov	x11, x2
	mov	x12, x1
	.p2align	4, 0x0, 8
.LBB1_4:
	#: inv [m, y] x8: int(y), x10: int(m), x12: int(a + 4y - 4m), x11: int(b + 4y - 4m), x9: int(d + 4y - 4m) where 4 ≤ m ≤ y, 4 | m, y ≤ n, n < y + 4 decreases m
	ldr	q0, [x12], #16
	ldr	q1, [x11], #16
	subs	x10, x10, #4
	add	v0.4s, v1.4s, v0.4s
	str	q0, [x9], #16
	b.ne	.LBB1_4
	cmp	x8, x3
	b.eq	.LBB1_8
.LBB1_6:
	#: join [y] x8: int(y) where 0 ≤ y < n, n < y + 4
	lsl	x11, x8, #2
	sub	x9, x3, x8
	add	x8, x0, x11
	add	x10, x2, x11
	add	x11, x1, x11
	.p2align	4, 0x0, 8
.LBB1_7:
	#: inv [j] x9: int(j), x11: int(a + 4n - 4j), x10: int(b + 4n - 4j), x8: int(d + 4n - 4j) where 1 ≤ j ≤ n decreases j
	ldr	w12, [x11], #4
	ldr	w13, [x10], #4
	subs	x9, x9, #1
	add	w12, w13, w12
	str	w12, [x8], #4
	b.ne	.LBB1_7
.LBB1_8:
	ret
.Lfunc_end1:
	.size	addv, .Lfunc_end1-addv
