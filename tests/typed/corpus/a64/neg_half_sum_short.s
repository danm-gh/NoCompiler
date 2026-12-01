# clang 15 -O2 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long half_sum(const long *p, unsigned long n){ long s=0; for (unsigned long i=0;i<n/2;i++) s+=p[i]; return s;}
# a buffer of 2n bytes: the h words read do not fit
#! expect half_sum: reject mem-bounds
	.text
#: fn half_sum [ρ, n, h]
#:   in     x0: int(ρ), x1: u64(n)
#:   borrow ρ ↦ bytes[2n] ro
#:   where  0 ≤ 2h ≤ n ≤ 2h + 1
#:   out    x0: int
#:   stack  0
half_sum:
	cmp	x1, #2
	b.hs	.LBB0_2
	mov	x0, xzr
	b	.LBB0_4
.LBB0_2:
	mov	x8, x0
	mov	x0, xzr
	lsr	x9, x1, #1
.LBB0_3:
	#: inv [k] x8: int(ρ + 8h − 8k), x9: int(k) where 1 ≤ k ≤ h, 2h ≤ n decreases k
	ldr	x10, [x8], #8
	subs	x9, x9, #1
	add	x0, x10, x0
	b.ne	.LBB0_3
.LBB0_4:
	ret
