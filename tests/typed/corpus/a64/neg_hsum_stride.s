# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long hsum(const short *p, long n){long s=0; for(long i=0;i<n;i++) s+=p[i]; return s;}
# 16-bit elements read as 32-bit ones
#! expect hsum: reject mem-bounds
	.text
#: fn hsum [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[2n] ro
#:   out    x0: int
#:   stack  0
hsum:
	cmp	x1, #1
	b.lt	.LBB2_4
	mov	x8, xzr
.LBB2_2:
	#: inv [k] x0: int(ρ + 2n − 2k), x1: int(k) where 1 ≤ k ≤ n decreases k
	ldrsw	x9, [x0], #2
	subs	x1, x1, #1
	add	x8, x8, x9
	b.ne	.LBB2_2
	mov	x0, x8
	ret
.LBB2_4:
	mov	x8, xzr
	mov	x0, x8
	ret
