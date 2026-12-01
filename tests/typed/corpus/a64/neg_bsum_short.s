# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long bsum(const unsigned char *p, long n){long s=0; for(long i=0;i<n;i++) s+=p[i]; return s;}
# the buffer one byte short
#! expect bsum: reject mem-bounds
	.text
#: fn bsum [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[n − 1] ro
#:   out    x0: int
#:   stack  0
bsum:
	cmp	x1, #1
	b.lt	.LBB0_4
	mov	x8, xzr
.LBB0_2:
	#: inv [k] x0: int(ρ + n − k), x1: int(k) where 1 ≤ k ≤ n decreases k
	ldrb	w9, [x0], #1
	subs	x1, x1, #1
	add	x8, x8, x9
	b.ne	.LBB0_2
	mov	x0, x8
	ret
.LBB0_4:
	mov	x8, xzr
	mov	x0, x8
	ret
