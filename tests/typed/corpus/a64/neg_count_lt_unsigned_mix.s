# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long count_lt(const long *p, unsigned long n, long k){long c=0; for(unsigned long i=0;i<n;i++) c += p[i] < k; return c;}
# the loop test is b.ne on the counter, but the counter is decremented twice
#! expect count_lt: reject loop-inv
	.text
#: fn count_lt [ρ, n]
#:   in     x0: int(ρ), x1: int(n), x2: int
#:   borrow ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  0
count_lt:
	mov	x8, xzr
	cbz	x1, .LBB2_2
.LBB2_1:
	#: inv [k] x0: int(ρ + 8n − 8k), x1: int(k) where 1 ≤ k ≤ n decreases k
	ldr	x9, [x0], #8
	cmp	x9, x2
	cinc	x8, x8, lt
	sub	x1, x1, #1
	subs	x1, x1, #1
	b.ne	.LBB2_1
.LBB2_2:
	mov	x0, x8
	ret
