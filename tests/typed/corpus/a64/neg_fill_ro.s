# clang 15 -O1 -fno-vectorize -fno-builtin --target=aarch64-unknown-elf of the C in the comment, annotated.
# void fill(long *p, long n, long v){ for(long i=0;i<n;i++) p[i]=v; }
# the buffer is borrowed read-only: the stores are not allowed
#! expect fill: reject mem-bounds
	.text
#: fn fill [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   stack  0
fill:
	cmp	x1, #1
	b.lt	.LBB0_2
.LBB0_1:
	#: inv [k] x0: int(ρ + 8n − 8k), x1: int(k) where 1 ≤ k ≤ n decreases k
	subs	x1, x1, #1
	str	x2, [x0], #8
	b.ne	.LBB0_1
.LBB0_2:
	ret
