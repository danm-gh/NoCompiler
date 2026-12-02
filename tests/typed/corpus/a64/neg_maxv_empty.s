# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long maxv(const long *p, long n){long m=p[0]; for(long i=1;i<n;i++) if(p[i]>m) m=p[i]; return m;}
# without 1 ≤ n the first load may be past an empty buffer
#! expect maxv: reject mem-bounds
	.text
#: fn maxv [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  0
maxv:
	mov	x8, x0
	ldr	x0, [x0]
	cmp	x1, #2
	b.lt	.LBB1_3
	sub	x9, x1, #1
	add	x8, x8, #8
.LBB1_2:
	#: inv [k] x8: int(ρ + 8n − 8k), x9: int(k) where 1 ≤ k ≤ n − 1 decreases k
	ldr	x10, [x8], #8
	cmp	x10, x0
	csel	x0, x10, x0, gt
	subs	x9, x9, #1
	b.ne	.LBB1_2
.LBB1_3:
	ret
