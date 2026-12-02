# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long dot(const long *a, const long *b, long n){long s=0; for(long i=0;i<n;i++) s+=a[i]*b[i]; return s;}
#! expect dot: accept
	.text
#: fn dot [α, β, n]
#:   in     x0: int(α), x1: int(β), x2: int(n)
#:   borrow α ↦ bytes[8n] ro, β ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  0
dot:
	cmp	x2, #1
	b.lt	.LBB3_4
	mov	x8, xzr
.LBB3_2:
	#: inv [k] x0: int(α + 8n − 8k), x1: int(β + 8n − 8k), x2: int(k) where 1 ≤ k ≤ n decreases k
	ldr	x9, [x0], #8
	ldr	x10, [x1], #8
	subs	x2, x2, #1
	madd	x8, x10, x9, x8
	b.ne	.LBB3_2
	mov	x0, x8
	ret
.LBB3_4:
	mov	x8, xzr
	mov	x0, x8
	ret
