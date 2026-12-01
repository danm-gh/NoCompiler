# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long last(const long *p, long n){ return n > 0 ? p[n-1] : 0; }
# reads p[n] instead of p[n-1]
#! expect last: reject mem-bounds
	.text
#: fn last [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  0
last:
	cmp	x1, #1
	b.lt	.LBB4_2
	add	x8, x0, x1, lsl #3
	ldr	x0, [x8]
	ret
.LBB4_2:
	mov	x0, xzr
	ret
