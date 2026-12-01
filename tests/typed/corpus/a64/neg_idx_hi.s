# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long idx(const long *p, unsigned long n, unsigned long i){ return i < n ? p[i] : 0; }
# b.hi in place of b.hs: i = n reads one word past the end
#! expect idx: reject mem-bounds
	.text
#: fn idx [ρ, n, i]
#:   in     x0: int(ρ), x1: int(n), x2: u64(i)
#:   borrow ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  0
idx:
	cmp	x2, x1
	b.hi	.LBB1_2
	ldr	x0, [x0, x2, lsl #3]
	ret
.LBB1_2:
	mov	x0, xzr
	ret
