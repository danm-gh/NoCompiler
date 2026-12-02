# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long geta(const long *p, long i){ return p[i >> 2]; }
# 8·(i >> 2) as (i << 1) rounded down to a multiple of 8
#! expect geta: accept
	.text
#: fn geta [ρ, n, i]
#:   in     x0: int(ρ), x1: int(i)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  0 ≤ i < 4n
#:   out    x0: int
#:   stack  0
geta:
	lsl	x8, x1, #1
	and	x8, x8, #0xfffffffffffffff8
	ldr	x0, [x0, x8]
	ret
