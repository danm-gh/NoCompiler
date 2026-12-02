# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long mid(const long *p, long lo, long hi){ return p[(lo + hi) >> 1]; }
# hi ≤ n in the contract: lo = hi = n reads p[n]
#! expect mid: reject mem-bounds
	.text
#: fn mid [ρ, n, lo, hi]
#:   in     x0: int(ρ), x1: int(lo), x2: int(hi)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  0 ≤ lo ≤ hi ≤ n
#:   out    x0: int
#:   stack  0
mid:
	add	x8, x2, x1
	lsl	x8, x8, #2
	and	x8, x8, #0xfffffffffffffff8
	ldr	x0, [x0, x8]
	ret
