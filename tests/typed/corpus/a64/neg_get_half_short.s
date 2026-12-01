# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long get_half(const long *p, unsigned i){ return p[i >> 1]; }
# 0 ≤ i ≤ 2n in the contract: i = 2n reads p[n]
#! expect get_half: reject mem-bounds
	.text
#: fn get_half [ρ, n, j, i]
#:   in     x0: int(ρ), x1: int(j)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  4294967296 ∣ j − i, 0 ≤ i ≤ 2n, 0 ≤ i < 4294967296
#:   out    x0: int
#:   stack  0
get_half:
	lsr	w8, w1, #1
	ldr	x0, [x0, w8, uxtw #3]
	ret
