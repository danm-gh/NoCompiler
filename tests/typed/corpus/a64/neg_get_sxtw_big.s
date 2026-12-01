# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long get_i(const long *p, int i){ return p[i]; }
# without n ≤ 2^31 the index i = 2^31 is in bounds but its low word sign-extends to −2^31
#! expect get_i: reject mem-bounds
	.text
#: fn get_i [ρ, n, j, i]
#:   in     x0: int(ρ), x1: int(j)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  4294967296 ∣ j − i, 0 ≤ i < n
#:   out    x0: int
#:   stack  0
get_i:
	ldr	x0, [x0, w1, sxtw #3]
	ret
