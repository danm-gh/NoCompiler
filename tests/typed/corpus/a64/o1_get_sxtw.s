# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long get_i(const long *p, int i){ return p[i]; }
# the index is the low word of x1, sign-extended (sxtw); the caller promises 0 ≤ i < n
#! expect get_i: accept
	.text
#: fn get_i [ρ, n, j, i]
#:   in     x0: int(ρ), x1: int(j)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  4294967296 ∣ j − i, 0 ≤ i < n, n ≤ 2147483648
#:   out    x0: int
#:   stack  0
get_i:
	ldr	x0, [x0, w1, sxtw #3]
	ret
