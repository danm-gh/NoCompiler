# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long get3(const long *p, unsigned long i){ return p[3 * i]; }
# mul by the constant 24; the caller promises 3i < n
#! expect get3: accept
	.text
#: fn get3 [ρ, n, i]
#:   in     x0: int(ρ), x1: int(i)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  0 ≤ i, 3i < n
#:   out    x0: int
#:   stack  0
get3:
	mov	w8, #24
	mul	x8, x1, x8
	ldr	x0, [x0, x8]
	ret
