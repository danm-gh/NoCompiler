# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long rowcol(const long *m, unsigned long r, unsigned long c){ return m[r * 10 + c]; }
# c ≤ 10 in the contract: m[10(h−1) + 10] is past the end
#! expect rowcol: reject mem-bounds
	.text
#: fn rowcol [ρ, h, r, c]
#:   in     x0: int(ρ), x1: int(r), x2: int(c)
#:   borrow ρ ↦ bytes[80h] ro
#:   where  0 ≤ r < h, 0 ≤ c ≤ 10
#:   out    x0: int
#:   stack  0
rowcol:
	mov	w8, #10
	madd	x8, x1, x8, x2
	ldr	x0, [x0, x8, lsl #3]
	ret
