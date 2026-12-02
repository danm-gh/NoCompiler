# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# unsigned clamp_idx(const unsigned *p, unsigned n, unsigned i){ if (i < n) return p[i]; return 0; }
# b.hi in place of b.hs: i = n reads one word past the end
#! expect clamp_idx: reject mem-bounds
	.text
#: fn clamp_idx [ρ, m, n, j]
#:   in     x0: int(ρ), x1: int(m), x2: int(j)
#:   borrow ρ ↦ bytes[4n] ro
#:   where  4294967296 ∣ m − n, 0 ≤ n < 4294967296
#:   out    x0: int
#:   stack  0
clamp_idx:
	cmp	w2, w1
	b.hi	.LBB0_2
	ldr	w0, [x0, w2, uxtw #2]
	ret
.LBB0_2:
	mov	w0, wzr
	ret
