# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# struct S { long a, b, c; };
# long getb(const struct S *p, unsigned long n, unsigned long i){ return i < n ? p[i].b : 0; }
# 16 bytes an element in the contract: p[n-1].b is past the end
#! expect getb: reject mem-bounds
	.text
#: fn getb [ρ, n, i]
#:   in     x0: int(ρ), x1: int(n), x2: u64(i)
#:   borrow ρ ↦ bytes[16n] ro
#:   out    x0: int
#:   stack  0
getb:
	cmp	x2, x1
	b.hs	.LBB3_2
	mov	w8, #24
	madd	x8, x2, x8, x0
	ldr	x0, [x8, #8]
	ret
.LBB3_2:
	mov	x0, xzr
	ret
