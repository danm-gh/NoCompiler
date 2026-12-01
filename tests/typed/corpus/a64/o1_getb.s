# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# struct S { long a, b, c; };
# long getb(const struct S *p, unsigned long n, unsigned long i){ return i < n ? p[i].b : 0; }
# madd by the constant 24 (mov w8, #24)
#! expect getb: accept
	.text
#: fn getb [ρ, n, i]
#:   in     x0: int(ρ), x1: int(n), x2: u64(i)
#:   borrow ρ ↦ bytes[24n] ro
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
