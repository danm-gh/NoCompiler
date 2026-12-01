# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# int count_nz(const unsigned char *p, int n){int c=0; for(int i=0;i<n;i++) c += p[i] != 0; return c;}
#! expect count_nz: accept
	.text
#: fn count_nz [ρ, m, n]
#:   in     x0: int(ρ), x1: int(m)
#:   borrow ρ ↦ bytes[n] ro
#:   where  4294967296 ∣ m − n, 0 ≤ n < 2147483648
#:   out    x0: int
#:   stack  0
count_nz:
	cmp	w1, #1
	b.lt	.LBB1_4
	mov	x8, x0
	mov	w0, wzr
	mov	w9, w1
.LBB1_2:
	#: inv [k] x8: int(ρ + n − k), x9: int(k) where 1 ≤ k ≤ n decreases k
	ldrb	w10, [x8], #1
	cmp	w10, #0
	cinc	w0, w0, ne
	subs	x9, x9, #1
	b.ne	.LBB1_2
	ret
.LBB1_4:
	mov	w0, wzr
	ret
