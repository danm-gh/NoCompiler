# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# unsigned usum(const unsigned *p, unsigned n){unsigned s=0; for(unsigned i=0;i<n;i++) s+=p[i]; return s;}
# the count register's low word is not tied to n: the loop may run past the buffer
#! expect usum: reject loop-inv
	.text
#: fn usum [ρ, m, n]
#:   in     x0: int(ρ), x1: int(m)
#:   borrow ρ ↦ bytes[4n] ro
#:   where  0 ≤ n < 4294967296
#:   out    x0: int
#:   stack  0
usum:
	cbz	w1, .LBB0_4
	mov	x8, x0
	mov	w0, wzr
	mov	w9, w1
.LBB0_2:
	#: inv [k] x8: int(ρ + 4n − 4k), x9: int(k) where 1 ≤ k ≤ n decreases k
	ldr	w10, [x8], #4
	subs	x9, x9, #1
	add	w0, w10, w0
	b.ne	.LBB0_2
	ret
.LBB0_4:
	mov	w0, wzr
	ret
