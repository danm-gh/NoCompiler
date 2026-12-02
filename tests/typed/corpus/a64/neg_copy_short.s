# clang 15 -O1 -fno-vectorize -fno-builtin --target=aarch64-unknown-elf of the C in the comment, annotated.
# void copy(long *d, const long *s, unsigned long n){ for(unsigned long i=0;i<n;i++) d[i]=s[i]; }
# the destination is one word short
#! expect copy: reject mem-bounds
	.text
#: fn copy [δ, σ, n]
#:   in     x0: int(δ), x1: int(σ), x2: u64(n)
#:   borrow δ ↦ bytes[8n − 8] rw, σ ↦ bytes[8n] ro
#:   stack  0
copy:
	cbz	x2, .LBB2_2
.LBB2_1:
	#: inv [k] x0: int(δ + 8n − 8k), x1: int(σ + 8n − 8k), x2: int(k) where 1 ≤ k ≤ n decreases k
	ldr	x8, [x1], #8
	subs	x2, x2, #1
	str	x8, [x0], #8
	b.ne	.LBB2_1
.LBB2_2:
	ret
