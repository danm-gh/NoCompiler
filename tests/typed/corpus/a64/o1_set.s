# clang 15 -O1 -fno-vectorize -fno-builtin --target=aarch64-unknown-elf of the C in the comment, annotated.
# void set(int *p, unsigned n, unsigned i, int v){ if (i<n) p[i]=v; }
# a store with a uxtw index (-O2 the same)
#! expect set: accept
	.text
#: fn set [ρ, m, n, j]
#:   in     x0: int(ρ), x1: int(m), x2: int(j)
#:   borrow ρ ↦ bytes[4n] rw
#:   where  4294967296 ∣ m − n, 0 ≤ n < 4294967296
#:   stack  0
set:
	cmp	w2, w1
	b.hs	.LBB1_2
	str	w3, [x0, w2, uxtw #2]
.LBB1_2:
	ret
