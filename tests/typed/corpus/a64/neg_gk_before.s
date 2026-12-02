# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long gk(const long *p, long n, long i){ if (i + 3 < 0) return 0; if (i >= n) return 0; return p[i]; }
# a buffer that starts at p: i = -3 to -1 pass the checks and read before it
#! expect gk: reject mem-bounds
	.text
#: fn gk [ρ, n, i]
#:   in     x0: int(ρ), x1: i64(n), x2: i64(i)
#:   borrow ρ ↦ bytes[8n] ro
#:   out    x0: int
#:   stack  0
gk:
	mov	x8, x0
	mov	x0, xzr
	cmn	x2, #3
	b.lt	.LBB2_3
	cmp	x2, x1
	b.ge	.LBB2_3
	ldr	x0, [x8, x2, lsl #3]
.LBB2_3:
	ret
