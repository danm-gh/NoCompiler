# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long gk(const long *p, long n, long i){ if (i + 3 < 0) return 0; if (i >= n) return 0; return p[i]; }
# cmn x2, #3 and b.lt: the load runs for -3 ≤ i < n, so the buffer starts 24 bytes before p
#! expect gk: accept
	.text
#: fn gk [q, n, i]
#:   in     x0: int(q + 24), x1: i64(n), x2: i64(i)
#:   borrow q ↦ bytes[8n + 24] ro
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
