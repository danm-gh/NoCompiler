# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long get_int(const long *p, int n, int i){ if (i >= 0 && i < n) return p[i]; return 0; }
# tbnz on bit 31 (i < 0), then a signed 32-bit compare and a uxtw index (-O2 the same)
#! expect get_int: accept
	.text
#: fn get_int [ρ, m, n, j, i]
#:   in     x0: int(ρ), x1: int(m), x2: int(j)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  4294967296 ∣ m − n, 4294967296 ∣ j − i, -2147483648 ≤ n < 2147483648, -2147483648 ≤ i < 2147483648
#:   out    x0: int
#:   stack  0
get_int:
	mov	x8, x0
	mov	x0, xzr
	tbnz	w2, #31, .LBB0_3
	cmp	w2, w1
	b.ge	.LBB0_3
	ldr	x0, [x8, w2, uxtw #3]
.LBB0_3:
	ret
