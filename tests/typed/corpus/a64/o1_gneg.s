# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long gneg(const long *p, long i){ if (i > -8) return 0; return p[-i]; }
# cmn x1, #8 and b.le: i + 8 ≤ 0 signed (-O2 the same)
#! expect gneg: accept
	.text
#: fn gneg [ρ, n, i]
#:   in     x0: int(ρ), x1: i64(i)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  -n < i
#:   out    x0: int
#:   stack  0
gneg:
	cmn	x1, #8
	b.le	.LBB1_2
	mov	x0, xzr
	ret
.LBB1_2:
	sub	x8, x0, x1, lsl #3
	ldr	x0, [x8]
	ret
