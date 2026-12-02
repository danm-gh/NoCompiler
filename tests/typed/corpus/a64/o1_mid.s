# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long mid(const long *p, long lo, long hi){ return p[(lo + hi) >> 1]; }
# lsl #2 and an and with ~7: 8·((lo + hi) / 2), rounded down to a multiple of 8 (-O2 the same)
#! expect mid: accept
	.text
#: fn mid [ρ, n, lo, hi]
#:   in     x0: int(ρ), x1: int(lo), x2: int(hi)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  0 ≤ lo ≤ hi < n, n ≤ 1152921504606846976
#:   out    x0: int
#:   stack  0
mid:
	add	x8, x2, x1
	lsl	x8, x8, #2
	and	x8, x8, #0xfffffffffffffff8
	ldr	x0, [x0, x8]
	ret
