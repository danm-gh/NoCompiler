# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long get70k(const long *p, unsigned long i){ return i < 70000 ? p[i] : 0; }
# a table of 69999 words: i = 69999 reads past it
#! expect get70k: reject mem-bounds
	.text
#: fn get70k [ρ, i]
#:   in     x0: int(ρ), x1: u64(i)
#:   borrow ρ ↦ bytes[559992] ro
#:   out    x0: int
#:   stack  0
get70k:
	mov	w8, #4463
	movk	w8, #1, lsl #16
	cmp	x1, x8
	b.hi	.LBB4_2
	ldr	x0, [x0, x1, lsl #3]
	ret
.LBB4_2:
	mov	x0, xzr
	ret
