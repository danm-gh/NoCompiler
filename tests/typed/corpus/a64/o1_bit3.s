# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long bit3(const long *t, unsigned long f){ return (f & 8) ? t[1] : t[0]; }
# ubfx of one bit at 3: the index is 0 or 1 (-O2 the same)
#! expect bit3: accept
	.text
#: fn bit3 [ρ, f]
#:   in     x0: int(ρ), x1: int(f)
#:   borrow ρ ↦ bytes[16] ro
#:   out    x0: int
#:   stack  0
bit3:
	ubfx	x8, x1, #3, #1
	ldr	x0, [x0, x8, lsl #3]
	ret
