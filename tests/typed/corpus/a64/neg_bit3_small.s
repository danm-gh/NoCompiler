# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# long bit3(const long *t, unsigned long f){ return (f & 8) ? t[1] : t[0]; }
# an 8-byte table: the index 1 reads past it
#! expect bit3: reject mem-bounds
	.text
#: fn bit3 [ρ, f]
#:   in     x0: int(ρ), x1: int(f)
#:   borrow ρ ↦ bytes[8] ro
#:   out    x0: int
#:   stack  0
bit3:
	ubfx	x8, x1, #3, #1
	ldr	x0, [x0, x8, lsl #3]
	ret
