# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# unsigned char nib(const unsigned char *t, unsigned long i){ return t[(i >> 4) & 15]; }
# a 15-byte table: the field 15 reads past it
#! expect nib: reject mem-bounds
	.text
#: fn nib [ρ, i]
#:   in     x0: int(ρ), x1: int(i)
#:   borrow ρ ↦ bytes[15] ro
#:   out    x0: int
#:   stack  0
nib:
	ubfx	x8, x1, #4, #4
	ldrb	w0, [x0, x8]
	ret
