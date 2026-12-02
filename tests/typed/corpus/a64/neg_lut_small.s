# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# unsigned char lut(const unsigned char *t, unsigned long i){ return t[i & 255]; }
# a 255-byte table: i mod 256 = 255 reads past it
#! expect lut: reject mem-bounds
	.text
#: fn lut [ρ, i]
#:   in     x0: int(ρ), x1: int(i)
#:   borrow ρ ↦ bytes[255] ro
#:   out    x0: int
#:   stack  0
lut:
	and	x8, x1, #0xff
	ldrb	w0, [x0, x8]
	ret
