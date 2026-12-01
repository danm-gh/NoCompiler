# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# unsigned char lutw(const unsigned char *t, unsigned i){ return t[(unsigned char)(i * 4u)]; }
# a 252-byte table: the index 252 reads past it
#! expect lutw: reject mem-bounds
	.text
#: fn lutw [ρ, i]
#:   in     x0: int(ρ), x1: int(i)
#:   borrow ρ ↦ bytes[252] ro
#:   out    x0: int
#:   stack  0
lutw:
	lsl	w8, w1, #2
	and	x8, x8, #0xfc
	ldrb	w0, [x0, x8]
	ret
