# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# unsigned bump(unsigned x){ return x + 7; }
# without the upper bound on a, the 32-bit sum may wrap
#! expect bump: reject ret-out
	.text
#: fn bump [m, a]
#:   in     x0: int(m)
#:   where  4294967296 ∣ m − a
#:   out    x0: int(a + 7)
#:   stack  0
bump:
	add	w0, w0, #7
	ret
