# clang 15 -O1 -fno-vectorize --target=aarch64-unknown-elf of the C in the comment, annotated.
# unsigned bump(unsigned x){ return x + 7; }
# claims x + 8
#! expect bump: reject ret-out
	.text
#: fn bump [m, a]
#:   in     x0: int(m)
#:   where  4294967296 ∣ m − a, 0 ≤ a < 4294967289
#:   out    x0: int(a + 8)
#:   stack  0
bump:
	add	w0, w0, #7
	ret
