// Replacement adapter test (RelTests/ReplaceGenA64): x0 := 2·x0, by add.
#: fn dbl [x]
#:   in     x0: int(x)
#:   out    x0: int
#:   stack  0
	.text
	.globl	dbl
	.p2align	2
dbl:
	add	x0, x0, x0
	ret
