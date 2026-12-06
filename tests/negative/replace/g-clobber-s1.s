# Negative case for tests/negative/cases.toml: g clobbers s1, the caller's loop counter
# Whole-program replacement test (docs/implementation/replacement-notes.md §4, RelTests/ReplaceRV64):
# main calls f and g twice in a loop; f and g are the replaced regions (this file: the candidate).
	.text
	.globl	main
	.p2align	2
main:
	addi	s1, zero, 2
.Lloop:
	jal	ra, f
	jal	ra, g
	addi	s1, s1, -1
	bne	s1, zero, .Lloop
	unimp
#: fn f [x]
#:   in     a0: int(x)
#:   out    a0: int
	.globl	f
	.p2align	2
f:
	add	a0, a0, a0
	ret
#: fn g [x]
#:   in     a0: int(x)
#:   out    a0: int
	.globl	g
	.p2align	2
g:
	addi	a0, a0, 3
	addi	s1, zero, 0
	ret
