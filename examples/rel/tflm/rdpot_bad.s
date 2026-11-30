	.text
	.option norelax
	.option norvc
	.p2align 2
	.globl rounding_divide_by_pot
	.type rounding_divide_by_pot,@function
rounding_divide_by_pot:
	# Round x - (x < 0) to nearest with ties toward positive infinity.
	# The rotated high bit supplies the increment, including at exponent 0.
	srai	a2, a0, 63
	add	a2, a0, a2
	ror	a3, a2, a1
	sra	a0, a2, a1
	srli	a3, a3, 62
	add	a0, a0, a3
	ret
.Lfunc_end0:
	.size rounding_divide_by_pot, .Lfunc_end0-rounding_divide_by_pot
