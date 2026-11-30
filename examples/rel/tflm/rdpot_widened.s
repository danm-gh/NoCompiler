	.text
	.option norelax
	.option norvc
	.p2align 2
	.globl rounding_divide_by_pot
	.type rounding_divide_by_pot,@function
rounding_divide_by_pot:
	# Compute (2*x + 2^exponent - (x < 0)) >> (exponent + 1).
	li	a2, 1
	slt	a3, a0, zero
	sll	a2, a2, a1
	addi	a1, a1, 1
	sub	a2, a2, a3
	sh1add	a0, a0, a2
	sra	a0, a0, a1
	ret
.Lfunc_end0:
	.size rounding_divide_by_pot, .Lfunc_end0-rounding_divide_by_pot
