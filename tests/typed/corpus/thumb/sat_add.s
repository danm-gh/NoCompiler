# Typed Thumb-2 DSP example: saturating 32-bit add (ARMv7E-M `qadd`, matches fixtures/armv7em).
#! target thumb
#! expect sat_add: accept
#: fn sat_add [a, b]
#:   in     r0: int(a), r1: int(b)
#:   out    r0: int
#:   stack  0
	.syntax unified
	.thumb
	.text
	.globl sat_add
	.thumb_func
	.type sat_add,%function
sat_add:
	qadd r0, r0, r1
	bx lr
	.size sat_add, .-sat_add
