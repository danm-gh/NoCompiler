# The fallback OR rule has no unsigned operand witness.
#! expect bit_or_constant: accept
.text
.globl bit_or_constant
.type bit_or_constant, @function
#: fn bit_or_constant [] in a0: int out a0: int stack 0
bit_or_constant:
  lui a1, 0xff000
  or a0, a0, a1
  ret
.size bit_or_constant, .-bit_or_constant
