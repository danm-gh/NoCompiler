# A function typing 'in sp' is checked on its own; a call of it is not supported.
#! expect f: reject sig
#: extern fn h [sa] in sp: int(sa) borrow sa |-> bytes[8] ro stack 0

#: fn f
#:   stack 16
#:   frame 16 slots 0
	.text
	.globl f
	.type f,@function
f:
	addi sp, sp, -16
	sd ra, 0(sp)
	call h
	ld ra, 0(sp)
	addi sp, sp, 16
	ret
	.size f, .-f
