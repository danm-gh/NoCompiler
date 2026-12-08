# Stack arguments: `in sp: int(sa)` names the caller's argument area, borrowed read-only
# with one `int` field per argument (as the 9th and 10th integer arguments are passed).
#! expect f: accept
#! expect g: accept
#: fn f [sa, b, c]
#:   in sp: int(sa)
#:   borrow sa |-> bytes[16] ro {0: int(b), 8: int(c)}
#:   where sa <= 18446744073709551600
#:   out a0: int(b + c)
#:   stack 0
	.text
	.globl f
	.type f,@function
f:
	ld a0, 0(sp)
	ld a1, 8(sp)
	add a0, a0, a1
	ret
	.size f, .-f

# The same with a frame: the arguments are above it.
#: fn g [sa, b, c]
#:   in sp: int(sa)
#:   borrow sa |-> bytes[16] ro {0: int(b), 8: int(c)}
#:   where sa <= 18446744073709551600
#:   out a0: int(b + c)
#:   stack 16
#:   frame 16 slots 0
	.globl g
	.type g,@function
g:
	addi sp, sp, -16
	sd ra, 0(sp)
	ld a0, 16(sp)
	ld a1, 24(sp)
	add a0, a0, a1
	ld ra, 0(sp)
	addi sp, sp, 16
	ret
	.size g, .-g
