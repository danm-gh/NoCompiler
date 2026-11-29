# The wrapper does not check the header's length against its own (I43): the body clause
# of the callee is not covered by the n bytes it holds.
#! expect wrap: reject call-cap
#: fn rd [p, b0, b1, b2, b3, i] in a0: int(p), a1: u64(i) borrow p |-> bytes[40] ro {4: u8(b0), 5: u8(b1), 6: u8(b2), 7: u8(b3)}, p |-> bytes[16777216*b0 + 65536*b1 + 256*b2 + b3] ro where 0 <= b0 < 256, 0 <= b1 < 256, 0 <= b2 < 256, 0 <= b3 < 256 out a0: int stack 0
	.text
	.globl rd
	.type rd,@function
rd:
	li	a0, 0
	ret
	.size rd, .-rd

#: fn wrap [p, n, i] in a0: int(p), a1: u64(n), a2: u64(i) borrow p |-> bytes[n] ro where p + n < 2^64 out a0: int frame 16 slots 8 stack 16
	.globl wrap
	.type wrap,@function
wrap:
	li	t0, 40
	bltu	a1, t0, .Lwfail
	lbu	a3, 4(a0)
	lbu	a4, 5(a0)
	lbu	a5, 6(a0)
	lbu	a6, 7(a0)
	addi	sp, sp, -16
	sd	ra, 8(sp)
	mv	a1, a2
	call	rd
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
.Lwfail:
	li	a0, -1
	ret
	.size wrap, .-wrap
