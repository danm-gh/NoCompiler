# A region whose length is a big-endian 32-bit header field (I43): byte fields u8(b),
# byte loads, an or of disjoint bits, a call that instantiates the byte variables, and an
# explicit-length wrapper that checks the header field against its own length first.
#! expect rd: accept
#! expect caller: accept
#! expect wrap: accept
#: fn rd [p, b0, b1, b2, b3, i] in a0: int(p), a1: u64(i) borrow p |-> bytes[40] ro {4: u8(b0), 5: u8(b1), 6: u8(b2), 7: u8(b3)}, p |-> bytes[16777216*b0 + 65536*b1 + 256*b2 + b3] ro where 0 <= b0 < 256, 0 <= b1 < 256, 0 <= b2 < 256, 0 <= b3 < 256 out a0: int stack 0
	.text
	.globl rd
	.type rd,@function
rd:
	lbu	a2, 4(a0)
	lbu	a3, 5(a0)
	lbu	a4, 6(a0)
	lbu	a5, 7(a0)
	slliw	a2, a2, 24
	slli	a3, a3, 16
	slli	a4, a4, 8
	or	a2, a3, a2
	or	a4, a4, a5
	or	a2, a2, a4
	slli	a2, a2, 32
	srli	a2, a2, 32
	bgeu	a1, a2, .Lout
	add	a0, a0, a1
	lbu	a0, 0(a0)
	ret
.Lout:
	li	a0, 0
	ret
	.size rd, .-rd

#: fn caller [p, b0, b1, b2, b3] in a0: int(p) borrow p |-> bytes[40] ro {4: u8(b0), 5: u8(b1), 6: u8(b2), 7: u8(b3)}, p |-> bytes[16777216*b0 + 65536*b1 + 256*b2 + b3] ro where 0 <= b0 < 256, 0 <= b1 < 256, 0 <= b2 < 256, 0 <= b3 < 256 out a0: int frame 16 slots 8 stack 16
	.globl caller
	.type caller,@function
caller:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	li	a1, 3
	call	rd
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
	.size caller, .-caller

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
	slliw	a3, a3, 24
	slli	a4, a4, 16
	slli	a5, a5, 8
	or	a3, a4, a3
	or	a5, a5, a6
	or	a3, a3, a5
	slli	a3, a3, 32
	srli	a3, a3, 32
	bltu	a1, a3, .Lwfail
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
