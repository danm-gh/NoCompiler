# Typed-checker rules added for RV64 (each has a neg_ file one byte past the bound):
# a constant byte field read as an index, the product of two bounded operands, srai by 63 of
# a non-negative value, a 32-bit add whose operands keep the result in range, an or with -2^k
# (the low k bits minus 2^k), and a branch edge that the facts make infeasible.
#! expect cf_ok: accept
#! expect mul_ok: accept
#! expect sm_ok: accept
#! expect w_ok: accept
#! expect or_ok: accept
#! expect ie_ok: accept

#: fn cf_ok [p] in a0: int(p) borrow p |-> bytes[16] ro {0: u8(15)} out a0: int stack 0
	.text
	.globl cf_ok
	.type cf_ok,@function
cf_ok:
	lbu a1, 0(a0)
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size cf_ok, .-cf_ok

#: fn mul_ok [p, i, j] in a0: int(p), a1: int(i), a2: int(j) borrow p |-> bytes[10] ro where 0 <= i < 4, 0 <= j < 4 out a0: int stack 0
	.text
	.globl mul_ok
	.type mul_ok,@function
mul_ok:
	mul a1, a1, a2
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size mul_ok, .-mul_ok

#: fn sm_ok [p, i] in a0: int(p), a1: int(i) borrow p |-> bytes[1] ro where 0 <= i < 4 out a0: int stack 0
	.text
	.globl sm_ok
	.type sm_ok,@function
sm_ok:
	srai a1, a1, 63
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size sm_ok, .-sm_ok

#: fn w_ok [p, i, j] in a0: int(p), a1: int(i), a2: int(j) borrow p |-> bytes[7] ro where 0 <= i < 4, 0 <= j < 4 out a0: int stack 0
	.text
	.globl w_ok
	.type w_ok,@function
w_ok:
	addw a1, a1, a2
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size w_ok, .-w_ok

#: fn or_ok [p, i] in a0: int(p), a1: int(i) borrow p |-> bytes[8] ro where 0 <= i < 8 out a0: int stack 0
	.text
	.globl or_ok
	.type or_ok,@function
or_ok:
	ori a1, a1, -8
	add a0, a0, a1
	lbu a0, 8(a0)
	ret
	.size or_ok, .-or_ok

#: fn ie_ok [p, i] in a0: int(p), a1: int(i) borrow p |-> bytes[8] ro where 0 <= i < 4 out a0: int stack 0
	.text
	.globl ie_ok
	.type ie_ok,@function
ie_ok:
	li t0, 4
	bgeu a1, t0, .Lbad_ie_ok
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
.Lbad_ie_ok:
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size ie_ok, .-ie_ok
