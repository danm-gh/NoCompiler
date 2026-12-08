# Calls run as part of the function (docs/implementation/relational-checker.md, level 0): call_l calls sum,
# whose loop the checker cuts inside the callee; call_r has the loop inline with the +1 folded
# into the start value; call_bad adds 1 twice.
#   nocompiler-rel prove examples/rel/calls_loop.s:call_l examples/rel/calls_loop.s:call_r --zone 16 --range a1:0:64
	.text
	.p2align 2
	.globl sum
sum:
	li	a2, 0
	beqz	a1, 2f
1:	ld	t0, 0(a0)
	add	a2, a2, t0
	addi	a0, a0, 8
	addi	a1, a1, -1
	bnez	a1, 1b
2:	mv	a0, a2
	ret
	.globl call_l
call_l:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	call	sum
	addi	a0, a0, 1
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
	.globl call_r
call_r:
	li	a2, 1
	beqz	a1, 2f
1:	ld	t0, 0(a0)
	add	a2, a2, t0
	addi	a0, a0, 8
	addi	a1, a1, -1
	bnez	a1, 1b
2:	mv	a0, a2
	ret
	.globl call_bad
call_bad:
	li	a2, 1
	beqz	a1, 2f
1:	ld	t0, 0(a0)
	add	a2, a2, t0
	addi	a0, a0, 8
	addi	a1, a1, -1
	bnez	a1, 1b
2:	addi	a0, a2, 1
	ret
