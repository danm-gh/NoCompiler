# musl 1.2.5 src/string/memcpy.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed before compiling): reject (v0 rules: andi n, 2^k tails)
# Expected now (after reading the compiled code): reject. (1) As predicted, the tails 'if (n&8)', 'if (n&4)', ... are andi a1, a2, 8 + beq (0x15c, 0x17c, ...): x != 0 does not give k >= 8, so lw 4(a4) at 0x168 fails. (2) S2: 33 violations (11 backward-edge targets; the misaligned cases share tail blocks reached backwards). (3) The head loop test '(uintptr_t)s % 4 && n' is branch-free (0x0-0x10, 0x30-0x4c). Annotated in full (added when the checker got --loops natural; same scheme as memcpy-x.ann): head loop, aligned loop, the three misaligned loops, and a join at every tail block.
#! expect memcpy: accept
#! expect-interval memcpy: reject cfg
#: fn memcpy [d, s, n]
#:   in     a0: int(d), a1: int(s), a2: int(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    a0: int(d)
#:   stack  0
	.section .text.memcpy,"ax",@progbits
	.globl memcpy
	.p2align 2
	.type memcpy,@function
memcpy:
	beq	a2, zero, .Lmemcpy_20   # 0: 02060063
	add	a2, a0, a2              # 4: 00c50633
	addi	a3, a0, 0               # 8: 00050693
.Lmemcpy_c:
	#: inv [m] a1: int(s+n-m), a3: int(d+n-m), a2: int(d+n) where 1 <= m <= n decreases m
	lbu	a4, 0(a1)               # c: 0005c703
	sb	a4, 0(a3)               # 10: 00e68023
	addi	a3, a3, 1               # 14: 00168693
	addi	a1, a1, 1               # 18: 00158593
	bne	a3, a2, .Lmemcpy_c      # 1c: fec698e3
.Lmemcpy_20:
	jalr	zero, 0(ra)             # 20: 00008067
	.size memcpy, .-memcpy
