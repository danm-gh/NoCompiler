# musl 1.2.5 src/string/strncmp.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed before compiling): accept (signature stronger than C)
# Expected now (after reading the compiled code): reject (v0 rules). The loop test 'l[i] && r[i] && n && l[i]==r[i]' is compiled branch-free (sltu/sltiu/and/xor at 0x18-0x30, one beq at 0x34). Those ops are 'not in the table' (int only), so the fall-through of 0x34 has no fact m >= 1, and the load lbu a3, 0(a0) at 0x38 (address l + n - m) is not provably below l + n. First failure: memory rule at 0x38.
#! expect strncmp: accept
#: fn strncmp [l, r, n]
#:   in     a0: int(l), a1: int(r), a2: int(n)
#:   borrow l |-> bytes[n] ro
#:   borrow r |-> bytes[n] ro
#:   out    a0: int
#:   stack  0
	.section .text.strncmp,"ax",@progbits
	.globl strncmp
	.p2align 2
	.type strncmp,@function
strncmp:
	beq	a2, zero, .Lstrncmp_24  # 0: 02060263
.Lstrncmp_4:
	#: inv [m] a0: int(l+n-m), a1: int(r+n-m), a2: int(m) where 1 <= m <= n decreases m
	lbu	a3, 0(a0)               # 4: 00054683
	lbu	a4, 0(a1)               # 8: 0005c703
	beq	a3, zero, .Lstrncmp_2c  # c: 02068063
	bne	a3, a4, .Lstrncmp_2c    # 10: 00e69e63
	addi	a1, a1, 1               # 14: 00158593
	addi	a2, a2, -1              # 18: fff60613
	addi	a0, a0, 1               # 1c: 00150513
	bne	a2, zero, .Lstrncmp_4   # 20: fe0612e3
.Lstrncmp_24:
	addi	a0, zero, 0             # 24: 00000513
	jalr	zero, 0(ra)             # 28: 00008067
.Lstrncmp_2c:
	sub	a0, a3, a4              # 2c: 40e68533
	jalr	zero, 0(ra)             # 30: 00008067
	.size strncmp, .-strncmp
