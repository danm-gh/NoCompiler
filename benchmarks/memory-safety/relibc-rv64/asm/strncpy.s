# musl 1.2.5 src/string/memset.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed before compiling): reject (v0 rules: andi -4, andi 4)
# Expected now (after reading the compiled code): reject (v0 rules), as predicted. 0x50 andi a2, a2, -4 (negative constant: not in the table, a2 becomes an unrelated int), so the store sw a5, -4(a1) at 0x70 (a1 = a3 + a2) is not provably inside s..s+n. Later 0xb0/0xb4 andi 4 + ori 24 lose the offset again.
#! expect memset: accept
#: fn memset [s, n]
#:   in     a0: int(s), a2: int(n)
#:   borrow s |-> bytes[n] rw
#:   out    a0: int(s)
#:   stack  0

#: fn strncpy [d, s, n]
#:   in     a0: int(d), a1: int(s), a2: int(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    a0: int(d)
#:   stack  32
#:   frame  16 slots 0, 8
	.section .text.strncpy,"ax",@progbits
	.globl strncpy
	.p2align 2
	.type strncpy,@function
strncpy:
	addi	sp, sp, -16             # 0: ff010113
	sd	ra, 8(sp)               # 4: 00113423
	sd	s0, 0(sp)               # 8: 00813023
	addi	s0, a0, 0               # c: 00050413
	beq	a2, zero, .Lstrncpy_30  # 10: 02060063
.Lstrncpy_14:
	#: inv [m] a0: int(d+n-m), a1: int(s+n-m), a2: int(m) where 1 <= m <= n decreases m
	lbu	a3, 0(a1)               # 14: 0005c683
	sb	a3, 0(a0)               # 18: 00d50023
	beq	a3, zero, .Lstrncpy_30  # 1c: 00068a63
	addi	a2, a2, -1              # 20: fff60613
	addi	a0, a0, 1               # 24: 00150513
	addi	a1, a1, 1               # 28: 00158593
	bne	a2, zero, .Lstrncpy_14  # 2c: fe0614e3
.Lstrncpy_30:
	#: join [m] a0: int(d+n-m), a1: int(s+n-m), s0: int(d), a2: int(m) where 0 <= m <= n
	addi	a1, zero, 0             # 30: 00000593
	call	memset                  # 34: 00000097 000080e7
	addi	a0, s0, 0               # 3c: 00040513
	ld	ra, 8(sp)               # 40: 00813083
	ld	s0, 0(sp)               # 44: 00013403
	addi	sp, sp, 16              # 48: 01010113
	jalr	zero, 0(ra)             # 4c: 00008067
	.size strncpy, .-strncpy
