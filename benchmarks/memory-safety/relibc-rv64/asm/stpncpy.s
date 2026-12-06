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

#: fn stpncpy [d, s, n]
#:   in     a0: int(d), a1: int(s), a2: int(n)
#:   borrow d |-> bytes[n] rw
#:   borrow s |-> bytes[n] ro
#:   out    a0: int
#:   stack  16
	.section .text.stpncpy,"ax",@progbits
	.globl stpncpy
	.p2align 2
	.type stpncpy,@function
stpncpy:
	beq	a2, zero, .Lstpncpy_20  # 0: 02060063
.Lstpncpy_4:
	#: inv [m] a0: int(d+n-m), a1: int(s+n-m), a2: int(m) where 1 <= m <= n decreases m
	lbu	a3, 0(a1)               # 4: 0005c683
	sb	a3, 0(a0)               # 8: 00d50023
	beq	a3, zero, .Lstpncpy_20  # c: 00068a63
	addi	a2, a2, -1              # 10: fff60613
	addi	a0, a0, 1               # 14: 00150513
	addi	a1, a1, 1               # 18: 00158593
	bne	a2, zero, .Lstpncpy_4   # 1c: fe0614e3
.Lstpncpy_20:
	#: join [m] a0: int(d+n-m), a1: int(s+n-m), a2: int(m) where 0 <= m <= n
	addi	a1, zero, 0             # 20: 00000593
	tail	memset                  # 24: 00000317 00030067
	.size stpncpy, .-stpncpy
