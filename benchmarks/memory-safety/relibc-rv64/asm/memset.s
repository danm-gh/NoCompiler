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
	.section .text.memset,"ax",@progbits
	.globl memset
	.p2align 2
	.type memset,@function
memset:
	beq	a2, zero, .Lmemset_18   # 0: 00060c63
	add	a2, a0, a2              # 4: 00c50633
	addi	a3, a0, 0               # 8: 00050693
.Lmemset_c:
	#: inv [m] a3: int(s+n-m), a2: int(s+n) where 1 <= m <= n decreases m
	sb	a1, 0(a3)               # c: 00b68023
	addi	a3, a3, 1               # 10: 00168693
	bne	a3, a2, .Lmemset_c      # 14: fec69ce3
.Lmemset_18:
	jalr	zero, 0(ra)             # 18: 00008067
	.size memset, .-memset
