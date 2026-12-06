# musl 1.2.5 src/string/wmemset.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (batch 2, fixed before compiling): accept
# Expected now (after reading the compiled code): accept.
#! expect wmemset: accept
#: fn wmemset [d, n]
#:   in     a0: int(d), a2: int(n)
#:   borrow d |-> bytes[4n] rw
#:   where  4 | d
#:   out    a0: int(d)
#:   stack  0
	.section .text.wmemset,"ax",@progbits
	.globl wmemset
	.p2align 2
	.type wmemset,@function
wmemset:
	beq	a2, zero, .Lwmemset_1c  # 0: 00060e63
	slli	a2, a2, 2               # 4: 00261613
	add	a2, a0, a2              # 8: 00c50633
	addi	a3, a0, 0               # c: 00050693
.Lwmemset_10:
	#: inv [m] a3: int(d + 4n - 4m), a2: int(d + 4n) where 1 <= m <= n decreases m
	sw	a1, 0(a3)               # 10: 00b6a023
	addi	a3, a3, 4               # 14: 00468693
	bne	a3, a2, .Lwmemset_10    # 18: fec69ce3
.Lwmemset_1c:
	jalr	zero, 0(ra)             # 1c: 00008067
	.size wmemset, .-wmemset
