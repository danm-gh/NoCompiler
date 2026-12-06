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


# musl 1.2.5 src/string/wmemcpy.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (batch 2, fixed before compiling): accept
# Expected now (after reading the compiled code): accept.
#! expect wmemcpy: accept
#: fn wmemcpy [d, s, n]
#:   in     a0: int(d), a1: int(s), a2: int(n)
#:   borrow d |-> bytes[4n] rw
#:   borrow s |-> bytes[4n] ro
#:   where  4 | d, 4 | s
#:   out    a0: int(d)
#:   stack  0
	.section .text.wmemcpy,"ax",@progbits
	.globl wmemcpy
	.p2align 2
	.type wmemcpy,@function
wmemcpy:
	slli	a2, a2, 2               # 0: 00261613
	tail	memcpy                  # 4: 00000317 00030067
	.size wmemcpy, .-wmemcpy
