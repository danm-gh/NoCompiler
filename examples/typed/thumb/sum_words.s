# Typed Thumb-2 loop example: sum `n` 32-bit words (matches `sum_words` in kernels-cortex-m7.elf).
#! expect sum_words: accept
#: fn sum_words [p, n]
#:   in     r0: int(p), r1: int(n)
#:   borrow p ↦ bytes[4n] ro
#:   where  4 ∣ p
#:   out    r0: int
#:   stack  0
	.syntax unified
	.thumb
	.text
	.globl sum_words
	.thumb_func
	.type sum_words,%function
sum_words:
	cbz r1, .Lzero
	subs r2, r0, #4
	movs r0, #0
.Lloop:
	#: inv [m, acc, q] r0: int(acc), r1: int(m), r2: int(q) where 4 ∣ p, 1 ≤ m, m ≤ n, q = p − 4 + 4n − 4m decreases m
	ldr r3, [r2, #4]!
	subs r1, #1
	add r0, r3
	bne .Lloop
	bx lr
.Lzero:
	movs r0, #0
	bx lr
	.size sum_words, .-sum_words
