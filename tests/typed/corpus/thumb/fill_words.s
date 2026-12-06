# Typed Thumb-2 IT + loop example: fill `n` 32-bit words (matches `fill_words` in kernels-cortex-m7.elf).
#! target thumb
#! expect fill_words: accept
#: fn fill_words [p, n, v]
#:   in     r0: int(p), r1: int(n), r2: int(v)
#:   borrow p ↦ bytes[4n] rw
#:   where  4 ∣ p
#:   stack  0
	.syntax unified
	.thumb
	.text
	.globl fill_words
	.thumb_func
	.type fill_words,%function
fill_words:
	cmp r1, #0
	it eq
	bxeq lr
	subs r0, #4
.Lloop:
	#: inv [m, q] r0: int(q), r1: int(m), r2: int(v) where 4 ∣ p, 1 ≤ m, m ≤ n, q = p − 4 + 4n − 4m decreases m
	subs r1, #1
	str r2, [r0, #4]!
	bne .Lloop
	bx lr
	.size fill_words, .-fill_words
