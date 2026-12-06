# musl 1.2.5 src/misc/a64l.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (writes the static buffer l64a.s: the static rw rule needs it lent by the signature; then lsr w by 6 per step, a finite disjunction as on RISC-V)
# Expected now (after running the checker): accept, unlike RISC-V (srliw had no rule there): lsr w0, w0, #6 has the shift rule (y < 2^(32-6k) after k steps), and the static buffer l64a.s is lent by the signature. The first run failed with "unknown variable @l64a_s" in the inv: AArch64 annotations did not see the data symbols; fixed in check.rs (the scope starts from the @sym variables, as on RISC-V).
#! expect l64a: accept
#: fn l64a [x]
#:   in     x0: int(x)
#:   borrow @l64a_s |-> bytes[7] rw
#:   out    x0: int
#:   stack  0
	.section .text.l64a,"ax",@progbits
	.globl l64a
	.p2align 2
	.type l64a,@function
l64a:
	adrp	x8, l64a_s                         // 0: 90000008
	add	x8, x8, :lo12:l64a_s                // 4: 91000108
	cbz	w0, .Lo30                           // 8: 34000140
	adrp	x9, digits                         // c: 90000009
	add	x9, x9, :lo12:digits                // 10: 91000129
.Lo14:
	#: inv [k, y] x8: int(@l64a_s + k), x0: int(y) where (k = 0 || (k = 1 && 0 <= y < 2^26) || (k = 2 && 0 <= y < 2^20) || (k = 3 && 0 <= y < 2^14) || (k = 4 && 0 <= y < 2^8) || (k = 5 && 0 <= y < 2^2)) decreases 5 - k
	and	x10, x0, #0x3f                      // 14: 9240140a
	lsr	w11, w0, #6                         // 18: 53067c0b
	cmp	w0, #63                             // 1c: 7100fc1f
	mov	w0, w11                             // 20: 2a0b03e0
	ldrb	w10, [x9, x10]                     // 24: 386a692a
	strb	w10, [x8], #1                      // 28: 3800150a
	b.hi	.Lo14                              // 2c: 54ffff48
.Lo30:
	#: join [k] x8: int(@l64a_s + k) where 0 <= k <= 6
	adrp	x0, l64a_s                         // 30: 90000000
	add	x0, x0, :lo12:l64a_s                // 34: 91000000
	strb	wzr, [x8]                          // 38: 3900011f
	ret                                     // 3c: d65f03c0
	.size l64a, .-l64a
	.section .bss.l64a.s,"aw",@nobits
	.p2align 0
	.type l64a_s,@object
l64a_s:
	.zero 7
	.size l64a_s, 7
	.section .rodata.digits,"a",@progbits
	.p2align 0
	.type digits,@object
digits:
	.byte 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68
	.byte 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84
	.byte 85, 86, 87, 88, 89, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106
	.byte 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122
	.byte 0
	.size digits, 65
