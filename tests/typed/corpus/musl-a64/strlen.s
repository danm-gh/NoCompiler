# musl 1.2.5 src/string/strlen.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): not expressible (as on RISC-V: the loops stop on memory contents, so no bound on the address)
# Expected now (after running the checker): not expressible, as predicted. With the closest signature (s |-> bytes[n] ro) the first failure is the first byte load (0xc) when n = 0; the loops stop on memory contents, so no bound on the address holds (RISC-V: loop-inv).
#! expect strlen: reject mem-bounds
#: fn strlen [s, n]
#:   in     x0: int(s)
#:   borrow s |-> bytes[n] ro
#:   out    x0: int
#:   stack  0
# Not the C contract: C needs "a NUL at some s+k with s..s+k readable", not a v0 signature.
	.section .text.strlen,"ax",@progbits
	.globl strlen
	.p2align 2
	.type strlen,@function
strlen:
	mov	x8, x0                              // 0: aa0003e8
	tst	x0, #0x7                            // 4: f240081f
	b.eq	.Loac                              // 8: 54000520
	ldrb	w8, [x0]                           // c: 39400008
	mov	x9, x0                              // 10: aa0003e9
	cbz	w8, .Lod8                           // 14: 34000628
	and	x8, x0, #0xfffffffffffffff8         // 18: 927df008
	add	x9, x0, #1                          // 1c: 91000409
	add	x8, x8, #8                          // 20: 91002108
	tst	x9, #0x7                            // 24: f240093f
	b.eq	.Loac                              // 28: 54000420
	ldrb	w10, [x9]                          // 2c: 3940012a
	cbz	w10, .Lod8                          // 30: 3400054a
	add	x9, x0, #2                          // 34: 91000809
	tst	x9, #0x7                            // 38: f240093f
	b.eq	.Loac                              // 3c: 54000380
	ldrb	w10, [x9]                          // 40: 3940012a
	cbz	w10, .Lod8                          // 44: 340004aa
	add	x9, x0, #3                          // 48: 91000c09
	tst	x9, #0x7                            // 4c: f240093f
	b.eq	.Loac                              // 50: 540002e0
	ldrb	w10, [x9]                          // 54: 3940012a
	cbz	w10, .Lod8                          // 58: 3400040a
	add	x9, x0, #4                          // 5c: 91001009
	tst	x9, #0x7                            // 60: f240093f
	b.eq	.Loac                              // 64: 54000240
	ldrb	w10, [x9]                          // 68: 3940012a
	cbz	w10, .Lod8                          // 6c: 3400036a
	add	x9, x0, #5                          // 70: 91001409
	tst	x9, #0x7                            // 74: f240093f
	b.eq	.Loac                              // 78: 540001a0
	ldrb	w10, [x9]                          // 7c: 3940012a
	cbz	w10, .Lod8                          // 80: 340002ca
	add	x9, x0, #6                          // 84: 91001809
	tst	x9, #0x7                            // 88: f240093f
	b.eq	.Loac                              // 8c: 54000100
	ldrb	w10, [x9]                          // 90: 3940012a
	cbz	w10, .Lod8                          // 94: 3400022a
	add	x9, x0, #7                          // 98: 91001c09
	tst	x9, #0x7                            // 9c: f240093f
	b.eq	.Loac                              // a0: 54000060
	ldrb	w10, [x9]                          // a4: 3940012a
	cbz	w10, .Lod8                          // a8: 3400018a
.Loac:
	sub	x9, x8, #9                          // ac: d1002509
	mov	x8, #-72340172838076674             // b0: b207dbe8
	movk	x8, #65279                         // b4: f29fdfe8
.Lob8:
	#: inv [p] x9: int(p - 9) where s <= p, p + 8 <= s + n decreases s + n - p
	ldur	x10, [x9, #9]                      // b8: f840912a
	add	x9, x9, #8                          // bc: 91002129
	add	x11, x10, x8                        // c0: 8b08014b
	bic	x10, x11, x10                       // c4: 8a2a016a
	tst	x10, #0x8080808080808080            // c8: f201c15f
	b.eq	.Lob8                              // cc: 54ffff60
.Lod0:
	#: inv [p] x9: int(p - 1) where s <= p < s + n decreases s + n - p
	ldrb	w8, [x9, #1]!                      // d0: 38401d28
	cbnz	w8, .Lod0                          // d4: 35ffffe8
.Lod8:
	sub	x0, x9, x0                          // d8: cb000120
	ret                                     // dc: d65f03c0
	.size strlen, .-strlen
