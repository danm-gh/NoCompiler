# musl 1.2.5 src/string/memset.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): reject (stp w8, w8 through the borrowed pointer at 0x7c: the pair rule is for the stack only)
# Expected now (after running the checker): reject. First run: stp w8, w8, [x10, #4] at 0x7c (pairs in the frame only); with the pair rule the stores up to 0xa4 pass and the failure moves to the entry of the loop 0xe4: orr x14, x13, #0x18 (0x90) has no value rule, so x10 + x14 loses the offset (RISC-V: andi 4 + ori 24, the same C). Missing rule: orr of disjoint bits (x & 4 | 24 = (x & 4) + 24).
#! expect memset: reject loop-inv
#: fn memset [s, c, n]
#:   in     x0: int(s), x1: int(c), x2: u64(n)
#:   borrow s |-> bytes[n] rw
#:   out    x0: int(s)
#:   stack  0
	.section .text.memset,"ax",@progbits
	.globl memset
	.p2align 2
	.type memset,@function
memset:
	cbz	x2, .Lo120                          // 0: b4000902
	add	x8, x2, x0                          // 4: 8b000048
	cmp	x2, #3                              // 8: f1000c5f
	strb	w1, [x0]                           // c: 39000001
	sturb	w1, [x8, #-1]                     // 10: 381ff101
	b.lo	.Lo120                             // 14: 54000863
	cmp	x2, #7                              // 18: f1001c5f
	strb	w1, [x0, #1]                       // 1c: 39000401
	strb	w1, [x0, #2]                       // 20: 39000801
	sturb	w1, [x8, #-2]                     // 24: 381fe101
	sturb	w1, [x8, #-3]                     // 28: 381fd101
	b.lo	.Lo120                             // 2c: 540007a3
	add	x8, x2, x0                          // 30: 8b000048
	cmp	x2, #9                              // 34: f100245f
	strb	w1, [x0, #3]                       // 38: 39000c01
	sturb	w1, [x8, #-4]                     // 3c: 381fc101
	b.lo	.Lo120                             // 40: 54000703
	neg	w8, w0                              // 44: 4b0003e8
	and	w9, w1, #0xff                       // 48: 12001c29
	mov	w10, #16843009                      // 4c: 3200c3ea
	and	x11, x8, #0x3                       // 50: 9240050b
	sub	x12, x2, x11                        // 54: cb0b004c
	mul	w8, w9, w10                         // 58: 1b0a7d28
	add	x10, x0, x11                        // 5c: 8b0b000a
	and	x9, x12, #0xfffffffffffffffc        // 60: 927ef589
	add	x12, x10, x9                        // 64: 8b09014c
	cmp	x9, #9                              // 68: f100253f
	str	w8, [x10]                           // 6c: b9000148
	stur	w8, [x12, #-4]                     // 70: b81fc188
	b.lo	.Lo120                             // 74: 54000563
	cmp	x9, #25                             // 78: f100653f
	stp	w8, w8, [x10, #4]                   // 7c: 2900a148
	stp	w8, w8, [x12, #-12]                 // 80: 293ea188
	b.lo	.Lo120                             // 84: 540004e3
	and	x13, x10, #0x4                      // 88: 927e014d
	stp	w8, w8, [x10, #12]                  // 8c: 2901a148
	orr	x14, x13, #0x18                     // 90: b27d05ae
	stp	w8, w8, [x10, #20]                  // 94: 2902a148
	sub	x9, x9, x14                         // 98: cb0e0129
	stp	w8, w8, [x12, #-28]                 // 9c: 293ca188
	subs	x13, x9, #32                       // a0: f100812d
	stp	w8, w8, [x12, #-20]                 // a4: 293da188
	b.lo	.Lo120                             // a8: 540003c3
	bfi	x8, x8, #32, #32                    // ac: b3607d08
	add	x10, x10, x14                       // b0: 8b0e014a
	cmp	x13, #32                            // b4: f10081bf
	b.lo	.Lo108                             // b8: 54000283
	lsr	x12, x13, #5                        // bc: d345fdac
	add	x11, x14, x11                       // c0: 8b0b01cb
	add	x12, x12, #1                        // c4: 9100058c
	add	x11, x11, x0                        // c8: 8b00016b
	and	x13, x12, #0xffffffffffffffe        // cc: 927fe98d
	add	x11, x11, #32                       // d0: 9100816b
	lsl	x15, x13, #5                        // d4: d37be9af
	mov	x14, x13                            // d8: aa0d03ee
	sub	x9, x9, x15                         // dc: cb0f0129
	add	x10, x10, x15                       // e0: 8b0f014a
.Loe4:
	#: inv [p, m] x11: int(p), x14: int(m) where s + 32 <= p, p + 32 * m <= s + n, 2 <= m, 2 | m decreases m
	stp	x8, x8, [x11, #-32]                 // e4: a93e2168
	subs	x14, x14, #2                       // e8: f10009ce
	stp	x8, x8, [x11]                       // ec: a9002168
	stp	x8, x8, [x11, #-16]                 // f0: a93f2168
	stp	x8, x8, [x11, #16]                  // f4: a9012168
	add	x11, x11, #64                       // f8: 9101016b
	b.ne	.Loe4                              // fc: 54ffff41
	cmp	x12, x13                            // 100: eb0d019f
	b.eq	.Lo120                             // 104: 540000e0
.Lo108:
	#: inv [p, m] x10: int(p), x9: int(m) where s <= p, p + m <= s + n, 32 <= m decreases m
	stp	x8, x8, [x10]                       // 108: a9002148
	sub	x9, x9, #32                         // 10c: d1008129
	stp	x8, x8, [x10, #16]                  // 110: a9012148
	add	x10, x10, #32                       // 114: 9100814a
	cmp	x9, #31                             // 118: f1007d3f
	b.hi	.Lo108                             // 11c: 54ffff68
.Lo120:
	ret                                     // 120: d65f03c0
	.size memset, .-memset
