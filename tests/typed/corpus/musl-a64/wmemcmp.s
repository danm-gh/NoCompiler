# musl 1.2.5 src/string/wmemcmp.c (MIT, see examples/musl/COPYRIGHT), compiled for AArch64 by benchmarks/memory-safety/musl-a64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-a64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed after reading the compiled code, before running the checker): accept
# Expected now (after running the checker): accept. cset hi in the result only.
#! expect wmemcmp: accept
#: fn wmemcmp [l, r, n]
#:   in     x0: int(l), x1: int(r), x2: int(n)
#:   borrow l |-> bytes[4n] ro
#:   borrow r |-> bytes[4n] ro
#:   where  4 | l, 4 | r
#:   out    x0: int
#:   stack  0
	.section .text.wmemcmp,"ax",@progbits
	.globl wmemcmp
	.p2align 2
	.type wmemcmp,@function
wmemcmp:
	cbz	x2, .Lo24                           // 0: b4000122
.Lo4:
	#: inv [m] x0: int(l + 4n - 4m), x1: int(r + 4n - 4m), x2: int(m) where 1 <= m <= n decreases m
	ldr	w8, [x0]                            // 4: b9400008
	ldr	w9, [x1]                            // 8: b9400029
	cmp	w8, w9                              // c: 6b09011f
	b.ne	.Lo2c                              // 10: 540000e1
	subs	x2, x2, #1                         // 14: f1000442
	add	x0, x0, #4                          // 18: 91001000
	add	x1, x1, #4                          // 1c: 91001021
	b.ne	.Lo4                               // 20: 54ffff21
.Lo24:
	mov	w0, wzr                             // 24: 2a1f03e0
	ret                                     // 28: d65f03c0
.Lo2c:
	b.hs	.Lo38                              // 2c: 54000062
	mov	w0, #-1                             // 30: 12800000
	ret                                     // 34: d65f03c0
.Lo38:
	cmp	w8, w9                              // 38: 6b09011f
	cset	w0, hi                             // 3c: 1a9f97e0
	ret                                     // 40: d65f03c0
	.size wmemcmp, .-wmemcmp
