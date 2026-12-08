// Calls run as part of the function (docs/implementation/relational-checker.md, level 0); AArch64 twin of
// examples/rel/calls_loop.s. call_bad adds 1 twice.
//   nocompiler-rel prove examples/rel/a64/calls_loop.s:call_l examples/rel/a64/calls_loop.s:call_r --outs x0 --zone 16 --infer rust \
//     --pre "16 <=u sp" --pre "x1 <=u 64" --pre "x0 <u x0 + 512" --pre "x0 + 512 <=u sp - 16"
	.text
	.p2align 2
	.globl sum
sum:
	mov	x2, #0
	cbz	x1, 2f
1:	ldr	x3, [x0], #8
	add	x2, x2, x3
	subs	x1, x1, #1
	b.ne	1b
2:	mov	x0, x2
	ret
	.globl call_l
call_l:
	stp	x29, x30, [sp, #-16]!
	mov	x29, sp
	bl	sum
	add	x0, x0, #1
	ldp	x29, x30, [sp], #16
	ret
	.globl call_r
call_r:
	mov	x2, #1
	cbz	x1, 2f
1:	ldr	x3, [x0], #8
	add	x2, x2, x3
	subs	x1, x1, #1
	b.ne	1b
2:	mov	x0, x2
	ret
	.globl call_bad
call_bad:
	mov	x2, #1
	cbz	x1, 2f
1:	ldr	x3, [x0], #8
	add	x2, x2, x3
	subs	x1, x1, #1
	b.ne	1b
2:	add	x0, x2, #1
	ret
