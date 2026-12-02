	.text
	.file	"neon.c"
	.globl	add4
	.p2align	2
	.type	add4,@function
add4:
	ldr	q0, [x1]
	ldr	q1, [x2]
	add	v0.4s, v1.4s, v0.4s
	str	q0, [x0]
	ret
.Lfunc_end0:
	.size	add4, .Lfunc_end0-add4

	.globl	add16
	.p2align	2
	.type	add16,@function
add16:
	ldr	q0, [x1]
	ldr	q1, [x2]
	add	v0.16b, v1.16b, v0.16b
	str	q0, [x0]
	ret
.Lfunc_end1:
	.size	add16, .Lfunc_end1-add16

	.globl	mla4
	.p2align	2
	.type	mla4,@function
mla4:
	ldr	q0, [x1]
	ldr	q1, [x2]
	ldr	q2, [x0]
	mla	v2.4s, v1.4s, v0.4s
	str	q2, [x0]
	ret
.Lfunc_end2:
	.size	mla4, .Lfunc_end2-mla4

	.globl	sub8h
	.p2align	2
	.type	sub8h,@function
sub8h:
	ldr	q0, [x1]
	ldr	q1, [x2]
	sub	v0.8h, v0.8h, v1.8h
	str	q0, [x0]
	ret
.Lfunc_end3:
	.size	sub8h, .Lfunc_end3-sub8h

	.globl	dot16
	.p2align	2
	.type	dot16,@function
dot16:
	ldr	q0, [x0]
	ldr	q1, [x1]
	smull	v2.4s, v1.4h, v0.4h
	smlal2	v2.4s, v1.8h, v0.8h
	addv	s0, v2.4s
	fmov	w0, s0
	ret
.Lfunc_end4:
	.size	dot16, .Lfunc_end4-dot16

	.globl	sum8
	.p2align	2
	.type	sum8,@function
sum8:
	ldp	q1, q0, [x0]
	add	v0.4s, v1.4s, v0.4s
	addv	s0, v0.4s
	fmov	w0, s0
	ret
.Lfunc_end5:
	.size	sum8, .Lfunc_end5-sum8

	.globl	dot8
	.p2align	2
	.type	dot8,@function
dot8:
	ldr	q0, [x0]
	ldr	q1, [x1]
	sshll	v2.8h, v0.8b, #0
	sshll	v3.8h, v1.8b, #0
	sshll2	v0.8h, v0.16b, #0
	smull2	v4.4s, v3.8h, v2.8h
	smull	v2.4s, v3.4h, v2.4h
	sshll2	v1.8h, v1.16b, #0
	smlal2	v4.4s, v1.8h, v0.8h
	smlal	v2.4s, v1.4h, v0.4h
	add	v0.4s, v2.4s, v4.4s
	addv	s0, v0.4s
	fmov	w0, s0
	ret
.Lfunc_end6:
	.size	dot8, .Lfunc_end6-dot8

	.globl	udot8
	.p2align	2
	.type	udot8,@function
udot8:
	ldr	q0, [x0]
	ldr	q1, [x1]
	ushll	v2.8h, v0.8b, #0
	ushll	v3.8h, v1.8b, #0
	ushll2	v0.8h, v0.16b, #0
	umull2	v4.4s, v3.8h, v2.8h
	umull	v2.4s, v3.4h, v2.4h
	ushll2	v1.8h, v1.16b, #0
	umlal2	v4.4s, v1.8h, v0.8h
	umlal	v2.4s, v1.4h, v0.4h
	add	v0.4s, v2.4s, v4.4s
	addv	s0, v0.4s
	fmov	w0, s0
	ret
.Lfunc_end7:
	.size	udot8, .Lfunc_end7-udot8

	.globl	scale
	.p2align	2
	.type	scale,@function
scale:
	ldp	d0, d1, [x1]
	dup	v2.4s, w2
	sshll	v0.4s, v0.4h, #0
	sshll	v1.4s, v1.4h, #0
	mul	v0.4s, v2.4s, v0.4s
	mul	v1.4s, v2.4s, v1.4s
	stp	q0, q1, [x0]
	ret
.Lfunc_end8:
	.size	scale, .Lfunc_end8-scale

	.globl	sra4
	.p2align	2
	.type	sra4,@function
sra4:
	ldr	q0, [x1]
	sshr	v0.4s, v0.4s, #3
	str	q0, [x0]
	ret
.Lfunc_end9:
	.size	sra4, .Lfunc_end9-sra4

	.globl	splat
	.p2align	2
	.type	splat,@function
splat:
	dup	v0.4s, w1
	str	q0, [x0]
	ret
.Lfunc_end10:
	.size	splat, .Lfunc_end10-splat

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
