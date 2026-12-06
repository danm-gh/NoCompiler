# musl 1.2.5 src/string/strnlen.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (fixed before compiling): accept (signature stronger than C: n bytes readable)
# Expected now (after reading the compiled code): accept iff auipc/jalr (R_RISCV_CALL) is taken as a call; uses memchr's signature (memchr itself is expected to be rejected).
#! expect strnlen: accept
#: fn memchr [s, n]
#:   in     a0: int(s), a2: int(n)
#:   borrow s |-> bytes[n] ro
#:   out    a0: int
#:   stack  0
#: fn strnlen [s, n]
#:   in     a0: int(s), a1: int(n)
#:   borrow s |-> bytes[n] ro
#:   out    a0: int
#:   stack  32
#:   frame  32 slots 8, 16, 24
	.section .text.strnlen,"ax",@progbits
	.globl strnlen
	.p2align 2
	.type strnlen,@function
strnlen:
	beq	a0, zero, .Lstrnlen_2c  # 0: 02050663
	addi	a2, zero, 0             # 4: 00000613
	beq	a1, zero, .Lstrnlen_24  # 8: 00058e63
.Lstrnlen_c:
	lbu	a3, 0(a0)               # c: 00054683
	beq	a3, zero, .Lstrnlen_24  # 10: 00068a63
	addi	a2, a2, 1               # 14: 00160613
	addi	a0, a0, 1               # 18: 00150513
	bne	a1, a2, .Lstrnlen_c     # 1c: fec598e3
	addi	a2, a1, 0               # 20: 00058613
.Lstrnlen_24:
	addi	a0, a2, 0               # 24: 00060513
	jalr	zero, 0(ra)             # 28: 00008067
.Lstrnlen_2c:
.Lpcrel_2c:
	auipc	a0, %pcrel_hi(.Lanon.97d36bcc89216c7ee50e1acfe39870da.274)# 2c: 00000517
	addi	a0, a0, %pcrel_lo(.Lpcrel_2c)# 30: 00050513
	call	_RNvNtCscLmUuAFhUyu_4core6option13unwrap_failed# 34: 00000097 000080e7
	.size strnlen, .-strnlen

	.section .data.rel.ro..Lanon.97d36bcc89216c7ee50e1acfe39870da.274,"aw",@progbits
	.p2align 3
.Lanon.97d36bcc89216c7ee50e1acfe39870da.274:
	.quad	0x0000000000000000
	.quad	0x0000000000000018
	.quad	0x000000240000023c
