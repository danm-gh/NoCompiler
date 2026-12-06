# musl 1.2.5 src/stdlib/div.c (MIT, see examples/musl/COPYRIGHT), compiled by benchmarks/memory-safety/musl-rv64/build.sh.
# Instructions as compiled, unchanged (benchmarks/memory-safety/musl-rv64/verify.sh checks the bytes).
# Annotations are the lines that start with hash-colon (docs/reference/syntax.md).
# Predicted (batch 3, fixed before compiling): accept
# Expected now (after reading the compiled code): accept: divw/mulw/subw/add.uw/or give int; div_t comes back packed in a0.
#! expect div: accept
#: fn div [a, b]
#:   in     a0: int(a), a1: int(b)
#:   out    a0: int
#:   stack  0
	.section .text.div,"ax",@progbits
	.globl div
	.p2align 2
	.type div,@function
div:
	beq	a1, zero, .Ldiv_34      # 0: 02058a63
	lui	a2, 524288              # 4: 80000637
	bne	a0, a2, .Ldiv_14        # 8: 00c51663
	addi	a2, zero, -1            # c: fff00613
	beq	a1, a2, .Ldiv_44        # 10: 02c58a63
.Ldiv_14:
	divw	a2, a0, a1              # 14: 02b5463b
	mul	a1, a2, a1              # 18: 02b605b3
	slli	a2, a2, 32              # 1c: 02061613
	sub	a0, a0, a1              # 20: 40b50533
	slli	a0, a0, 32              # 24: 02051513
	srli	a2, a2, 32              # 28: 02065613
	or	a0, a0, a2              # 2c: 00c56533
	jalr	zero, 0(ra)             # 30: 00008067
.Ldiv_34:
.Lpcrel_34:
	auipc	a0, %pcrel_hi(.Lanon.991e87bf955caec61975a40eb603efa3.135)# 34: 00000517
	addi	a0, a0, %pcrel_lo(.Lpcrel_34)# 38: 00050513
	call	_RNvNtNtCscLmUuAFhUyu_4core9panicking11panic_const23panic_const_div_by_zero# 3c: 00000097 000080e7
.Ldiv_44:
.Lpcrel_44:
	auipc	a0, %pcrel_hi(.Lanon.991e87bf955caec61975a40eb603efa3.135)# 44: 00000517
	addi	a0, a0, %pcrel_lo(.Lpcrel_44)# 48: 00050513
	call	_RNvNtNtCscLmUuAFhUyu_4core9panicking11panic_const24panic_const_div_overflow# 4c: 00000097 000080e7
	.size div, .-div

	.section .data.rel.ro..Lanon.991e87bf955caec61975a40eb603efa3.135,"aw",@progbits
	.p2align 3
.Lanon.991e87bf955caec61975a40eb603efa3.135:
	.quad	0x0000000000000000
	.quad	0x0000000000000018
	.quad	0x0000000f00000129
