#: fn f [ρ, x]
#:   in     a0: int(ρ), a1: int(x)
#:   borrow ρ ↦ bytes[8] ro
#:   where  8 ∣ ρ
#:   out    a0: int
#:   stack  16
#:   frame  16 slots 0, 8
#: fn main [ρ, x]
#:   in     a0: int(ρ), a1: int(x)
#:   borrow ρ ↦ bytes[8] ro
#:   where  8 ∣ ρ
#:   out a0: int where false
#:   stack  16 exits
	.text
	.globl	main
	.p2align	2
main:
	mv	s1, a0
	jal	ra, f
	mv	a1, a0
	addi	a0, s1, 4
	jal	ra, f
	li	a7, 93
	ecall
	.globl	f
	.p2align	2
f:
	addi	sp, sp, -16
	sd	a1, 8(sp)
	ld	a0, 0(a0)
	ld	a1, 8(sp)
	add	a0, a0, a1
	addi	sp, sp, 16
	ret
