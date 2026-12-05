#: fn memmove [d, s, n, b, len]
#:   in     a0: int(d), a1: int(s), a2: int(n)
#:   borrow b |-> bytes[len] rw
#:   where  0 <= n < 2^63, b <= d, d + n <= b + len, b <= s, s + n <= b + len
#:   out    a0: int(d)
#:   stack  0
	.section .text.memmove,"ax",@progbits
	.globl memmove
	.p2align 2
	.type memmove,@function
memmove:
	bgeu	a1, a0, .Lmemmove_34    # 0: 02a5fa63
	beq	a2, zero, .Lmemmove_54  # 4: 04060863
	sub	a3, zero, a2            # 8: 40c006b3
	addi	a4, a2, -1              # c: fff60713
	add	a2, a0, a4              # 10: 00e50633
	add	a1, a1, a4              # 14: 00e585b3
.Lmemmove_18:
	#: inv [m] a2: int(d+m-1), a1: int(s+m-1), a3: int(-m) where 1 <= m <= n decreases m
	lbu	a4, 0(a1)               # 18: 0005c703
	addi	a3, a3, 1               # 1c: 00168693
	sb	a4, 0(a2)               # 20: 00e60023
	addi	a2, a2, -1              # 24: fff60613
	addi	a1, a1, -1              # 28: fff58593
	bne	a3, zero, .Lmemmove_18  # 2c: fe0696e3
	jal	zero, .Lmemmove_54      # 30: 0240006f
.Lmemmove_34:
	beq	a2, zero, .Lmemmove_54  # 34: 02060063
	add	a2, a0, a2              # 38: 00c50633
	addi	a3, a0, 0               # 3c: 00050693
.Lmemmove_40:
	#: inv [m] a1: int(s+n-m), a3: int(d+n-m), a2: int(d+n) where 1 <= m <= n decreases m
	lbu	a4, 0(a1)               # 40: 0005c703
	sb	a4, 0(a3)               # 44: 00e68023
	addi	a3, a3, 1               # 48: 00168693
	addi	a1, a1, 1               # 4c: 00158593
	bne	a3, a2, .Lmemmove_40    # 50: fec698e3
.Lmemmove_54:
	jalr	zero, 0(ra)             # 54: 00008067
	.size memmove, .-memmove
