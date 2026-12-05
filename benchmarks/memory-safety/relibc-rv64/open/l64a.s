#: fn l64a [x]
#:   in a0: int(x)
#:   borrow @_RNvNtNtCsd0YoKMYK9Q6_6relibc6header6stdlib11L64A_BUFFER |-> bytes[7] rw
#:   out a0: int
#:   stack 0
	.section .text.l64a,"ax",@progbits
	.globl l64a
	.p2align 2
	.type l64a,@function
l64a:
	addiw	a1, a0, 0               # 0: 0005059b
	beq	a1, zero, .Ll64a_88     # 4: 08058263
	srliw	a2, a0, 1               # 8: 0015561b
	lui	a3, 349525              # c: 555556b7
	or	a2, a0, a2              # 10: 00c56633
	addi	a3, a3, 1365            # 14: 55568693
	srliw	a4, a2, 2               # 18: 0026571b
	or	a2, a2, a4              # 1c: 00e66633
	srliw	a4, a2, 4               # 20: 0046571b
	or	a2, a2, a4              # 24: 00e66633
	srliw	a4, a2, 8               # 28: 0086571b
	or	a2, a2, a4              # 2c: 00e66633
	srliw	a4, a2, 16              # 30: 0106571b
	or	a2, a2, a4              # 34: 00e66633
	xori	a2, a2, -1              # 38: fff64613
	srli	a4, a2, 1               # 3c: 00165713
	and	a3, a4, a3              # 40: 00d776b3
	lui	a4, 209715              # 44: 33333737
	addi	a4, a4, 819             # 48: 33370713
	sub	a2, a2, a3              # 4c: 40d60633
	and	a3, a2, a4              # 50: 00e676b3
	srli	a2, a2, 2               # 54: 00265613
	and	a2, a2, a4              # 58: 00e67633
	lui	a4, 61681               # 5c: 0f0f1737
	add	a2, a3, a2              # 60: 00c68633
	srli	a3, a2, 4               # 64: 00465693
	add	a2, a2, a3              # 68: 00d60633
	lui	a3, 4112                # 6c: 010106b7
	addi	a4, a4, -241            # 70: f0f70713
	and	a2, a2, a4              # 74: 00e67633
	addi	a3, a3, 257             # 78: 10168693
	mul	a2, a2, a3              # 7c: 02d60633
	srliw	a3, a2, 24              # 80: 0186569b
	jal	zero, .Ll64a_8c         # 84: 0080006f
.Ll64a_88:
	addi	a3, zero, 32            # 88: 02000693
.Ll64a_8c:
.Lpcrel_8c:
	auipc	a2, %pcrel_hi(_RNvNtNtCsd0YoKMYK9Q6_6relibc6header6stdlib11L64A_BUFFER)# 8c: 00000617
	addi	a2, a2, %pcrel_lo(.Lpcrel_8c)# 90: 00060613
	sb	zero, 4(a2)             # 94: 00060223
	sb	zero, 5(a2)             # 98: 000602a3
	sb	zero, 6(a2)             # 9c: 00060323
	sb	zero, 0(a2)             # a0: 00060023
	sb	zero, 1(a2)             # a4: 000600a3
	sb	zero, 2(a2)             # a8: 00060123
	sb	zero, 3(a2)             # ac: 000601a3
	beq	a1, zero, .Ll64a_11c    # b0: 06058663
	addi	a1, zero, 0             # b4: 00000593
	addi	a4, a3, 4               # b8: 00468713
	addi	a5, zero, 171           # bc: 0ab00793
	addi	a3, zero, 38            # c0: 02600693
	andi	a4, a4, 255             # c4: 0ff77713
	mul	a4, a4, a5              # c8: 02f70733
	srli	a4, a4, 10              # cc: 00a75713
	sub	a4, a2, a4              # d0: 40e60733
	addi	a4, a4, 6               # d4: 00670713
	addi	a5, zero, 12            # d8: 00c00793
	jal	zero, .Ll64a_f4         # dc: 0180006f
.Ll64a_e0:
	add	a6, a7, a6              # e0: 01088833
	sb	a6, 0(a2)               # e4: 01060023
	addi	a2, a2, 1               # e8: 00160613
	addi	a1, a1, 6               # ec: 00658593
	beq	a2, a4, .Ll64a_11c      # f0: 02e60663
.Ll64a_f4:
	#: inv [i, k] a0: int(x), a1: int(6*i), a2: int(@_RNvNtNtCsd0YoKMYK9Q6_6relibc6header6stdlib11L64A_BUFFER+i), a4: int(@_RNvNtNtCsd0YoKMYK9Q6_6relibc6header6stdlib11L64A_BUFFER+k), a3: int(38), a5: int(12) where 0 <= i, i < k, 1 <= k <= 6 decreases k-i
	sraw	a6, a0, a1              # f4: 40b5583b
	andi	a6, a6, 63              # f8: 03f87813
	bltu	a6, a3, .Ll64a_10c      # fc: 00d86863
	addi	a7, zero, 59            # 100: 03b00893
	bgeu	a6, a5, .Ll64a_e0       # 104: fcf87ee3
	jal	zero, .Ll64a_114        # 108: 00c0006f
.Ll64a_10c:
	addi	a7, zero, 53            # 10c: 03500893
	bgeu	a6, a5, .Ll64a_e0       # 110: fcf878e3
.Ll64a_114:
	addi	a7, zero, 46            # 114: 02e00893
	jal	zero, .Ll64a_e0         # 118: fc9ff06f
.Ll64a_11c:
.Lpcrel_11c:
	auipc	a0, %pcrel_hi(_RNvNtNtCsd0YoKMYK9Q6_6relibc6header6stdlib11L64A_BUFFER)# 11c: 00000517
	addi	a0, a0, %pcrel_lo(.Lpcrel_11c)# 120: 00050513
	jalr	zero, 0(ra)             # 124: 00008067
	.size l64a, .-l64a

	.section .bss._RNvNtNtCsd0YoKMYK9Q6_6relibc6header6stdlib11L64A_BUFFER,"aw",@nobits
_RNvNtNtCsd0YoKMYK9Q6_6relibc6header6stdlib11L64A_BUFFER:
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
	.zero	1
