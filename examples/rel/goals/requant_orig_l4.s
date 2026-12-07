# person-orig.elf 0x8dbf4..0x8dc80 (tflite::micro::MultiplyByQuantizedMultiplier) as `proof export` disassembles it,
# with the fast candidate's signature (ranges); linked at 0x8dbf4 its words are the ELF's.
#: fn rq [x, m, s]
#:   in     a0: int(x), a1: int(m), a2: int(s)
#:   where  -2^31 <= x < 2^31, -2^31 <= m < 2^31, -31 <= s <= 31
#:   out    a0: int
#:   stack  0
	.text
	.globl	rq
	.p2align	2
rq:
	max a3, a2, zero
	sllw a0, a0, a3
	lui a3, 524288
	xor a4, a0, a3
	xor a5, a1, a3
	or a4, a5, a4
	bne a4, zero, .Lt8dc20
	addiw a0, a3, -1
	bge zero, a2, .Lt8dc4c
.Lt8dc18:
	addi a1, zero, 0
	jal zero, .Lt8dc50
.Lt8dc20:
	mul a0, a0, a1
	lui a1, 262144
	bge a0, zero, .Lt8dc34
	lui a1, 786432
	addiw a1, a1, 1
.Lt8dc34:
	add a0, a1, a0
	srai a1, a0, 63
	srli a1, a1, 33
	add a0, a0, a1
	srai a0, a0, 31
	blt zero, a2, .Lt8dc18
.Lt8dc4c:
	sub a1, zero, a2
.Lt8dc50:
	addi a2, zero, -1
	sll a2, a2, a1
	xori a3, a2, -1
	andn a2, a0, a2
	addiw a2, a2, 0
	sraiw a3, a3, 1
	srliw a4, a0, 31
	add a3, a4, a3
	sraw a0, a0, a1
	slt a1, a3, a2
	addw a0, a0, a1
	jalr zero, 0(ra)
