# M6 3c: a byte store at 9 changes part of the word field at 8.
#! expect field_store_part: reject profile
#! target aarch64
	.text
#: fn field_store_part [ρ, β, n, v]
#:   in     x0: int(ρ), x1: int(n), x2: int(v)
#:   borrow ρ ↦ bytes[24] rw {0: int(β), 8: int(n)}
#:   where  8 ∣ ρ
#:   stack  0
	.globl	field_store_part
	.type	field_store_part,@function
field_store_part:
	strb	w1, [x0, #9]
	ret
.Lfield_store_part_end:
	.size	field_store_part, .Lfield_store_part_end-field_store_part
