# M6 3c: a 4-byte store at 8 of n is not the whole 8-byte field (its high half stays).
#! expect field_store_half: reject profile
#! target aarch64
	.text
#: fn field_store_half [ρ, β, n, v]
#:   in     x0: int(ρ), x1: int(n), x2: int(v)
#:   borrow ρ ↦ bytes[24] rw {0: int(β), 8: int(n)}
#:   where  8 ∣ ρ
#:   stack  0
	.globl	field_store_half
	.type	field_store_half,@function
field_store_half:
	str	w1, [x0, #8]
	ret
.Lfield_store_half_end:
	.size	field_store_half, .Lfield_store_half_end-field_store_half
