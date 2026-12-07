# M6 3c: the field at 8 is int(n); storing v (not entailed equal to n) may break it.
#! expect field_store_type: reject profile
#! target aarch64
	.text
#: fn field_store_type [ρ, β, n, v]
#:   in     x0: int(ρ), x1: int(n), x2: int(v)
#:   borrow ρ ↦ bytes[24] rw {0: int(β), 8: int(n)}
#:   where  8 ∣ ρ
#:   stack  0
	.globl	field_store_type
	.type	field_store_type,@function
field_store_type:
	str	x2, [x0, #8]
	ret
.Lfield_store_type_end:
	.size	field_store_type, .Lfield_store_type_end-field_store_type
