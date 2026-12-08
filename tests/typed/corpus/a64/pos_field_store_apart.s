# M6 3c: a store at 16 misses both fields (0..8, 8..16): the capability stays valid.
#! expect field_store_apart: accept
#! target aarch64
	.text
#: fn field_store_apart [ρ, β, n, v]
#:   in     x0: int(ρ), x1: int(n), x2: int(v)
#:   borrow ρ ↦ bytes[24] rw {0: int(β), 8: int(n)}
#:   where  8 ∣ ρ
#:   stack  0
	.globl	field_store_apart
	.type	field_store_apart,@function
field_store_apart:
	str	x2, [x0, #16]
	ret
.Lfield_store_apart_end:
	.size	field_store_apart, .Lfield_store_apart_end-field_store_apart
