# M6 3c: the whole field at 8 is stored with a value of its type (n): the capability stays valid.
#! expect field_store_whole: accept
#! target aarch64
	.text
#: fn field_store_whole [ρ, β, n, v]
#:   in     x0: int(ρ), x1: int(n), x2: int(v)
#:   borrow ρ ↦ bytes[24] rw {0: int(β), 8: int(n)}
#:   where  8 ∣ ρ
#:   stack  0
	.globl	field_store_whole
	.type	field_store_whole,@function
field_store_whole:
	str	x1, [x0, #8]
	ret
.Lfield_store_whole_end:
	.size	field_store_whole, .Lfield_store_whole_end-field_store_whole
