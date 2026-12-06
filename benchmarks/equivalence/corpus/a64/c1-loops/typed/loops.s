// C1 loop transformations (AArch64). NAME_l original, NAME_r transformed, NAME_bad wrong.
	.text
	.p2align 2

#: fn sum_l [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  n ≤ 64, ρ + 8n < 2^64
#:   out    x0: int
#:   stack  0
	.globl sum_l
sum_l:
	mov	x2, #0
	mov	x3, #0
#: inv [k] x3: int(k), x2: int where 0 ≤ k ≤ n decreases n − k
.Lsum_l_1:	cmp	x3, x1
	b.hs	.Lsum_l_2
	ldr	x9, [x0, x3, lsl #3]
	add	x2, x2, x9
	add	x3, x3, #1
	b	.Lsum_l_1
.Lsum_l_2:	mov	x0, x2
	ret

#: fn rotate_r [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  n ≤ 64, ρ + 8n < 2^64
#:   out    x0: int
#:   stack  0
	.globl rotate_r
rotate_r:
	mov	x2, #0
	cbz	x1, .Lrotate_r_2
	mov	x3, #0
#: inv [k] x3: int(k), x2: int where 0 ≤ k < n decreases n − k
.Lrotate_r_1:	ldr	x9, [x0, x3, lsl #3]
	add	x2, x2, x9
	add	x3, x3, #1
	cmp	x3, x1
	b.lo	.Lrotate_r_1
.Lrotate_r_2:	mov	x0, x2
	ret

	.globl endptr_r
endptr_r:
	add	x1, x0, x1, lsl #3
	mov	x2, #0
	cmp	x0, x1
	b.hs	.Lendptr_r_2
.Lendptr_r_1:	ldr	x9, [x0], #8
	add	x2, x2, x9
	cmp	x0, x1
	b.lo	.Lendptr_r_1
.Lendptr_r_2:	mov	x0, x2
	ret

	.globl bound_bad
bound_bad:
	mov	x2, #0
	mov	x3, #0
.Lbound_bad_1:	cmp	x1, x3
	b.lo	.Lbound_bad_2
	ldr	x9, [x0, x3, lsl #3]
	add	x2, x2, x9
	add	x3, x3, #1
	b	.Lbound_bad_1
.Lbound_bad_2:	mov	x0, x2
	ret

	.globl unroll2_r
unroll2_r:
	mov	x2, #0
	lsr	x1, x1, #1
	cbz	x1, .Lunroll2_r_2
.Lunroll2_r_1:	ldp	x9, x10, [x0], #16
	add	x2, x2, x9
	add	x2, x2, x10
	subs	x1, x1, #1
	b.ne	.Lunroll2_r_1
.Lunroll2_r_2:	mov	x0, x2
	ret

#: fn unroll4_r [ρ, n]
#:   in     x0: int(ρ), x1: int(n)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  n ≤ 64, ρ + 8n < 2^64
#:   out    x0: int
#:   stack  0
	.globl unroll4_r
unroll4_r:
	mov	x2, #0
	lsr	x3, x1, #2
	and	x1, x1, #3
	cbz	x3, .Lunroll4_r_2
#: inv [j, r] x3: int(j), x1: int(r), x0: int(ρ + 8n − 8r − 32j), x2: int where 1 ≤ j, 0 ≤ r ≤ 3, 32j + 8r ≤ 8n decreases j
.Lunroll4_r_1:	ldp	x9, x10, [x0]
	ldp	x11, x12, [x0, #16]
	add	x9, x9, x10
	add	x11, x11, x12
	add	x2, x2, x9
	add	x2, x2, x11
	add	x0, x0, #32
	subs	x3, x3, #1
	b.ne	.Lunroll4_r_1
#: join [r] x0: int(ρ + 8n − 8r), x1: int(r), x2: int where 0 ≤ r ≤ 3, r ≤ n
.Lunroll4_r_2:	cbz	x1, .Lunroll4_r_4
#: inv [r] x0: int(ρ + 8n − 8r), x1: int(r), x2: int where 1 ≤ r ≤ n decreases r
.Lunroll4_r_3:	ldr	x9, [x0], #8
	add	x2, x2, x9
	subs	x1, x1, #1
	b.ne	.Lunroll4_r_3
.Lunroll4_r_4:	mov	x0, x2
	ret

#: fn licm_l [ρ, n, c]
#:   in     x0: int(ρ), x1: int(n), x2: int(c)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  n ≤ 64, ρ + 8n < 2^64
#:   out    x0: int
#:   stack  0
	.globl licm_l
licm_l:
	mov	x3, #0
	cbz	x1, .Llicm_l_2
#: inv [k] x0: int(ρ + 8n − 8k), x1: int(k), x3: int where 1 ≤ k ≤ n decreases k
.Llicm_l_1:	ldr	x9, [x0], #8
	mul	x10, x2, x2
	add	x10, x10, #1
	madd	x3, x9, x10, x3
	subs	x1, x1, #1
	b.ne	.Llicm_l_1
.Llicm_l_2:	mov	x0, x3
	ret
#: fn licm_r [ρ, n, c]
#:   in     x0: int(ρ), x1: int(n), x2: int(c)
#:   borrow ρ ↦ bytes[8n] ro
#:   where  n ≤ 64, ρ + 8n < 2^64
#:   out    x0: int
#:   stack  0
	.globl licm_r
licm_r:
	mov	x3, #0
	madd	x10, x2, x2, xzr
	add	x10, x10, #1
	cbz	x1, .Llicm_r_2
#: inv [k] x0: int(ρ + 8n − 8k), x1: int(k), x3: int where 1 ≤ k ≤ n decreases k
.Llicm_r_1:	ldr	x9, [x0], #8
	madd	x3, x9, x10, x3
	subs	x1, x1, #1
	b.ne	.Llicm_r_1
.Llicm_r_2:	mov	x0, x3
	ret

#: fn ivsr_l [n, m]
#:   in     x0: u64(n), x1: int(m)
#:   where  n ≤ 64
#:   out    x0: int
#:   stack  0
	.globl ivsr_l
ivsr_l:
	mov	x2, #0
	mov	x3, #0
	cbz	x0, .Livsr_l_2
#: inv [k] x3: int(k), x2: int where 0 ≤ k < n decreases n − k
.Livsr_l_1:	madd	x2, x3, x1, x2
	add	x3, x3, #1
	cmp	x3, x0
	b.ne	.Livsr_l_1
.Livsr_l_2:	mov	x0, x2
	ret
#: fn ivsr_r [n, m]
#:   in     x0: u64(n), x1: int(m)
#:   where  n ≤ 64
#:   out    x0: int
#:   stack  0
	.globl ivsr_r
ivsr_r:
	mov	x2, #0
	mov	x9, #0
	cbz	x0, .Livsr_r_2
#: inv [k] x0: int(k), x2: int, x9: int where 1 ≤ k ≤ n decreases k
.Livsr_r_1:	add	x2, x2, x9
	add	x9, x9, x1
	subs	x0, x0, #1
	b.ne	.Livsr_r_1
.Livsr_r_2:	mov	x0, x2
	ret

#: fn gauss_l [n]
#:   in     x0: u64(n)
#:   where  n ≤ 200
#:   out    x0: int
#:   stack  0
	.globl gauss_l
gauss_l:
	mov	x1, #0
	mov	x2, #0
	cbz	x0, .Lgauss_l_2
#: inv [k] x2: int(k), x1: int where 0 ≤ k < n decreases n − k
.Lgauss_l_1:	add	x1, x1, x2
	add	x2, x2, #1
	cmp	x2, x0
	b.ne	.Lgauss_l_1
.Lgauss_l_2:	mov	x0, x1
	ret
#: fn gauss_r [n]
#:   in     x0: u64(n)
#:   where  n ≤ 200
#:   out    x0: int
#:   stack  0
	.globl gauss_r
gauss_r:
	sub	x1, x0, #1
	tbnz	x0, #0, .Lgauss_r_1
	lsr	x0, x0, #1
	mul	x0, x0, x1
	ret
.Lgauss_r_1:	lsr	x1, x1, #1
	mul	x0, x0, x1
	ret

#: fn fuse_l [ρ, σ, n]
#:   in     x0: int(ρ), x1: int(σ), x2: int(n)
#:   borrow ρ ↦ bytes[8n] ro, σ ↦ bytes[8n] ro
#:   where  n ≤ 64, ρ + 8n < 2^64, σ + 8n < 2^64, ρ + 8n ≤ σ ∨ σ + 8n ≤ ρ
#:   out    x0: int
#:   stack  0
	.globl fuse_l
fuse_l:
	mov	x3, #0
	mov	x10, x2
	mov	x11, x0
	cbz	x10, .Lfuse_l_2
#: inv [k] x11: int(ρ + 8n − 8k), x10: int(k), x3: int where 1 ≤ k ≤ n decreases k
.Lfuse_l_1:	ldr	x9, [x11], #8
	add	x3, x3, x9
	subs	x10, x10, #1
	b.ne	.Lfuse_l_1
.Lfuse_l_2:	mov	x4, #0
	mov	x10, x2
	cbz	x10, .Lfuse_l_4
#: inv [k] x1: int(σ + 8n − 8k), x10: int(k), x4: int where 1 ≤ k ≤ n decreases k
.Lfuse_l_3:	ldr	x9, [x1], #8
	add	x4, x4, x9
	subs	x10, x10, #1
	b.ne	.Lfuse_l_3
.Lfuse_l_4:	eor	x0, x3, x4
	ret
#: fn fuse_r [ρ, σ, n]
#:   in     x0: int(ρ), x1: int(σ), x2: int(n)
#:   borrow ρ ↦ bytes[8n] ro, σ ↦ bytes[8n] ro
#:   where  n ≤ 64, ρ + 8n < 2^64, σ + 8n < 2^64, ρ + 8n ≤ σ ∨ σ + 8n ≤ ρ
#:   out    x0: int
#:   stack  0
	.globl fuse_r
fuse_r:
	mov	x3, #0
	mov	x4, #0
	cbz	x2, .Lfuse_r_2
#: inv [k] x0: int(ρ + 8n − 8k), x1: int(σ + 8n − 8k), x2: int(k), x3: int, x4: int where 1 ≤ k ≤ n decreases k
.Lfuse_r_1:	ldr	x9, [x0], #8
	ldr	x10, [x1], #8
	add	x3, x3, x9
	add	x4, x4, x10
	subs	x2, x2, #1
	b.ne	.Lfuse_r_1
.Lfuse_r_2:	eor	x0, x3, x4
	ret
#: fn fuse_bad [ρ, σ, n]
#:   in     x0: int(ρ), x1: int(σ), x2: int(n)
#:   borrow ρ ↦ bytes[8n] ro, σ ↦ bytes[8n] ro
#:   where  n ≤ 64, ρ + 8n < 2^64, σ + 8n < 2^64, ρ + 8n ≤ σ ∨ σ + 8n ≤ ρ
#:   out    x0: int
#:   stack  0
	.globl fuse_bad
fuse_bad:
	mov	x3, #0
	mov	x4, #0
	cbz	x2, .Lfuse_bad_2
#: inv [k] x0: int(ρ + 8n − 8k), x1: int(σ + 8n − 8k), x2: int(k), x3: int, x4: int where 1 ≤ k ≤ n decreases k
.Lfuse_bad_1:	ldr	x9, [x0], #8
	ldr	x10, [x1], #8
	add	x3, x3, x9
	add	x4, x4, x10
	subs	x2, x2, #1
	b.ne	.Lfuse_bad_1
.Lfuse_bad_2:	add	x0, x3, x4
	ret
