# A-12 negative: sys_read of o2_syscall into a read-only buffer (read writes its buffer).
#! expect sys_read: reject mem-bounds
#: fn sys_read [fd, b, n]
#:   in     x0: int(fd), x1: int(b), x2: int(n)
#:   borrow b ↦ bytes[n] ro
#:   where  0 ≤ n < 2^64
#:   out    x0: int
#:   stack  0
	.text
	.globl	sys_read
	.p2align	2
	.type	sys_read,@function
sys_read:
	mov	w8, #63
	svc	#0
	ret
	.size	sys_read, .-sys_read
