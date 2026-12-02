# A-12 negative: a system call outside the Linux model (mmap, 222): no step, so no result.
#! expect sys_mmap: reject syscall
#: fn sys_mmap []
#:   out    x0: int
#:   stack  0
	.text
	.globl	sys_mmap
	.p2align	2
	.type	sys_mmap,@function
sys_mmap:
	mov	w8, #222
	svc	#0
	ret
	.size	sys_mmap, .-sys_mmap
