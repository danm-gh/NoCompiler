# System calls (A-12, decisions.md A64-24) under the Linux AArch64 model: musl's syscall wrappers.
# sys_write, sys_read and write_all are clang 15 -O2 --target=aarch64-unknown-elf of the C below
# with musl 1.2.5's arch/aarch64/syscall_arch.h (__syscall3: number in x8, svc 0, result in x0);
# _Exit is musl's src/exit/_Exit.c as the musl trial builds it (exit_group, then exit forever).
# long sys_write(int fd, const void *buf, unsigned long n){ return __syscall3(64, fd, (long)buf, n); }
# long sys_read(int fd, void *buf, unsigned long n){ return __syscall3(63, fd, (long)buf, n); }
# long write_all(int fd, const char *buf, unsigned long n){
#   while (n) { long r = __syscall3(64, fd, (long)buf, n); if (r < 0) return -1; buf += r; n -= r; }
#   return 0; }
#! expect sys_write: accept
#! expect sys_read: accept
#! expect write_all: accept
#! expect _Exit: accept
#: fn sys_write [fd, b, n]
#:   in     x0: int(fd), x1: int(b), x2: int(n)
#:   borrow b ↦ bytes[n] ro
#:   where  0 ≤ n < 2^64
#:   out    x0: int(r)
#:   where  −4095 ≤ r ≤ −1 ∨ (0 ≤ r ≤ n ∧ r ≤ 0x7ffff000 ∧ (n ≥ 1 ⇒ r ≥ 1))
#:   stack  0
#: fn sys_read [fd, b, n]
#:   in     x0: int(fd), x1: int(b), x2: int(n)
#:   borrow b ↦ bytes[n] rw
#:   where  0 ≤ n < 2^64
#:   out    x0: int(r)
#:   where  −4095 ≤ r ≤ −1 ∨ (0 ≤ r ≤ n ∧ r ≤ 0x7ffff000)
#:   stack  0
#: fn write_all [fd, b, n]
#:   in     x0: int(fd), x1: int(b), x2: int(n)
#:   borrow b ↦ bytes[n] ro
#:   where  0 ≤ n < 2^64
#:   out    x0: int
#:   stack  0
#: fn _Exit [c]
#:   in     x0: int(c)
#:   stack  0
	.text
	.globl	sys_write
	.p2align	2
	.type	sys_write,@function
sys_write:
	mov	w8, #64
	sxtw	x0, w0
	svc	#0
	ret
.Lfunc_end0:
	.size	sys_write, .Lfunc_end0-sys_write

	.globl	sys_read
	.p2align	2
	.type	sys_read,@function
sys_read:
	mov	w8, #63
	sxtw	x0, w0
	svc	#0
	ret
.Lfunc_end1:
	.size	sys_read, .Lfunc_end1-sys_read

	.globl	write_all
	.p2align	2
	.type	write_all,@function
write_all:
	sxtw	x9, w0
.LBB2_1:
	#: inv [k] x1: int(b + n − k), x2: int(k) where 0 ≤ k ≤ n decreases k
	cbz	x2, .LBB2_4
	mov	x0, x9
	mov	w8, #64
	svc	#0
	add	x1, x1, x0
	sub	x2, x2, x0
	tbz	x0, #63, .LBB2_1
	mov	x0, #-1
	ret
.LBB2_4:
	mov	x0, xzr
	ret
.Lfunc_end2:
	.size	write_all, .Lfunc_end2-write_all

	.globl _Exit
	.p2align 2
	.type _Exit,@function
_Exit:
	sxtw	x9, w0
	mov	w8, #94
	mov	x0, x9
	svc	#0
.Lo10:
	mov	x0, x9
	mov	w8, #93
	svc	#0
	b	.Lo10
	.size _Exit, .-_Exit
