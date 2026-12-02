# musl 1.2.5 mallocng malloc/free on AArch64: contracts only.
# The bodies compile with the trial flags (no A-extension problem as on RISC-V), but they use the
# exclusive pairs ldaxr/stlxr (arch/aarch64/atomic_arch.h) and svc for mmap/munmap/madvise, which
# are outside the AArch64 profile. So in the ledger they are "external": the contract is part of
# the environment model, as on RISC-V. The contracts are RISC-V's, with x registers.
#! target aarch64
#! expect malloc: external
#! expect free: external
#: extern fn malloc [n]
#:   in     x0: int(n)
#:   borrow Heap
#:   where  0 <= n < 2^64
#:   out    x0: int(p)
#:   give   p != 0 => p |-> bytes[n] rw heap
#:   where  0 <= p < 2^64, 16 | p
#: extern fn free [p, n]
#:   in     x0: int(p)
#:   take   p |-> bytes[n] rw heap
#:   borrow Heap
# Not expressible in v0 with these contracts: free(NULL) (allowed in C) needs a take that is
# conditional on p != 0; v0 has conditional give only.
	.text
