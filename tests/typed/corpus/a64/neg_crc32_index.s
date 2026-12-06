# A CRC32 result used as an index into a 256-byte table: the result is an unknown word, so the
# load may be past the table (the checker must not assume crc32b's result is a byte).
#! expect crcidx: reject mem-bounds
	.text
	.arch	armv8-a+crc
#: fn crcidx [ρ]
#:   in     x0: int, x1: int, x2: int(ρ)
#:   borrow ρ ↦ bytes[256] ro
#:   out    x0: int
#:   stack  0
crcidx:
	crc32b	w8, w0, w1
	ldrb	w0, [x2, x8]
	ret
