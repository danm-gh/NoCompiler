/* Corpus kernels (benchmarks/equivalence): small leaf functions with loops, branches, memory,
   bit operations and tables. Each one's precondition is stated in the manifests that use it.
   Freestanding: no calls, no globals other than the read-only table. */
typedef unsigned long u64; typedef long i64; typedef unsigned int u32; typedef int i32;
typedef unsigned char u8; typedef unsigned short u16; typedef signed char i8; typedef short i16;

/* sum of n words; n <= 64 */
u64 k_sum(const u64 *p, u64 n) { u64 s = 0; for (u64 i = 0; i < n; i++) s += p[i]; return s; }
/* dot product of n words */
u64 k_dot(const u64 *a, const u64 *b, u64 n) { u64 s = 0; for (u64 i = 0; i < n; i++) s += a[i] * b[i]; return s; }
/* fill n words with v */
void k_fill(u64 *p, u64 n, u64 v) { for (u64 i = 0; i < n; i++) p[i] = v; }
/* copy n words, buffers disjoint */
void k_copy(u64 *restrict d, const u64 *restrict s, u64 n) { for (u64 i = 0; i < n; i++) d[i] = s[i]; }
/* length of a byte string bounded by n (no terminator needed) */
u64 k_strnlen(const u8 *s, u64 n) { u64 i = 0; while (i < n && s[i]) i++; return i; }
/* clamp to [lo, hi], lo <= hi */
i64 k_clamp(i64 x, i64 lo, i64 hi) { return x < lo ? lo : x > hi ? hi : x; }
/* |a - b| */
u64 k_absdiff(i64 a, i64 b) { return a > b ? (u64)a - (u64)b : (u64)b - (u64)a; }
/* population count by a loop */
u64 k_popcount(u64 x) { u64 c = 0; while (x) { x &= x - 1; c++; } return c; }
/* maximum of n >= 1 signed words */
i64 k_maxv(const i64 *p, u64 n) { i64 m = p[0]; for (u64 i = 1; i < n; i++) if (p[i] > m) m = p[i]; return m; }
/* sum of n signed bytes */
i64 k_bytesum(const i8 *p, u64 n) { i64 s = 0; for (u64 i = 0; i < n; i++) s += p[i]; return s; }
/* y[i] += a * x[i] on 32-bit ints (wrapping in unsigned arithmetic) */
void k_axpy32(u32 *restrict y, const u32 *restrict x, u32 a, u64 n) { for (u64 i = 0; i < n; i++) y[i] += a * x[i]; }
/* compare n bytes: -1, 0 or 1 */
i32 k_memcmp(const u8 *a, const u8 *b, u64 n) { for (u64 i = 0; i < n; i++) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1; return 0; }
/* CRC-32 (IEEE, reflected) of n bytes, bitwise */
u32 k_crc32(const u8 *p, u64 n) { u32 c = 0xFFFFFFFFu; for (u64 i = 0; i < n; i++) { c ^= p[i]; for (int k = 0; k < 8; k++) c = (c >> 1) ^ (0xEDB88320u & -(c & 1)); } return ~c; }
/* table lookup: sum of squares of nibbles through a constant table */
static const u8 sq[16] = {0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225};
u64 k_nibsq(u64 x) { u64 s = 0; for (int i = 0; i < 16; i++) s += sq[(x >> (4 * i)) & 15]; return s; }
/* saturating 32-bit signed add */
i32 k_satadd(i32 a, i32 b) { i64 s = (i64)a + b; return s > 0x7fffffff ? 0x7fffffff : s < -0x80000000L ? (i32)-0x80000000L : (i32)s; }
/* high word of the unsigned 128-bit product */
u64 k_mulhi(u64 a, u64 b) { return (u64)(((unsigned __int128)a * b) >> 64); }
