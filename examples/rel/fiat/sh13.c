#include <stdint.h>
typedef unsigned __int128 u128;
#define M51 UINT64_C(0x7ffffffffffff)
/* p = x*y with x = a<<6, y = b<<7 (no overflow under the input bounds): hi(p) = (a*b) >> 51,
   lo(p) >> 13 = (a*b) mod 2^51. Columns are sums of five such products, kept as H (upper
   parts, < 2^62) and L (51-bit parts, < 2^54): no 128-bit additions. */
#define P(x, y) do { u128 t = (u128)(x) * (y); H += (uint64_t)(t >> 64); L += (uint64_t)t >> 13; } while (0)
void mul25519(uint64_t out[5], const uint64_t a[5], const uint64_t b[5]) {
  uint64_t a0 = a[0] << 6, a1 = a[1] << 6, a2 = a[2] << 6, a3 = a[3] << 6, a4 = a[4] << 6;
  uint64_t b0 = b[0] << 7, b1 = b[1] << 7, b2 = b[2] << 7, b3 = b[3] << 7, b4 = b[4] << 7;
  uint64_t c1 = b1 * 19, c2 = b2 * 19, c3 = b3 * 19, c4 = b4 * 19;
  uint64_t H, L, H0, L0, H1, L1, H2, L2, H3, L3, H4, L4;
  H = L = 0; P(a0, b0); P(a1, c4); P(a2, c3); P(a3, c2); P(a4, c1); H0 = H; L0 = L;
  H = L = 0; P(a0, b1); P(a1, b0); P(a2, c4); P(a3, c3); P(a4, c2); H1 = H; L1 = L;
  H = L = 0; P(a0, b2); P(a1, b1); P(a2, b0); P(a3, c4); P(a4, c3); H2 = H; L2 = L;
  H = L = 0; P(a0, b3); P(a1, b2); P(a2, b1); P(a3, b0); P(a4, c4); H3 = H; L3 = L;
  H = L = 0; P(a0, b4); P(a1, b3); P(a2, b2); P(a3, b1); P(a4, b0); H4 = H; L4 = L;
  /* Fiat's carry order: 0 -> 1 -> 2 -> 3 -> 4 -> 0 -> 1 -> 2 */
  uint64_t q0 = H0 + (L0 >> 51), r0 = L0 & M51;
  uint64_t t1 = L1 + q0, q1 = H1 + (t1 >> 51), r1 = t1 & M51;
  uint64_t t2 = L2 + q1, q2 = H2 + (t2 >> 51), r2 = t2 & M51;
  uint64_t t3 = L3 + q2, q3 = H3 + (t3 >> 51), r3 = t3 & M51;
  uint64_t t4 = L4 + q3, q4 = H4 + (t4 >> 51), r4 = t4 & M51;
  uint64_t s0 = r0 + q4 * 19, o0 = s0 & M51;
  uint64_t s1 = (s0 >> 51) + r1, o1 = s1 & M51;
  out[0] = o0; out[1] = o1; out[2] = (s1 >> 51) + r2; out[3] = r3; out[4] = r4;
}
