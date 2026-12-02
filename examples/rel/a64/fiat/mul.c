/* Small 128-bit products (fiat-style carry chains): mul/umulh/adds/adc. */
typedef unsigned long u64; typedef unsigned __int128 u128;
/* two-limb schoolbook product's low 128 bits, carry chains as fiat writes them */
void mul2(u64 out[2], const u64 a[2], const u64 b[2]) {
  u128 x0 = (u128)a[0] * b[0];
  u128 x1 = (u128)a[0] * b[1] + (u128)a[1] * b[0] + (x0 >> 64);
  out[0] = (u64)x0; out[1] = (u64)x1;
}
u64 mulhi(u64 a, u64 b) { return (u64)(((u128)a * b) >> 64); }
u64 madd3(u64 a, u64 b, u64 c) { u128 x = (u128)a * b + c; return (u64)(x >> 64) ^ (u64)x; }
