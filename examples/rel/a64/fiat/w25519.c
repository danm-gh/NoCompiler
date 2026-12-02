/* Fiat-Crypto curve25519 carry_mul (curve25519_64.h, e.g. ring 0.17 third_party/fiat) as
   mul25519, the function examples/rel/fiat/w25519.O3.s is for RISC-V. */
#include "curve25519_64.h"
void mul25519(uint64_t out[5], const uint64_t a[5], const uint64_t b[5]) { fiat_25519_carry_mul(out, a, b); }
