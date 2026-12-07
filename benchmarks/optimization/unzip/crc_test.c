/* Differential test: the compiled Info-ZIP crc32 (renamed crc32_c) against a replacement
   crc32 (assembly), on all lengths 0..4100 at buffer offsets 0..15, with 64-bit crc
   arguments whose upper half is set, plus buf == NULL. Built and run by crc_test.sh.
   Then the same on lengths 0..600 after corrupting the table get_crc_table() returns: one
   entry's low word (changes the C's result) and another's high word only (does not, the C
   keeps the CRC in 32 bits). A rewrite that checks the table (asm/crc32_x_checked.s, its flag
   crc32_tab_ok reset here so that it checks again) must still agree: a mismatch there fails.
   For a rewrite without the check the mismatches are only reported (expected: some). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long ulg;
ulg crc32_c(ulg crc, const unsigned char *buf, size_t len);
ulg crc32(ulg crc, const unsigned char *buf, size_t len);
const ulg *get_crc_table(void);
extern ulg crc32_tab_ok __attribute__((weak));

static unsigned long long rng = 88172645463325252ull;
static ulg next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(void) {
  static unsigned char buf[4100 + 16];
  long n = 0, bad = 0;
  for (size_t i = 0; i < sizeof buf; i++) buf[i] = (unsigned char)next();
  if (crc32(next(), NULL, 5) != crc32_c(next(), NULL, 5)) bad++;
  for (size_t len = 0; len <= 4100; len++)
    for (size_t off = 0; off < 16; off++) {
      ulg c = (len & 1) ? next() : (next() & 0xffffffffu);
      ulg a = crc32_c(c, buf + off, len), b = crc32(c, buf + off, len);
      n++;
      if (a != b) { if (bad++ < 5) printf("len %zu off %zu crc %lx: %lx vs %lx\n", len, off, c, a, b); }
    }
  printf("%ld cases, %ld mismatches\n", n, bad);
  ulg *tab = (ulg *)get_crc_table();
  tab[0x5a] ^= 0x10;
  tab[3] ^= 1ul << 40;
  if (&crc32_tab_ok) crc32_tab_ok = 0;
  long n2 = 0, bad2 = 0;
  for (size_t len = 0; len <= 600; len++)
    for (size_t off = 0; off < 16; off++) {
      ulg c = next() & 0xffffffffu;
      n2++;
      if (crc32_c(c, buf + off, len) != crc32(c, buf + off, len)) bad2++;
    }
  printf("corrupted table: %ld cases, %ld mismatches (%s)\n", n2, bad2,
         &crc32_tab_ok ? "checked rewrite: must be 0" : "unchecked rewrite: expected > 0");
  return bad != 0 || (&crc32_tab_ok && bad2 != 0);
}
