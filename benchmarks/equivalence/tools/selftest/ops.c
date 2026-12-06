/* Reference-emulator self test: each function is run on the emulator (RV64 interpreter or
   unicorn AArch64) and natively (host build), on random inputs. */
typedef unsigned long u64; typedef long i64; typedef unsigned int u32; typedef int i32;
u64 t_add(u64 a, u64 b) { return a + b * 3 - (a >> 7); }
u64 t_mul(u64 a, u64 b) { return a * b; }
u64 t_mulhu(u64 a, u64 b) { return (u64)(((unsigned __int128)a * b) >> 64); }
i64 t_mulh(i64 a, i64 b) { return (i64)(((__int128)a * b) >> 64); }
i64 t_mulhsu(i64 a, u64 b) { return (i64)(((__int128)a * (unsigned __int128)b) >> 64); }
u64 t_div(u64 a, u64 b) { return b ? a / b : 7; }
i64 t_sdiv(i64 a, i64 b) { return (b && !(a == (i64)(1UL << 63) && b == -1)) ? a / b + a % b : 9; }
i32 t_divw(i32 a, i32 b) { return (b && !(a == (i32)(1U << 31) && b == -1)) ? a / b - a % b : 3; }
u32 t_divuw(u32 a, u32 b) { return b ? a / b + a % b : 5; }
u64 t_clz(u64 a) { return a ? __builtin_clzl(a) : 64; }
u64 t_ctz(u64 a) { return a ? __builtin_ctzl(a) : 64; }
u64 t_pop(u64 a) { return __builtin_popcountl(a) + __builtin_popcount((u32)a); }
u64 t_clzw(u32 a) { return a ? __builtin_clz(a) : 32; }
i64 t_min(i64 a, i64 b) { return (a < b ? a : b) * 3 + (a > b ? a : b); }
u64 t_minu(u64 a, u64 b) { return (a < b ? a : b) ^ (a > b ? a : b) << 1; }
u64 t_rot(u64 a, u64 b) { return (a << (b & 63)) | (a >> (-b & 63)); }
u64 t_roti(u64 a) { return (a >> 13) | (a << 51); }
u32 t_rotw(u32 a, u32 b) { return (a << (b & 31)) | (a >> (-b & 31)); }
u64 t_bswap(u64 a) { return __builtin_bswap64(a) + __builtin_bswap32((u32)a); }
i64 t_sext(i64 a) { return (signed char)a + (short)(a >> 8) + (unsigned short)(a >> 3); }
u64 t_shadd(u64 a, u64 b) { return a * 2 + b + (b << 3) + a * 4; }
u64 t_uw(u64 a, u64 b) { return (u64)(u32)a + b + ((u64)(u32)b << 3); }
u64 t_andn(u64 a, u64 b) { return (a & ~b) ^ (a | ~(b >> 2)) ^ ~(a ^ b << 1); }
i32 t_w(i32 a, i32 b) { return (i32)((u32)a * (u32)b + (u32)a - ((u32)b << 3)) >> 2; }
u32 t_srlw(u32 a, u32 b) { return (a >> (b & 31)) + (u32)((i32)a >> 5); }
i64 t_cmp(i64 a, i64 b) { return (a < b) + 2 * ((u64)a < (u64)b) + 4 * (a == 17) + 8 * (b < 3); }
u64 t_ld(u64 *p, u64 i) { u64 x = p[i & 7]; ((unsigned char*)p)[3] = (unsigned char)x; return x + ((signed char*)p)[5] + ((unsigned short*)p)[3] + ((i32*)p)[1]; }
u64 t_loop(u64 a, u64 n) { u64 s = 0; for (u64 i = 0; i < (n & 31); i++) s = s * 31 + (a >> i); return s; }
u64 t_orcb(u64 a) { u64 r = 0; for (int i = 0; i < 8; i++) if ((a >> (8*i)) & 0xff) r |= 0xffUL << (8*i); return r; }
