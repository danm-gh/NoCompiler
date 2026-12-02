/* Functions compiled at two optimisation levels for the AArch64 equivalence tests
   (crates/nocompiler-rel/tests/a64.sh). */
long sum(const long *p, long n) { long s = 0; for (long i = 0; i < n; i++) s += p[i]; return s; }
long dot(const long *a, const long *b, long n) { long s = 0; for (long i = 0; i < n; i++) s += a[i] * b[i]; return s; }
void fill(long *p, long n, long v) { for (long i = 0; i < n; i++) p[i] = v; }
long absdiff(long a, long b) { return a > b ? a - b : b - a; }
long clamp(long x, long lo, long hi) { if (x < lo) return lo; if (x > hi) return hi; return x; }
long sel(long c, long a, long b) { return c ? a : b; }
long mul3add(long a, long b) { return 3 * a + b; }
int isum(const int *p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; }
long count_lt(const long *p, unsigned long n, long t) { long c = 0; for (unsigned long i = 0; i < n; i++) c += p[i] < t; return c; }
unsigned bytesum(const unsigned char *p, unsigned long n) { unsigned s = 0; for (unsigned long i = 0; i < n; i++) s += p[i]; return s; }
long maxv(const long *p, long n) { long m = p[0]; for (long i = 1; i < n; i++) if (p[i] > m) m = p[i]; return m; }
void copy(long *d, const long *s, long n) { for (long i = 0; i < n; i++) d[i] = s[i]; }
