/* Calls into the image: -O0 calls sq and acc with `bl`, -O2 inlines them. */
static long sq(long x) { return x * x; }
static void acc(long *p, long v) { *p += v; }
long sumsq(long a, long b) { return sq(a) + sq(b); }
void addsq(long *p, long a) { acc(p, sq(a)); acc(p, 1); }
