// Floating-point kernels for the AArch64 equivalence tests (crates/nocompiler-rel/tests/a64.sh):
// the floating-point operations are the same at both levels (-ffp-contract=off), the integer
// code around them (addresses, stack slots) differs. Results go to memory: the observation
// does not include the vector registers (d0).
void axpy3(double *o, const double *a, long i, double k) { *o = a[i + 1] * k + a[2 * i]; }
void sel(double *o, const double *a, long i, long j) { double x = a[i], y = a[j]; *o = x < y ? y - x : x + x; }
void dbl(double *o, const double *a, long i) { *o = a[i] + a[i]; }
void twice(double *o, const double *a, long i) { *o = a[i] * 2.0; }
void fromint(double *o, long n, const double *a) { *o = (double)(n * 4 + 1) / a[n]; }
long toint(const double *a, long i) { return (long)(a[i] * a[i + 1]) + i; }
