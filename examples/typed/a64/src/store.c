void fill(long *p, long n, long v){ for(long i=0;i<n;i++) p[i]=v; }
void set(int *p, unsigned n, unsigned i, int v){ if (i<n) p[i]=v; }
void copy(long *d, const long *s, unsigned long n){ for(unsigned long i=0;i<n;i++) d[i]=s[i]; }
