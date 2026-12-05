/* Buffer loops over word and byte arrays. */
#define NC(text) __attribute__((annotate("nocompiler." text)))

unsigned long sum_words(const unsigned long *p, unsigned long n) {
    unsigned long s = 0;
    for (unsigned long i = 0; i < n; ++i) s += p[i];
    return s;
}

void fill_words(unsigned long *p, unsigned long n, unsigned long v) {
    for (unsigned long i = 0; i < n; ++i) p[i] = v;
}

void copy_words(unsigned long *restrict d, const unsigned long *restrict s, unsigned long n) {
    for (unsigned long i = 0; i < n; ++i) d[i] = s[i];
}

unsigned long max_word(const unsigned long *p, unsigned long n) {
    unsigned long m = 0;
    for (unsigned long i = 0; i < n; ++i) m = p[i] > m ? p[i] : m;
    return m;
}

NC("borrow p n ro")
long find_byte(const unsigned char *p, unsigned long n, unsigned char c) {
    for (unsigned long i = 0; i < n; ++i)
        if (p[i] == c) return (long)i;
    return -1;
}

NC("borrow p n ro")
long rfind_byte(const unsigned char *p, unsigned long n, unsigned char c) {
    for (unsigned long i = n; i > 0; --i)
        if (p[i - 1] == c) return (long)(i - 1);
    return -1;
}

NC("borrow p n ro")
unsigned long count_zero(const unsigned char *p, unsigned long n) {
    unsigned long z = 0;
    for (unsigned long i = 0; i < n; ++i) z += p[i] == 0;
    return z;
}

NC("borrow p n ro")
unsigned long bounded_strlen(const char *p, unsigned long n) {
    unsigned long i = 0;
    while (i < n && p[i]) ++i;
    return i;
}

NC("borrow p 8*n ro") NC("align p 8")
long binary_search(const unsigned long *p, unsigned long n, unsigned long key) {
    unsigned long lo = 0, hi = n;
    while (lo < hi) {
        unsigned long mid = lo + (hi - lo) / 2;
        if (p[mid] == key) return (long)mid;
        if (p[mid] < key) lo = mid + 1; else hi = mid;
    }
    return -1;
}

/* Rejected: the index is not checked against the length. */
NC("borrow p 8*n ro") NC("align p 8")
unsigned long unchecked_get(const unsigned long *p, unsigned long n, unsigned long i) {
    (void)n;
    return p[i];
}
