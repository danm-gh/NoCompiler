/* Table-driven checksums and decoders. */
#define NC(text) __attribute__((annotate("nocompiler." text)))

static const unsigned char hex_value[256] = {
    ['0'] = 1, ['1'] = 2, ['2'] = 3, ['3'] = 4, ['4'] = 5, ['5'] = 6, ['6'] = 7, ['7'] = 8,
    ['8'] = 9, ['9'] = 10, ['a'] = 11, ['b'] = 12, ['c'] = 13, ['d'] = 14, ['e'] = 15, ['f'] = 16,
};

NC("borrow p n ro")
unsigned long adler32(const unsigned char *p, unsigned long n) {
    unsigned long a = 1, b = 0;
    for (unsigned long i = 0; i < n; ++i) {
        a = (a + p[i]) % 65521;
        b = (b + a) % 65521;
    }
    return (b << 16) | a;
}

NC("borrow p n ro")
long parse_hex(const unsigned char *p, unsigned long n) {
    unsigned long v = 0;
    if (n > 15) return -1;
    for (unsigned long i = 0; i < n; ++i) {
        unsigned char d = hex_value[p[i]];
        if (!d) return -1;
        v = v * 16 + (d - 1);
    }
    return (long)v;
}

NC("borrow p n ro")
long parse_decimal(const unsigned char *p, unsigned long n) {
    unsigned long v = 0;
    if (n > 18) return -1;
    for (unsigned long i = 0; i < n; ++i) {
        unsigned char c = p[i];
        if (c < '0' || c > '9') return -1;
        v = v * 10 + (c - '0');
    }
    return (long)v;
}

NC("borrow out 16 rw")
void to_hex(unsigned char *out, unsigned long v) {
    static const char digits[16] = "0123456789abcdef";
    for (unsigned long i = 0; i < 16; ++i) out[15 - i] = (unsigned char)digits[(v >> (4 * i)) & 15];
}

NC("borrow p n ro")
unsigned long fnv1a(const unsigned char *p, unsigned long n) {
    unsigned long h = 14695981039346656037ul;
    for (unsigned long i = 0; i < n; ++i) h = (h ^ p[i]) * 1099511628211ul;
    return h;
}
