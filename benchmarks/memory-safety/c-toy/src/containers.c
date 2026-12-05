/* Fixed-capacity containers with a length invariant. */
struct vec { unsigned long len; unsigned long items[16]; };
struct ring { unsigned long head; unsigned long len; unsigned long items[16]; };

int vec_push(struct vec *v, unsigned long x) {
    if (v->len >= 16) return 0;
    v->items[v->len++] = x;
    return 1;
}
unsigned long vec_get(const struct vec *v, unsigned long i) { return i < v->len ? v->items[i] : 0; }
unsigned long vec_last(const struct vec *v) { return v->len ? v->items[v->len - 1] : 0; }
unsigned long vec_sum(const struct vec *v) {
    unsigned long s = 0;
    for (unsigned long i = 0; i < v->len; ++i) s += v->items[i];
    return s;
}

int ring_push(struct ring *r, unsigned long x) {
    if (r->len >= 16 || r->head >= 16) return 0;
    unsigned long tail = r->head + r->len;
    if (tail >= 16) tail -= 16;
    r->items[tail] = x;
    r->len++;
    return 1;
}
unsigned long ring_pop(struct ring *r) {
    if (r->len == 0 || r->head >= 16) return 0;
    unsigned long x = r->items[r->head];
    r->head = r->head + 1 == 16 ? 0 : r->head + 1;
    r->len--;
    return x;
}
