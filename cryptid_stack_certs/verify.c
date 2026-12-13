/* Exact replay and affine ray certificates. See README.md for the word format. */
#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __int128 Int;
enum { CLOSED = 1, RANKED, TRACE };
enum { STATES = 32, MODULUS = 32, RAYS = 512, WORDS = 262144, CASES = 100000 };

typedef struct { const Int *p; size_t n; } Input;
typedef struct { unsigned dst; Int a, b; } Rule;
typedef struct {
    unsigned zero_dst, d;
    Int zero_n;
    Rule rule[MODULUS];
} State;
typedef struct { Int base, slope; } Line;
typedef struct { unsigned state; Line n, first, second; } Ray;

static int token_start(void) {
    int c;
    do {
        c = getchar();
    } while (isspace(c));
    return c;
}

/* Accumulate negative digits directly so INT128_MIN needs no negation. */
static bool read_int(Int *x) {
    int c = token_start();
    int sign = c == '-' ? -1 : 1;
    if (c == '-' || c == '+') c = getchar();
    if (!isdigit(c)) return false;
    *x = 0;
    do {
        if (__builtin_mul_overflow(*x, 10, x) ||
            __builtin_add_overflow(*x, sign * (c - '0'), x)) return false;
        c = getchar();
    } while (isdigit(c));
    return c == EOF || isspace(c);
}

static const Int *take(Input *w, size_t n) {
    if (w->n < n) return NULL;
    const Int *p = w->p;
    w->p += n;
    w->n -= n;
    return p;
}

static bool affine(Int a, Int n, Int b, Int *out) {
    Int product;
    return !__builtin_mul_overflow(a, n, &product) &&
           !__builtin_add_overflow(product, b, out);
}

static bool machine(Input *w, State *states, unsigned count) {
    for (unsigned q = 1; q <= count; ++q) {
        const Int *p = take(w, 3);
        if (!p || p[0] < 0 || p[0] > count || p[1] < 0 ||
            p[2] < 1 || p[2] > MODULUS) return false;
        State *s = &states[q];
        s->zero_dst = (unsigned)p[0];
        s->zero_n = p[1];
        s->d = (unsigned)p[2];
        for (unsigned r = 0; r < s->d; ++r) {
            p = take(w, 3);
            Int least;
            /* Further positive representatives add a multiple of a*d. */
            if (!p || p[0] < 0 || p[0] > count || p[1] < 0 ||
                !affine(p[1], r ? r : s->d, p[2], &least) ||
                least < 0 || least % s->d != 0) return false;
            s->rule[r] = (Rule){(unsigned)p[0], p[1], p[2]};
        }
    }
    return true;
}

/* A positive slice has input stride d*m, hence output stride a*m.
   Singleton calls use m = 0. All divisions are exact by machine(). */
static bool step(const State *s, Int n, Int m, unsigned *dst, Line *image) {
    if (n == 0) {
        *dst = s->zero_dst;
        *image = (Line){s->zero_n, 0};
        return true;
    }
    const Rule *r = &s->rule[n % s->d];
    Int num;
    if (!affine(r->a, n, r->b, &num) ||
        __builtin_mul_overflow(r->a, m, &image->slope)) return false;
    image->base = num / s->d;
    *dst = r->dst;
    return true;
}

static bool replay(Input w, const State *states, unsigned q, Int n) {
    const Int *len = take(&w, 1);
    if (!len || *len < 1 || w.n % 2 || *len != w.n / 2 ||
        w.p[0] != q || w.p[1] != n) return false;
    for (size_t i = 2; i < w.n; i += 2) {
        Line image;
        if (q == 0 || !step(&states[q], n, 0, &q, &image)) return false;
        n = image.base;
        if (w.p[i] != q || w.p[i+1] != n) return false;
    }
    return q == 0;
}

/* Find the affine parameter k(t) with ray(k(t)) = image(t) for every t. */
static bool contains(Line ray, Line image, Line *k) {
    if (ray.slope == 0) {
        *k = (Line){0, 0};
        return image.base == ray.base && image.slope == 0;
    }
    if (image.base < ray.base) return false;
    Int offset = image.base - ray.base;
    if (offset % ray.slope || image.slope % ray.slope) return false;
    *k = (Line){offset / ray.slope, image.slope / ray.slope};
    return true;
}

static bool compose(Line f, Line k, Line *out) {
    return affine(f.slope, k.base, f.base, &out->base) &&
           !__builtin_mul_overflow(f.slope, k.slope, &out->slope);
}

static bool decreases(const Ray *src, Line k, const Ray *dst, Line j) {
    Line a, b, c, d;
    if (!compose(src->first, k, &a) || !compose(dst->first, j, &b) ||
        !compose(src->second, k, &c) || !compose(dst->second, j, &d)) return false;
    if (a.base < b.base || a.slope < b.slope) return false;
    if (a.base > b.base) return true;
    /* With unequal first slopes the second component matters only at t=0. */
    return c.base > d.base && (a.slope > b.slope || c.slope >= d.slope);
}

static bool obligation(Input *w, const State *s, const Ray *src, Line k,
                       const Ray *rays, unsigned count, bool ranked) {
    const Int *p = take(w, 3);
    Int n;
    Line image, j;
    unsigned q;
    if (!p || !affine(src->n.slope, k.base, src->n.base, &n) ||
        !step(s, n, k.slope ? src->n.slope : 0, &q, &image) ||
        image.base != p[1] || image.slope != p[2]) return false;
    if (!q) return ranked && p[0] == -1;
    if (p[0] < 0 || p[0] >= count) return false;
    const Ray *dst = &rays[p[0]];
    return q == dst->state && contains(dst->n, image, &j) &&
           (!ranked || decreases(src, k, dst, j));
}

static bool symbolic(Input w, const State *states, unsigned states_n,
                     unsigned q, Int n, bool ranked) {
    const Int *len = take(&w, 1);
    if (!len || *len < 1 || *len > RAYS) return false;
    unsigned count = (unsigned)*len;
    Ray rays[RAYS];
    bool covered = false;
    for (unsigned i = 0; i < count; ++i) {
        const Int *p = take(&w, 7);
        if (!p || p[0] < 1 || p[0] > states_n) return false;
        for (unsigned f = 1; f < 7; ++f)
            if (p[f] < 0 || (!ranked && f >= 3 && p[f])) return false;
        if (p[2] == 0 && (p[4] || p[6])) return false;
        rays[i] = (Ray){(unsigned)p[0], {p[1], p[2]}, {p[3], p[4]}, {p[5], p[6]}};
        Line k;
        if (p[0] == q && contains(rays[i].n, (Line){n, 0}, &k)) covered = true;
    }
    if (!covered) return false;
    for (unsigned i = 0; i < count; ++i) {
        const Ray *src = &rays[i];
        const State *s = &states[src->state];
        bool zero = src->n.base == 0;
        if ((zero || !src->n.slope) &&
            !obligation(&w, s, src, (Line){0, 0}, rays, count, ranked)) return false;
        if (!src->n.slope) continue;
        for (unsigned j = 0; j < s->d; ++j) {
            Line k = {zero + j, s->d};
            if (!obligation(&w, s, src, k, rays, count, ranked)) return false;
        }
    }
    return !w.n;
}

static bool verify(Input w, size_t *steps) {
    const Int *p = take(&w, 4);
    State states[STATES + 1];
    if (!p || p[0] < CLOSED || p[0] > TRACE || p[1] < 1 || p[1] > STATES ||
        p[2] < 0 || p[2] > p[1] || p[3] < 0) return false;
    unsigned count = (unsigned)p[1], q = (unsigned)p[2];
    if (!machine(&w, states, count)) return false;
    if (p[0] == TRACE) {
        if (!replay(w, states, q, p[3])) return false;
        *steps = (size_t)w.p[0] - 1;
        return true;
    }
    if (!symbolic(w, states, count, q, p[3], p[0] == RANKED)) return false;
    *steps = (w.n - 1 - 7 * (size_t)w.p[0]) / 3;
    return true;
}

static uint64_t ticks(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) ||
        (uint64_t)t.tv_sec >= UINT64_MAX / 1000000000) exit(EXIT_FAILURE);
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

/* Repeat the largest accepted proof per mode, including machine validation.
   The volatile call target prevents hoisting verification out of the loop. */
static bool benchmark(Input proof, const char *label) {
    bool (*volatile run)(Input, size_t *) = verify;
    uint64_t checks = 0;
    uint64_t start = ticks();
    do {
        size_t steps = 0;
        if (!run(proof, &steps) || !steps) return false;
        checks += steps;
    } while (checks < 30000000);
    uint64_t elapsed = ticks() - start;
    if (!elapsed) return false;
    fprintf(stderr, "%" PRIu64 " %s in %" PRIu64 " ns, %" PRIu64 " %s/s\n",
            checks, label, elapsed, checks * 1000000000 / elapsed, label);
    return true;
}

int main(int argc, char **argv) {
    static Int corpus[TRACE + 1][WORDS];
    Int *words = corpus[0];
    static char verdicts[CASES + 1];
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench"))) {
        fputs("usage: verify [--bench] < corpus\n", stderr);
        return EXIT_FAILURE;
    }
    Int count;
    if (!read_int(&count) || count < 0 || count > CASES) goto malformed;
    unsigned accepted = 0;
    size_t best[TRACE + 1] = {0}, length[TRACE + 1] = {0};
    for (unsigned i = 0; i < count; ++i) {
        Int size;
        if (!read_int(&size) || size < 0 || size > WORDS) goto malformed;
        size_t n = (size_t)size;
        for (size_t j = 0; j < n; ++j)
            if (!read_int(&words[j])) goto malformed;
        size_t steps = 0;
        bool ok = verify((Input){words, n}, &steps);
        verdicts[i] = ok ? '1' : '0';
        accepted += ok;
        if (argc == 2 && ok && steps > best[words[0]]) {
            unsigned mode = (unsigned)words[0];
            memcpy(corpus[mode], words, n * sizeof(Int));
            best[mode] = steps;
            length[mode] = n;
        }
    }
    if (token_start() != EOF || ferror(stdin)) goto malformed;
    const char *labels[] = {"", "closed obligations", "ranked obligations", "transitions"};
    for (unsigned m = CLOSED; m <= TRACE; ++m) {
        if (best[m] && !benchmark((Input){corpus[m], length[m]}, labels[m]))
            return EXIT_FAILURE;
    }
    printf("{\"accepted\":%u,\"rejected\":%u,\"verdicts\":\"%s\"}\n",
           accepted, (unsigned)count - accepted, verdicts);
    return EXIT_SUCCESS;

malformed:
    fputs("invalid case framing or integer out of range\n", stderr);
    return EXIT_FAILURE;
}
