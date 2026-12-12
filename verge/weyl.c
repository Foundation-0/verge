/* Propose a preorder subdivision of a real Fourier symbol. Only a tree
 * accepted by weyl.py's rational replay constitutes a stability proof. */
#include <float.h>
#include <math.h>
#include <stddef.h>
#include <string.h>

#if FLT_RADIX != 2 || DBL_MANT_DIG < 53 || defined(__FAST_MATH__)
#error Require binary double arithmetic without fast math
#endif

enum { DIM = 3, ORDER = 32, WIDTH = 2*ORDER, AREA = WIDTH*WIDTH };

typedef struct {
    int d, n, terms, depth, cap, used, chart;
    const int *shift;
    const double *blocks;
    unsigned char *tree;
    double *sample;
    double t[DIM], h[DIM], value[AREA], derivative[DIM][AREA], work[AREA];
} search;

static int positive(search *s, double delta)
{
    int n = 2*s->n;
    double *a = s->work;
    memcpy(a, s->value, (size_t)(n*n)*sizeof *a);
    for (int i = 0; i < n; ++i) {
        double pivot = a[n*i+i]-delta;
        if (!(pivot > 0) || !isfinite(pivot)) return 0;
        for (int j = i+1; j < n; ++j) {
            double scale = a[n*j+i]/pivot;
            for (int k = i+1; k <= j; ++k)
                a[n*j+k] -= scale*a[n*k+i];
        }
    }
    return 1;
}

/* Rotate i (first coordinate) or +/-1 by twice the arctangent of t.
 * A change of h in t moves the angle by at most 2h radians. */
static void phase(const search *s, const int *r, double *x, double *y)
{
    *x = 1;
    *y = 0;
    for (int j = 0; j < s->d; ++j) {
        double t = s->t[j], a = (1-t*t)/(1+t*t), b = 2*t/(1+t*t);
        if (j == 0) {
            double tmp = a;
            a = -b;
            b = tmp;
        } else if ((s->chart >> (j-1)) & 1) {
            a = -a;
            b = -b;
        }
        if (r[j] < 0) b = -b;
        for (int k = 0; k < (r[j] < 0 ? -r[j] : r[j]); ++k) {
            double tmp = *x*a - *y*b;
            *y = *y*a + *x*b;
            *x = tmp;
        }
    }
}

static double bound(search *s)
{
    int n = s->n, w = 2*n;
    double rem = 0, scale = 1;
    for (int k = 0; k < w*w; ++k) {
        s->value[k] = 0;
        for (int j = 0; j < s->d; ++j) s->derivative[j][k] = 0;
    }
    for (int l = 0; l < s->terms; ++l) {
        const int *r = s->shift+l*s->d;
        const double *c = s->blocks+l*n*n;
        double x, y, radius = 0, norm = 0;
        phase(s, r, &x, &y);
        for (int j = 0; j < s->d; ++j) radius += 2*s->h[j]*fabs((double)r[j]);
        for (int i = 0; i < n; ++i) {
            double row = 0;
            for (int j = 0; j < n; ++j) {
                double a = c[n*i+j], b = 0;
                if (l) {
                    b = a-c[n*j+i];
                    a += c[n*j+i];
                }
                row += fabs(a)+fabs(b);
                int k = w*i+j, u = k+w*n;
                s->value[k] += a*x;
                s->value[u+n] += a*x;
                s->value[k+n] -= b*y;
                s->value[u] += b*y;
                for (int p = 0; p < s->d; ++p) {
                    double *g = s->derivative[p];
                    g[k] -= r[p]*a*y;
                    g[u+n] -= r[p]*a*y;
                    g[k+n] -= r[p]*b*x;
                    g[u] += r[p]*b*x;
                }
            }
            norm = fmax(norm, row);
        }
        rem += norm*radius*radius/2;
        scale += norm;
    }
    for (int p = 0; p < s->d; ++p) {
        double norm = 0;
        for (int i = 0; i < n; ++i) {
            double row = 0;
            for (int j = 0; j < w; ++j) row += fabs(s->derivative[p][w*i+j]);
            norm = fmax(norm, row);
        }
        rem += 2*s->h[p]*norm;
    }
    /* Extra headroom for accumulation, phase products and elimination.
     * The proof never depends on a floating error model. */
    return rem + (s->terms+w)*0x1p-38*scale;
}

/* Return 1 on complete cover, 0 at a suspect point, -1 on exhaustion. */
static int visit(search *s, int level)
{
    if (s->used >= s->cap) return -1;
    double delta = bound(s);
    if (!positive(s, 0)) {
        s->sample[0] = s->chart;
        for (int j = 0; j < s->d; ++j) s->sample[j+1] = s->t[j];
        return 0;
    }
    if (isfinite(delta) && positive(s, delta)) {
        s->tree[s->used++] = 0;
        return 1;
    }
    if (level == s->depth) return -1;
    int axis = level % s->d;
    s->tree[s->used++] = 1;
    double prev = s->t[axis], half = s->h[axis]/2;
    s->h[axis] = half;
    s->t[axis] = prev-half;
    int left = visit(s, level+1);
    if (!left) return 0;
    s->t[axis] = prev+half;
    int right = visit(s, level+1);
    s->t[axis] = prev;
    s->h[axis] = 2*half;
    return right == 1 ? left : right;
}

/* First block C_0, then one representative of each +/- pair. Return
 * the byte count on success, zero for a sample, a negative code otherwise. */
int verge_cover(int d, int n, int terms, const int *shift, const double *blocks,
                int depth, int cap, unsigned char *tree, double *sample)
{
    if (d < 1 || d > DIM || n < 1 || n > ORDER || terms < 1 || terms > 4096 ||
        depth < 0 || depth > 48 || cap < 1 || !shift || !blocks || !tree || !sample)
        return -2;
    for (int i = 0; i < terms*d; ++i)
        if (shift[i] < -64 || shift[i] > 64 || (i < d && shift[i])) return -2;
    for (int i = 0; i < terms*n*n; ++i)
        if (!isfinite(blocks[i])) return -2;
    search s = {.d=d, .n=n, .terms=terms, .shift=shift, .blocks=blocks,
                .depth=depth, .cap=cap, .tree=tree, .sample=sample};
    for (int j = 0; j < d; ++j) s.h[j] = 1;
    int result = 1;
    for (s.chart = 0; s.chart < (1 << (d-1)); ++s.chart) {
        int status = visit(&s, 0);
        if (!status) return 0;
        if (status < 0) result = status;
    }
    return result < 0 ? result : s.used;
}
