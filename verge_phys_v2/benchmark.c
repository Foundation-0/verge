#include "control.h"
#include <stdio.h>
#include <string.h>
#include <time.h>

enum { STEPS = 100000, SCALE = 65536, LAWS = 12 };
static const vg_state start = {{0}, {1.5L, 0.5L, 0, 1}};

static void field(const vg_state *s, vg_state *f)
{
    for (int i = 0; i < 4; ++i) {
        f->x[i] = s->u[i];
        f->u[i] = vg_row(vg.f[i], s->u);
    }
}

static vg_state add(vg_state s, vg_state k, long double h)
{
    for (int i = 0; i < 4; ++i) {
        s.u[i] += h*k.u[i];
        s.x[i] += h*k.x[i];
    }
    return s;
}

static void rk4(vg_state *s)
{
    long double h = (long double)vg.h / vg.denom;
    vg_state a, b, c, d, y;
    field(s, &a);
    y = add(*s, a, h/2);
    field(&y, &b);
    y = add(*s, b, h/2);
    field(&y, &c);
    y = add(*s, c, h);
    field(&y, &d);
    for (int i = 0; i < 4; ++i) {
        s->u[i] += (h/6)*(a.u[i] + 2*b.u[i] + 2*c.u[i] + d.u[i]);
        s->x[i] += (h/6)*(a.x[i] + 2*b.x[i] + 2*c.x[i] + d.x[i]);
    }
}

/* A_i = -sum_{j>i} (eta F)_ij x^j. Only cyclic p_i are constant. */
static void laws(const vg_state *s, long double y[LAWS])
{
    long double fu[4];
    y[0] = vg_dot(s->u, s->u);
    y[1] = y[2] = 0;
    for (int i = 0; i < 3; ++i) {
        long double e = (long double)vg.f[0][i+1] / vg.denom;
        long double b = (long double)vg.f[1+(i+1)%3][1+(i+2)%3] / vg.denom;
        y[1] += b*b - e*e;
        y[2] += b*e;
    }
    for (int i = 0; i < 4; ++i) {
        fu[i] = vg_row(vg.f[i], s->u);
        y[4+i] = s->u[i] - vg_row(vg.f[i], s->x);
        bool cyclic = true;
        for (int j = 0; j < i; ++j)
            if (vg.f[j][i] != 0) cyclic = false;
        long double p = s->u[i];
        for (int j = i+1; j < 4; ++j)
            p -= (long double)vg.f[i][j]*s->x[j] / vg.denom;
        y[8+i] = cyclic ? vg_eta[i]*p : 0;
    }
    y[3] = vg_dot(fu, fu);
}

static bool measure(bool baseline, bool exact, bool timing)
{
    vg_state s = start;
    vg_ticks z = {{0}, {3*SCALE/2, SCALE/2, 0, SCALE}};
    long double anchor[LAWS], drift[LAWS] = {0}, min_u0 = start.u[0];
    laws(&s, anchor);
    clock_t begin = clock();
    for (int n = 0; n < STEPS; ++n) {
        if (baseline) {
            rk4(&s);
        } else if (exact) {
            if (vg_exact_step(&z, &z, SCALE) != VG_OK) return false;
            for (int i = 0; i < 4; ++i) {
                s.x[i] = z.x[i] / (long double)SCALE;
                s.u[i] = z.u[i] / (long double)SCALE;
            }
        } else if (vg_step(&s, &s) != VG_OK) {
            return false;
        }
        long double y[LAWS];
        laws(&s, y);
        if (s.u[0] < min_u0) min_u0 = s.u[0];
        for (int i = 0; i < LAWS; ++i) {
            long double err = fabsl(y[i] - anchor[i]);
            if (!isfinite(err)) return false;
            if (err > drift[i]) drift[i] = err;
        }
    }
    clock_t end = clock();
    if (min_u0 <= 0 || begin == (clock_t)-1 || end <= begin) return false;
    if (!baseline)
        for (int i = 0; i < LAWS; ++i)
            if (drift[i] > (exact ? 0 : 1e-10L)) return false;
    printf("{\"min_u0\":%.21Lg,\"max_abs_drift\":[", min_u0);
    for (int i = 0; i < LAWS; ++i) printf("%s%.21Lg", i ? "," : "", drift[i]);
    printf("],\"end_x_u\":[");
    for (int i = 0; i < 4; ++i) printf("%.21Lg,", s.x[i]);
    for (int i = 0; i < 4; ++i) printf("%s%.21Lg", i ? "," : "", s.u[i]);
    putchar(']');
    if (timing) printf(",\"ns_step\":%.2Lf", 1e9L*(end - begin)/CLOCKS_PER_SEC/STEPS);
    putchar('}');
    return true;
}

int main(int argc, char **argv)
{
    bool timing = argc == 2 && strcmp(argv[1], "--timing") == 0;
    if (!vg_model_valid(&vg) || (!timing && argc != 1)) return 2;
    bool exact = vg.h == 2*vg.denom;
    printf("{\"steps\":%d,\"h\":%.21Lg,\"integer_replay\":%s,\"cayley\":",
           STEPS, (long double)vg.h/vg.denom, exact ? "true" : "false");
    if (!measure(false, exact, timing)) return 1;
    printf(",\"rk4\":");
    if (!measure(true, false, timing)) return 1;
    puts("}");
    return 0;
}
