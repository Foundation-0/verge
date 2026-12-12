#ifndef VG_CONTROL_H
#define VG_CONTROL_H
#include "check.h"
#include <float.h>
#include <math.h>

#if LDBL_MANT_DIG < 64 || defined(__FAST_MATH__)
#error Requires extended precision without fast-math
#endif

typedef struct { long double x[4], u[4]; } vg_state;

static inline long double vg_dot(const long double *a, const long double *b)
{
    return -a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
}

static inline long double vg_row(const int64_t *r, const long double *v)
{
    return (r[0]*v[0] + r[1]*v[1] + r[2]*v[2] + r[3]*v[3]) / vg.denom;
}

static inline enum vg_status vg_validate(const vg_state *a)
{
    if (!a) return VG_FAULT_RANGE;
    for (int i = 0; i < 4; ++i)
        if (!(fabsl(a->u[i]) <= 1024 && fabsl(a->x[i]) <= 0x1p40L))
            return VG_FAULT_RANGE;
    if (a->u[0] <= 0) return VG_FAULT_PAST;
    long double q = vg_dot(a->u, a->u);
    if (q == 0) return VG_FAULT_NULL;
    if (q > 0) return VG_FAULT_SPACELIKE;
    if (fabsl(q + 1) > 1e-12L) return VG_FAULT_MASS;
    return VG_OK;
}

static inline enum vg_status vg_step(const vg_state *a, vg_state *out)
{
    if (!out) return VG_FAULT_RANGE;
    if (!vg_model_valid(&vg)) return VG_FAULT_MODEL;
    enum vg_status e = vg_validate(a);
    if (e != VG_OK) return e;
    vg_state b;
    long double dx[4];
    for (int i = 0; i < 4; ++i) {
        b.u[i] = vg_row(vg.c[i], a->u);
        long double wanted = (vg.h / (2.0L * vg.denom)) * (a->u[i] + b.u[i]);
        b.x[i] = a->x[i] + wanted;
        dx[i] = b.x[i] - a->x[i];
        if (fabsl(dx[i] - wanted) > 1e-12L) return VG_FAULT_STEP;
    }
    e = vg_validate(&b);
    if (e != VG_OK) return e;
    if (vg_dot(a->u, b.u) >= 0 || dx[0] <= 0 || vg_dot(dx, dx) >= 0)
        return VG_FAULT_SHEET;
    for (int i = 0; i < 4; ++i)
        if (fabsl(b.u[i] - a->u[i] - vg_row(vg.f[i], dx)) > 1e-12L)
            return VG_FAULT_STEP;
    *out = b;
    return VG_OK;
}

static inline bool vg_convert(long double v, int64_t scale, int64_t *z)
{
    long double w = v*scale;
    if (!(fabsl(w) <= 0x1p40L) || w != truncl(w)) return false;
    *z = (int64_t)w;
    return true;
}

/* A floating proposal is untrusted. Only an exact integer witness can commit. */
static inline enum vg_status vg_exact_step(const vg_ticks *a, vg_ticks *out, int64_t scale)
{
    if (!out) return VG_FAULT_RANGE;
    enum vg_status e = vg_ticks_valid(a, scale);
    if (e != VG_OK) return e;
    vg_state s, t;
    vg_ticks b;
    for (int i = 0; i < 4; ++i) {
        s.u[i] = a->u[i] / (long double)scale;
        s.x[i] = a->x[i] / (long double)scale;
    }
    e = vg_step(&s, &t);
    if (e != VG_OK) return e;
    for (int i = 0; i < 4; ++i)
        if (!vg_convert(t.u[i], scale, &b.u[i]) || !vg_convert(t.x[i], scale, &b.x[i]))
            return VG_FAULT_GRID;
    e = vg_replay(a, &b, scale);
    if (e != VG_OK) return e;
    *out = b;
    return VG_OK;
}
#endif
