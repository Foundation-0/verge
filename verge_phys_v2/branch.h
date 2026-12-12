#ifndef VERGE_BRANCH_H
#define VERGE_BRANCH_H
#include <float.h>
#include <math.h>
#include <stdbool.h>

#if LDBL_MANT_DIG < 64 || FLT_RADIX != 2 || defined(__FAST_MATH__)
#error Require extended binary floating point without fast-math
#endif

typedef long double br_num;
#ifdef BRANCH_ALT_TOP
static const br_num br_ba = 0.5L, br_ca = 2.5L;
#else
static const br_num br_ba = 1, br_ca = 3;
#endif
#ifdef BRANCH_ALT_ORBIT
static const br_num br_a = 1.5L, br_b = 1.75L;
#else
static const br_num br_a = 2, br_b = 1;
#endif

/* Keep the interval verifier small when the header has several callers. */
#if defined(__GNUC__) && !defined(__clang__)
#define BR_ROUTINE static __attribute__((noinline,noclone,unused))
#else
#define BR_ROUTINE static inline
#endif
enum branch_status { BRANCH_OK, FAULT_BRANCH_JUMP };

typedef struct {
    br_num radius_inf, lipschitz, rho, step_inf, sheet_radius_l2;
    br_num chord_l2_upper, root_error_l2, flow_error_l2;
    int axis, winding, iterations;
} branch_cert;

/* Outward enclosures. All arithmetic here is bounded by the input box. */
typedef struct { br_num lo, hi; } br_interval;
static inline br_num br_up(br_num x) { return nextafterl(x, INFINITY); }
static inline br_num br_down(br_num x) { return nextafterl(x, -INFINITY); }
static inline br_interval br_point(br_num x) { return (br_interval){x, x}; }
static inline br_interval br_add(br_interval x, br_interval y)
{
    return (br_interval){br_down(x.lo + y.lo), br_up(x.hi + y.hi)};
}
static inline br_interval br_neg(br_interval x)
{
    return (br_interval){-x.hi, -x.lo};
}
static inline br_interval br_mul(br_interval x, br_interval y)
{
    br_num a = x.lo*y.lo, b = x.hi*y.lo, c = x.lo*y.hi, d = x.hi*y.hi;
    return (br_interval){br_down(fminl(fminl(a,b), fminl(c,d))),
                         br_up(fmaxl(fmaxl(a,b), fmaxl(c,d)))};
}
static inline int br_sign(br_interval x)
{
    return x.lo > 0 ? 1 : x.hi < 0 ? -1 : 0;
}
static inline br_interval br_det(br_interval a, br_interval b,
                                 br_interval c, br_interval d)
{
    return br_add(br_mul(a, d), br_neg(br_mul(b, c)));
}

static inline int br_sheet(br_interval x, br_interval z)
{
    br_interval a = br_mul(br_point(2), br_mul(z, z));
    br_interval b = br_mul(br_point(br_ba), br_mul(x, x));
    return br_sign(br_add(a, br_neg(b)));
}

/* For E-A_2 C < 0 lock x, for E-A_2 C > 0 lock z. For the orbit use the
   best resolved component of q cross p. Ambiguity is a rejection. */
static inline bool br_plane(const br_num *x, bool orbit, branch_cert *c)
{
    c->winding = 0;
    if (orbit) {
        br_num best = 0;
        for (int k = 0; k < 3; ++k) {
            int i = (k+1)%3, j = (k+2)%3;
            br_interval a = br_det(br_point(x[i]), br_point(x[j]),
                                   br_point(x[i+3]), br_point(x[j+3]));
            br_num margin = fmaxl(a.lo, -a.hi);
            if (margin > best) {
                best = margin;
                c->axis = k;
                c->winding = br_sign(a);
            }
        }
    } else {
        int s = br_sheet(br_point(x[0]), br_point(x[2]));
        if (!s) return false;
        c->axis = s < 0 ? 0 : 2;
        c->winding = -s * br_sign(br_point(x[c->axis]));
    }
    if (!c->winding) return false;
    int i = (c->axis+1)%3, j = (c->axis+2)%3;
    br_num scale = fmaxl(fabsl(x[i]), fabsl(x[j]));
    if (!orbit) scale = fminl(scale, fabsl(x[c->axis]));
    c->radius_inf = scale * 0.25L;
    return scale >= 0x1p-100L;
}

/* The orientation test encloses both the rounded candidate and the
   exact implicit solution. A sign interval containing zero cannot pass. */
BR_ROUTINE bool br_locked(const br_num *x, const br_num *y, bool orbit,
                          const branch_cert *c)
{
    int k = c->axis, i = (k+1)%3, j = (k+2)%3;
    br_interval z[6], e = {-c->root_error_l2, c->root_error_l2};
    for (int m = 0; m < (orbit ? 6 : 3); ++m) z[m] = br_add(br_point(y[m]), e);
    if (orbit) {
        if (br_sign(br_det(z[i], z[j], z[i+3], z[j+3])) != c->winding) return false;
    } else {
        if (br_sign(z[k]) != br_sign(br_point(x[k]))) return false;
        if (br_sheet(z[0], z[2]) != (k == 0 ? -1 : 1)) return false;
    }
    br_interval a = br_point(x[i]), b = br_point(x[j]);
    br_interval dot = br_add(br_mul(a, z[i]), br_mul(b, z[j]));
    return dot.lo > 0 && br_sign(br_det(a, b, z[i], z[j])) == c->winding;
}

/* Uniform bounds on the entire ball, also valid at all fractions of h. */
BR_ROUTINE bool br_prepare(const br_num *x, br_num h, bool orbit, branch_cert *c)
{
    if (!isfinite(h) || h <= 0 || h > 4) return false;
    br_num peak = 0;
    for (int i = 0; i < (orbit ? 6 : 3); ++i) {
        if (!isfinite(x[i]) || fabsl(x[i]) > 8) return false;
        peak = fmaxl(peak, fabsl(x[i]));
    }
    if (!br_plane(x, orbit, c)) return false;
    br_num b = br_up(peak + c->radius_inf), b2 = br_up(b*b);
    br_num speed = orbit ? br_up(br_up(br_a + br_up(6*br_b*b2))*b) : br_up(3*b2);
    c->lipschitz = orbit ? br_up(0.5L*br_a + br_up(9*br_b*b2)) : br_up(3*b);
    c->rho = br_up(h*c->lipschitz);
    c->step_inf = br_up(h*speed);
    c->sheet_radius_l2 = br_up(3*c->step_inf);
    if (!(c->rho <= 0.5L && c->step_inf <= c->radius_inf)) return false;
    /* Third-order local defect relative to the continuous flow (branch.md). */
    br_num hessian = orbit ? br_up(36*br_b*b) : 6;
    br_num linear = br_up(6*br_up(c->rho*c->rho));
    br_num curved = br_up(1.5L*br_up(br_up(h*hessian)*c->step_inf));
    c->flow_error_l2 = br_up(c->step_inf*br_up(linear + curved));
    return true;
}

/* Picard solve for implicit midpoint (top) or the endpoint discrete
   gradient (orbit). Only the interval verifier below can commit a step. */
static inline void br_picard(const br_num *x, const br_num *y, br_num h,
                             bool orbit, br_num *u)
{
    int n = orbit ? 6 : 3;
    br_num m[6];
    for (int i = 0; i < n; ++i) m[i] = (x[i]+y[i])*0.5L;
    if (orbit) {
        br_num k = br_a;
        for (int i = 0; i < 3; ++i) k += br_b*(x[i]*x[i] + y[i]*y[i]);
        for (int i = 0; i < 3; ++i) {
            u[i] = x[i] + h*m[i+3];
            u[i+3] = x[i+3] - h*k*m[i];
        }
    } else {
        u[0] = x[0] + h*2*m[1]*m[2];
        u[1] = x[1] - h*br_ca*m[2]*m[0];
        u[2] = x[2] + h*br_ba*m[0]*m[1];
    }
}

/* Independent enclosure of ||F_h(y)-y||_infinity. */
BR_ROUTINE br_num br_residual(const br_num *x, const br_num *y,
                              br_num h, bool orbit)
{
    br_interval m[6], f[6];
    int n = orbit ? 6 : 3;
    for (int i = 0; i < n; ++i)
        m[i] = br_mul(br_point(0.5L), br_add(br_point(x[i]), br_point(y[i])));
    if (orbit) {
        br_interval k = br_point(0);
        for (int i = 0; i < 3; ++i) {
            k = br_add(k, br_mul(br_point(x[i]), br_point(x[i])));
            k = br_add(k, br_mul(br_point(y[i]), br_point(y[i])));
        }
        k = br_add(br_point(br_a), br_mul(br_point(br_b), k));
        for (int i = 0; i < 3; ++i) {
            f[i] = m[i+3];
            f[i+3] = br_mul(br_neg(k), m[i]);
        }
    } else {
        f[0] = br_mul(br_point(2), br_mul(m[1], m[2]));
        f[1] = br_mul(br_point(-br_ca), br_mul(m[2], m[0]));
        f[2] = br_mul(br_point(br_ba), br_mul(m[0], m[1]));
    }
    br_num worst = 0;
    for (int i = 0; i < n; ++i) {
        br_interval r = br_add(br_point(x[i]), br_mul(br_point(h), f[i]));
        r = br_add(r, br_point(-y[i]));
        worst = fmaxl(worst, fmaxl(-r.lo, r.hi));
    }
    return worst;
}

BR_ROUTINE enum branch_status br_step(const br_num *x, br_num h, bool orbit,
                                      br_num *out, branch_cert *cert)
{
    branch_cert c = {0};
    if (!x || !out || !cert || !br_prepare(x, h, orbit, &c)) return FAULT_BRANCH_JUMP;
    int n = orbit ? 6 : 3;
    br_num y[6], u[6];
    for (int i = 0; i < n; ++i) y[i] = x[i];
    for (int pass = 1; pass <= 80; ++pass) {
        br_picard(x, y, h, orbit, u);
        br_num delta = 0, distance = 0;
        for (int i = 0; i < n; ++i) {
            if (!isfinite(u[i])) return FAULT_BRANCH_JUMP;
            delta = fmaxl(delta, fabsl(y[i] - u[i]));
            distance = fmaxl(distance, br_up(fabsl(u[i] - x[i])));
            y[i] = u[i];
        }
        if (distance > c.step_inf) return FAULT_BRANCH_JUMP;
        if (delta > 8*LDBL_EPSILON) continue;
        c.iterations = pass;
        c.chord_l2_upper = br_up(3*distance);
        c.root_error_l2 = br_up(6*br_residual(x, y, h, orbit));
        c.flow_error_l2 = br_up(c.root_error_l2 + c.flow_error_l2);
        if (c.root_error_l2 > 1e-15L || !br_locked(x, y, orbit, &c)) return FAULT_BRANCH_JUMP;
        for (int i = 0; i < n; ++i) out[i] = y[i];
        *cert = c;
        return BRANCH_OK;
    }
    return FAULT_BRANCH_JUMP;
}

#undef BR_ROUTINE

static inline enum branch_status top_step(const br_num x[3], br_num h, br_num out[3],
                                          branch_cert *cert)
{
    return br_step(x, h, false, out, cert);
}

static inline enum branch_status orbit_step(const br_num x[6], br_num h, br_num out[6],
                                            branch_cert *cert)
{
    return br_step(x, h, true, out, cert);
}
#endif
