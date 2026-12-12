#ifndef VG_CHECK_H
#define VG_CHECK_H
#include <stdbool.h>
#include <stdint.h>

typedef __int128 vg_wide;
struct vg_model {
    int64_t denom, h, f[4][4], c[4][4];
};
#include "model.h"

static const int vg_eta[4] = {-1, 1, 1, 1};
enum vg_status {
    VG_OK, VG_FAULT_MODEL, VG_FAULT_RANGE, VG_FAULT_NULL, VG_FAULT_SPACELIKE,
    VG_FAULT_PAST, VG_FAULT_MASS, VG_FAULT_SHEET, VG_FAULT_STEP, VG_FAULT_GRID
};
typedef struct { int64_t x[4], u[4]; } vg_ticks;

static inline bool vg_bounded(int64_t x, int64_t bound)
{
    return -bound <= x && x <= bound;
}

static inline bool vg_model_valid(const struct vg_model *m)
{
    const int64_t limit = INT64_C(1) << 28;
    if (!m || !(m->denom > 0 && m->denom <= limit)
        || !(m->h > 0 && m->h <= limit) || m->c[0][0] < m->denom) return false;
    const vg_wide d = m->denom;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            if (!vg_bounded(m->c[i][j], limit) || !vg_bounded(m->f[i][j], limit))
                return false;
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            if (vg_eta[i]*m->f[i][j] + vg_eta[j]*m->f[j][i] != 0) return false;
            vg_wide g = 0, w = 0;
            for (int k = 0; k < 4; ++k) {
                g += (vg_wide)vg_eta[k]*m->c[k][i]*m->c[k][j];
                w += (vg_wide)m->f[i][k]*(m->c[k][j] + d*(k == j));
            }
            if (g != vg_eta[i]*d*d*(i == j)) return false;
            if (2*d*d*(m->c[i][j] - d*(i == j)) != m->h*w) return false;
        }
    }
    return true;
}

static inline vg_wide vg_inner(const int64_t a[4], const int64_t b[4])
{
    vg_wide s = 0;
    for (int i = 0; i < 4; ++i) s += (vg_wide)vg_eta[i]*a[i]*b[i];
    return s;
}

static inline enum vg_status vg_ticks_valid(const vg_ticks *s, int64_t scale)
{
    const int64_t limit = INT64_C(1) << 40;
    if (!s || scale <= 0 || scale > limit) return VG_FAULT_RANGE;
    for (int i = 0; i < 4; ++i)
        if (!vg_bounded(s->x[i], limit) || !vg_bounded(s->u[i], limit))
            return VG_FAULT_RANGE;
    if (s->u[0] <= 0) return VG_FAULT_PAST;
    const vg_wide q = vg_inner(s->u, s->u);
    if (q == 0) return VG_FAULT_NULL;
    if (q > 0) return VG_FAULT_SPACELIKE;
    return q == -(vg_wide)scale*scale ? VG_OK : VG_FAULT_MASS;
}

static inline enum vg_status vg_replay(const vg_ticks *a, const vg_ticks *b, int64_t scale)
{
    if (!vg_model_valid(&vg)) return VG_FAULT_MODEL;
    enum vg_status e = vg_ticks_valid(a, scale);
    if (e != VG_OK) return e;
    e = vg_ticks_valid(b, scale);
    if (e != VG_OK) return e;
    const vg_wide d = vg.denom;
    int64_t dx[4];
    for (int i = 0; i < 4; ++i) dx[i] = b->x[i] - a->x[i];
    if (vg_inner(a->u, b->u) >= 0 || dx[0] <= 0 || vg_inner(dx, dx) >= 0)
        return VG_FAULT_SHEET;
    for (int i = 0; i < 4; ++i) {
        vg_wide cu = 0, fdx = 0;
        for (int j = 0; j < 4; ++j) {
            cu += (vg_wide)vg.c[i][j]*a->u[j];
            fdx += (vg_wide)vg.f[i][j]*dx[j];
        }
        if (cu != d*b->u[i] || fdx != d*(b->u[i] - a->u[i])
            || 2*d*dx[i] != (vg_wide)vg.h*(b->u[i] + a->u[i])) return VG_FAULT_STEP;
    }
    return VG_OK;
}
#endif
