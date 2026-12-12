#include <stdio.h>
#include <stdlib.h>
#include "branch.h"

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "check failed: %s at %d\n", \
                            #expr, __LINE__); exit(1); } } while (0)

static const br_num witness[6] = {-2, 1, 1, 0, 1, 0};
static br_num distance(const br_num *x, const br_num *y, int n)
{
    br_num d = 0;
    for (int i = 0; i < n; ++i) d += (y[i] - x[i]) * (y[i] - x[i]);
    return sqrtl(d);
}

#if !defined(BRANCH_ALT_TOP) && !defined(BRANCH_ALT_ORBIT)
/* Test-only unguarded Newton replay at x=(-2,1,1), h=2. */
static void legacy_update(br_num y[3])
{
    br_num a = y[0]-2, b = y[1]+1, c = y[2]+1;
    br_num j[3][4] = {
        {1, -c, -b, y[0]+2-b*c},
        {1.5L*c, 1, 1.5L*a, y[1]-1+1.5L*c*a},
        {-0.5L*b, -0.5L*a, 1, y[2]-1-0.5L*a*b}
    };
    for (int k = 0; k < 3; ++k) {
        int pivot = k;
        for (int i = k+1; i < 3; ++i)
            if (fabsl(j[i][k]) > fabsl(j[pivot][k])) pivot = i;
        for (int m = k; m < 4; ++m) {
            br_num t = j[k][m];
            j[k][m] = j[pivot][m];
            j[pivot][m] = t;
        }
        CHECK(j[k][k] != 0);
        for (int i = k+1; i < 3; ++i) {
            br_num r = j[i][k] / j[k][k];
            for (int m = k+1; m < 4; ++m) j[i][m] -= r*j[k][m];
        }
    }
    br_num delta[3];
    for (int i = 2; i >= 0; --i) {
        br_num t = j[i][3];
        for (int m = i+1; m < 3; ++m) t -= j[i][m]*delta[m];
        delta[i] = t / j[i][i];
        y[i] -= delta[i];
    }
}

static void rhs(const br_num x[6], br_num f[6], bool orbit)
{
    const br_num inertia[] = {1, 2, 4};
    br_num r = x[0]*x[0]+x[1]*x[1]+x[2]*x[2];
    for (int i = 0; i < 3; ++i) {
        int j = (i+1)%3, k = (i+2)%3;
        if (orbit) {
            f[i] = x[i+3];
            f[i+3] = -(2+2*r)*x[i];
        } else {
            f[i] = x[j]*(inertia[k]*x[k]) - x[k]*(inertia[j]*x[j]);
        }
    }
}

static void reference(bool orbit, int steps, br_num time, br_num y[6])
{
    br_num u[6], a[6], b[6], c[6], d[6], h = time/steps;
    int n = orbit ? 6 : 3;
    for (int i = 0; i < n; ++i) y[i] = witness[i];
    for (int pass = 0; pass < steps; ++pass) {
        rhs(y, a, orbit);
        for (int i = 0; i < n; ++i) u[i] = y[i]+h*a[i]/2;
        rhs(u, b, orbit);
        for (int i = 0; i < n; ++i) u[i] = y[i]+h*b[i]/2;
        rhs(u, c, orbit);
        for (int i = 0; i < n; ++i) u[i] = y[i]+h*c[i];
        rhs(u, d, orbit);
        for (int i = 0; i < n; ++i) y[i] += h*(a[i]+2*b[i]+2*c[i]+d[i])/6;
    }
}

static br_num replay_jump(void)
{
    br_num y[3] = {-2, 1, 1}, r[6], s[6];
    legacy_update(y);
    legacy_update(y);
    CHECK(y[0] == 2 && y[1] == 1 && y[2] == 1);
    CHECK(y[0]*y[0]+2*y[1]*y[1]+4*y[2]*y[2] == 10);
    CHECK(y[0]*y[0]+y[1]*y[1]+y[2]*y[2] == 6);
    CHECK(br_residual(witness, y, 2, false) < 1e-16L);
    reference(false, 8192, 2, r);
    reference(false, 16384, 2, s);
    CHECK(distance(r, s, 3) < 1e-12L);
    br_num err = distance(y, s, 3);
    CHECK(fabsl(err-4.106241L) < 5e-7L);
    return err;
}

#endif

static void reject(const br_num *x, br_num h, bool orbit)
{
    branch_cert c = {.iterations=-1};
    br_num out[6] = {11, 12, 13, 14, 15, 16};
    CHECK(br_step(x, h, orbit, out, &c) == FAULT_BRANCH_JUMP);
    for (int i = 0; i < 6; ++i) CHECK(out[i] == 11+i);
    CHECK(c.iterations == -1);
}

static void check_bounds(const branch_cert *c)
{
    CHECK(c->rho > 0 && c->rho <= 0.5L && c->step_inf <= c->radius_inf);
    CHECK(c->iterations > 0 && c->iterations <= 80);
    CHECK(c->chord_l2_upper > 0 && c->chord_l2_upper <= c->sheet_radius_l2);
    CHECK(c->root_error_l2 > 0 && c->root_error_l2 <= 1e-15L);
    CHECK(c->flow_error_l2 >= c->root_error_l2);
}

static void exact_pairs_and_signs(void)
{
    /* Dyadic endpoints, constructed around a prescribed midpoint. */
#ifdef BRANCH_ALT_TOP
    const br_num t[3] = {-2-1.L/256, 1-2.5L/256, 0.5L+1.L/256};
    const br_num T[3] = {-2+1.L/256, 1+2.5L/256, 0.5L-1.L/256};
#else
    const br_num t[3] = {-2-1.L/128, 1-3.L/128, 1+1.L/128};
    const br_num T[3] = {-2+1.L/128, 1+3.L/128, 1-1.L/128};
#endif
    br_num u[6];
    branch_cert c;
    CHECK(top_step(t, 1.L/128, u, &c) == BRANCH_OK);
    check_bounds(&c);
    CHECK(distance(u,T,3) <= c.root_error_l2);
    CHECK(c.axis == 0 && c.winding == -1 && br_locked(t, T, false, &c));
    CHECK(!br_locked(t, (br_num[]){-T[0], T[1], T[2]}, false, &c));
    CHECK(!br_locked(t, (br_num[]){-2, -0.5L, -0.75L}, false, &c));
    CHECK(!br_locked(t, (br_num[]){-2, 1, 1.25L}, false, &c));
    CHECK(!br_locked(t, (br_num[]){-0.1L, T[1], T[2]}, false, &c));
    CHECK(!br_locked(t, t, false, &c));
    CHECK(top_step((br_num[]){1, 1, 2}, 1.L/128, u, &c) == BRANCH_OK);
    CHECK(c.axis == 2 && c.winding == -1);
    CHECK(top_step((br_num[]){1, 1, -2}, 1.L/128, u, &c) == BRANCH_OK);
    CHECK(c.axis == 2 && c.winding == 1);

    br_num a[6] = {-2,1,1}, A[6] = {-2,1,1}, h = 1.L/512;
    A[1] += h;
#ifdef BRANCH_ALT_ORBIT
    br_num k = 1.5L + 1.75L*(11 + A[1]*A[1]);
#else
    br_num k = 13 + A[1]*A[1];
#endif
    for (int i = 0; i < 3; ++i) {
        br_num lift = h*k*(a[i]+A[i])/4;
        a[i+3] = (i == 1)+lift;
        A[i+3] = (i == 1)-lift;
    }
    CHECK(orbit_step(a, h, u, &c) == BRANCH_OK);
    check_bounds(&c);
    CHECK(distance(u,A,6) <= c.root_error_l2);
    CHECK(c.axis == 2 && c.winding == -1 && br_locked(a, A, true, &c));
    A[4] = -A[4];
    CHECK(!br_locked(a, A, true, &c));

    reject((br_num[]){0,1,0}, h, false);
    reject((br_num[]){1,0,0}, h, false);
    reject((br_num[]){1,2,3,2,4,6}, h, true);
    reject((br_num[]){1,NAN,2}, h, false);
    reject(witness, 0.04L, false);
    reject(witness, 0x1p-100L, false);
    reject(witness, -h, false);
    reject(witness, NAN, true);
    reject(witness, 0, true);
}

#if defined(BRANCH_ALT_TOP) || defined(BRANCH_ALT_ORBIT)
int main(void)
{
    exact_pairs_and_signs();
    reject(witness, 2, false);
    reject(witness, 2, true);
    puts("{\"dyadic_pairs\":2,\"jumps\":0}");
    return 0;
}
#else
static br_num trajectory(bool orbit, int count, br_num *drift)
{
    br_num y[6], r[6], time = orbit ? 0.125L : 1;
    for (int i = 0; i < 6; ++i) y[i] = witness[i];
    for (int step = 0; step < count; ++step) {
        branch_cert c;
        CHECK(br_step(y, time/count, orbit, y, &c) == BRANCH_OK);
        check_bounds(&c);
        br_num s = y[0]*y[0]+y[1]*y[1]+y[2]*y[2];
        if (orbit) {
            *drift = fmaxl(*drift, fabsl(y[3]*y[3]+y[4]*y[4]+y[5]*y[5]+2*s+s*s-49));
            for (int i = 0; i < 3; ++i) {
                int j = (i+1)%3, k = (i+2)%3;
                br_num m = y[j]*y[k+3]-y[k]*y[j+3];
                *drift = fmaxl(*drift, fabsl(m-(br_num[]){-1,0,-2}[i]));
            }
        } else {
            *drift = fmaxl(*drift, fabsl(s-6));
            *drift = fmaxl(*drift, fabsl(s+y[1]*y[1]+3*y[2]*y[2]-10));
        }
    }
    reference(orbit, 4096, time, r);
    return distance(y,r,orbit ? 6 : 3);
}

int main(void)
{
    br_num jump = replay_jump();
    exact_pairs_and_signs();
    printf("{\"v1_updates\":2,\"v1_energy_drift\":0,\"v1_jump_l2\":%.12Lf,", jump);
    printf("\"witness\":[-2,1,1],\"orbit_p\":[0,1,0],\"attempts\":[");
    const br_num h[] = {0.1L, 0.5L, 1, 2, 4};
    for (int i = 0; i < 5; ++i) {
        reject(witness, h[i], false);
        reject(witness, h[i], true);
        printf("%s{\"h\":%.1Lf,\"top\":\"FAULT_BRANCH_JUMP\",\"orbit\":\"FAULT_BRANCH_JUMP\"}",
               i ? "," : "", h[i]);
    }
    printf("],\"jumps\":0,\"accepted\":{");
    for (int mode = 0; mode < 2; ++mode) {
        br_num y[6], reference_y[6], dt = mode ? 0x1p-21L : 0x1p-18L;
        branch_cert c;
        CHECK(br_step(witness, dt, mode, y, &c) == BRANCH_OK);
        check_bounds(&c);
        CHECK(c.flow_error_l2 < 1e-12L);
        reference(mode, 4, dt, reference_y);
        CHECK(distance(y, reference_y, mode ? 6 : 3) <= c.flow_error_l2);
        br_num drift = 0;
        br_num coarse = trajectory(mode, 256, &drift);
        br_num fine = trajectory(mode, 512, &drift);
        CHECK(drift < 1e-13L && coarse > 3.9L*fine && coarse < 4.1L*fine);
        printf("%s\"%s\":{\"h\":%.9Le,\"flow_l2_bound\":%.9Le,\"rho\":%.9Le,"
               "\"trajectory_steps\":[256,512],\"max_absolute_law_drift\":%.6Le,"
               "\"l2_vs_refined_rk4\":[%.6Le,%.6Le]}", mode ? "," : "",
               mode ? "orbit" : "top", dt, c.flow_error_l2, c.rho, drift, coarse, fine);
    }
    puts("}}");
    return 0;
}
#endif
