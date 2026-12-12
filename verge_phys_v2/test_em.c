#include "control.h"
#include <stdio.h>
#include <string.h>

#define CHECK(e) do { if (!(e)) { fprintf(stderr, "EM control failed at %d\n", __LINE__); return 1; } } while (0)

static bool reject(vg_state a, enum vg_status code)
{
    vg_state out = {{11,22,33,44},{55,66,77,88}};
    vg_state copy = out;
    return vg_step(&a, &out) == code && !memcmp(&out, &copy, sizeof copy);
}

int main(void)
{
    CHECK(vg_model_valid(&vg));
    struct vg_model m = vg;
    m.denom = 0;
    CHECK(!vg_model_valid(&m));
    m = vg;
    m.h = 0;
    CHECK(!vg_model_valid(&m));
    m = vg;
    ++m.h;
    CHECK(!vg_model_valid(&m));
    m = vg;
    m.c[0][0] = INT64_MIN;
    CHECK(!vg_model_valid(&m));
    m = vg;
    m.f[3][3] = INT64_MAX;
    CHECK(!vg_model_valid(&m));
    m = vg;
    m.c[2][1] *= -1;
    CHECK(!vg_model_valid(&m));
    const vg_state start = {{0},{1.5L,0.5L,0,1}};
    CHECK(vg_step(&start, NULL) == VG_FAULT_RANGE);
    CHECK(reject((vg_state){{0},{-1,0,0,0}}, VG_FAULT_PAST));
    CHECK(reject((vg_state){{0},{1,2,0,0}}, VG_FAULT_SPACELIKE));
    CHECK(reject((vg_state){{0},{1,1,0,0}}, VG_FAULT_NULL));
    CHECK(reject((vg_state){{0},{2,0,0,0}}, VG_FAULT_MASS));
    CHECK(reject((vg_state){{0},{NAN,0,0,0}}, VG_FAULT_RANGE));
    CHECK(reject((vg_state){{INFINITY},{1,0,0,0}}, VG_FAULT_RANGE));
    CHECK(reject((vg_state){{0},{1024,1024,0,0}}, VG_FAULT_NULL));

#if LDBL_MANT_DIG == 64
    /* F has z in its kernel. K cannot see rounding of this displacement. */
    CHECK(reject((vg_state){{0,0,0,0x1p39L},{2.6L,0,0,2.4L}}, VG_FAULT_STEP));
#endif
    const vg_ticks a = {{0},{24,8,0,16}};
    vg_ticks z = a, bad = a;
    bad.u[0] = -24;
    CHECK(vg_exact_step(&bad, &z, 16) == VG_FAULT_PAST);
    bad.u[0] = 8;
    CHECK(vg_exact_step(&bad, &z, 16) == VG_FAULT_SPACELIKE);
    bad.u[3] = 0;
    CHECK(vg_exact_step(&bad, &z, 16) == VG_FAULT_NULL);
    bad.u[0] = INT64_MIN;
    CHECK(vg_exact_step(&bad, &z, 16) == VG_FAULT_RANGE);
    CHECK(vg_exact_step(&a, &z, 0) == VG_FAULT_RANGE);
    CHECK(vg_exact_step(&a, &z, 15) == VG_FAULT_MASS);
    CHECK(vg_ticks_valid(&a, 15) == VG_FAULT_MASS);
    const vg_ticks rest = {{0},{1,0,0,0}};
    CHECK(vg_exact_step(&rest, &z, 1) == VG_FAULT_GRID);
    CHECK(!memcmp(&a, &z, sizeof z));
    vg_state u = start;
    CHECK(vg_step(&u, &u) == VG_OK);
    if (vg.h == 2 * vg.denom) {
        const vg_ticks expected = {{54,26,-8,32},{30,18,-8,16}};
        CHECK(vg_replay(&a, &expected, 16) == VG_OK);
        CHECK(vg_exact_step(&z, &z, 16) == VG_OK);
        CHECK(!memcmp(&expected, &z, sizeof z));
        bad = z;
        bad.x[3]++;
        CHECK(vg_replay(&a, &bad, 16) == VG_FAULT_STEP);
        bad = z;
        bad.x[2]++;
        CHECK(vg_replay(&a, &bad, 16) == VG_FAULT_STEP);
        bad = z;
        bad.x[0] = 0;
        CHECK(vg_replay(&a, &bad, 16) == VG_FAULT_SHEET);
        bad = z;
        bad.u[0] *= -1;
        CHECK(vg_replay(&a, &bad, 16) == VG_FAULT_PAST);
        CHECK(vg_replay(&a, &a, 16) == VG_FAULT_SHEET);
        CHECK(vg_dot(u.u, u.u) == -1 && u.x[2] == -0.5L);
    } else {
        CHECK(vg_exact_step(&z, &z, 16) == VG_FAULT_GRID);
        CHECK(!memcmp(&a, &z, sizeof z));
        CHECK(fabsl(u.u[2] + 16.0L/257) <= 1e-18L);
    }
    puts("{\"EM_controls\":\"PASS\"}");
    return 0;
}
