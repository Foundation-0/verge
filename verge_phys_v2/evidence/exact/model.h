#ifndef VG_MODEL_H
#define VG_MODEL_H
static const struct vg_model vg = {
    .denom = 16, .h = 32,
    .f = {
        {0, 0, -12, 0},
        {0, 0, -20, 0},
        {-12, 20, 0, 0},
        {0, 0, 0, 0}
    },
    .c = {
        {25, -15, -12, 0},
        {15, -9, -20, 0},
        {-12, 20, 0, 0},
        {0, 0, 0, 16}
    }
};
#endif
