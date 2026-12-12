#ifndef VG_MODEL_H
#define VG_MODEL_H
static const struct vg_model vg = {
    .denom = 2056, .h = 257,
    .f = {
        {0, 0, -1542, 0},
        {0, 0, -2570, 0},
        {-1542, 2570, 0, 0},
        {0, 0, 0, 0}
    },
    .c = {
        {2065, -15, -192, 0},
        {15, 2031, -320, 0},
        {-192, 320, 2040, 0},
        {0, 0, 0, 2056}
    }
};
#endif
