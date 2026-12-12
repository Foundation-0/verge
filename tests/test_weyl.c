/* Exercise the same C entry point under the sanitizers, without Python. */
#include "../verge/weyl.c"
#include <stdio.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed on line %d\n", __LINE__); return 1; } } while (0)

int main(void)
{
    int r[] = {0, 1, 2};
    double c[] = {0.84, -0.6, 0.25};
    double sample[4] = {0};
    unsigned char tree[8192];
    CHECK(verge_cover(1, 1, 3, r, c, 36, 8192, tree, sample) == 0);
    double t = sample[1], x = -2*t/(1+t*t);
    CHECK((x-0.6)*(x-0.6) < 0.02);
    c[0] = 0.87;
    CHECK(verge_cover(1, 1, 3, r, c, 36, 8192, tree, sample) > 1);
    CHECK(verge_cover(1, 1, 3, r, c, 36, 1, tree, sample) == -1);
    CHECK(verge_cover(1, 1, 3, r, c, 0, 8192, tree, sample) == -1);
    CHECK(verge_cover(4, 1, 3, r, c, 36, 8192, tree, sample) == -2);
    CHECK(verge_cover(1, 33, 3, r, c, 36, 8192, tree, sample) == -2);
    r[2] = -65;
    CHECK(verge_cover(1, 1, 3, r, c, 36, 8192, tree, sample) == -2);
    int v[] = {0, 0, 0, 1, -1, 1};
    double a[] = {5, 1, 1, 4, 0, 0.25, 0, 0};
    CHECK(verge_cover(3, 2, 2, v, a, 24, 8192, tree, sample) > 4);
    a[0] = NAN;
    CHECK(verge_cover(3, 2, 2, v, a, 24, 8192, tree, sample) == -2);
    return 0;
}
