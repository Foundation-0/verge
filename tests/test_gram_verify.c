/* Direct wire-format tests under ASan and UBSan. */
#include "../verge/gram_verify.c"
#include <stdio.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed on line %d\n", __LINE__); return 1; } } while (0)

int main(void)
{
    int64_t input[] = {
        1,1,2,3,2, 0,-2,2, 2,0,2, 1,1,
        1,2, 15,2, 1,1, 1,1, 2,1, 1,1, 1,1, 2,1, 3,1
    };
    size_t len = sizeof input / sizeof *input;
    CHECK(verge_gram(NULL, len) == 0);
    for (size_t i = 0; i < len; ++i) CHECK(verge_gram(input, i) == 0);
    CHECK(verge_gram(input, len) == 1);
    /* Duplicate tap, wrong sign, asymmetric entry, then a singular block
     * with all harmonic sums still correct. */
    input[12] = 2;
    CHECK(verge_gram(input, len) == 0);
    input[12] = 1;
    input[13] = -1;
    CHECK(verge_gram(input, len) == 0);
    input[13] = 1;
    input[23] = 2;
    CHECK(verge_gram(input, len) == 0);
    input[25] = input[17] = input[19] = 2;
    CHECK(verge_gram(input, len) == 0);
    input[14] = 0;
    CHECK(verge_gram(input, len) == 0);
    input[14] = INT64_MAX;
    input[16] = INT64_MAX-1;
    input[18] = INT64_MAX-2;
    CHECK(verge_gram(input, len) == -1);

    /* Independent integer kernel boundaries. */
    wide big = (wide)1 << 110;
    wide a[] = {big, 1, 1, big};
    CHECK(positive(a, 2) == -1);
    wide b[] = {4, 1, 1, 1, 2, 0, 1, 0, 1};
    CHECK(positive(b, 3) == 1);
    wide c[] = {big*15, -big*21, big*3};
    primitive(c, 3);
    CHECK(c[0] == 5 && c[1] == -7 && c[2] == 1);
    return 0;
}
