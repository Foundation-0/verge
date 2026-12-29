/* Exhaust the hinge breakpoints and check raw integer arithmetic. */
#include <stdio.h>
#include "../verge/prices.c"

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "failed line %d\n", __LINE__); return 1; } } while (0)

static uint64_t potential(const uint64_t *w, int p)
{
    uint64_t value = 0;
    for (int k = 0; k < BIDS; ++k) {
        if (k+1 > p) value += w[BIDS+k]*(k+1-p);
        if (k+1 > -p) value += w[BIDS-1-k]*(k+1+p);
    }
    return value;
}

int main(void)
{
    uint64_t wealth[SLOTS];
    int price = 0, label = 1;
    for (int bits = 0; bits < 256; ++bits) {
        for (int k = 0; k < SLOTS; ++k) wealth[k] = (bits >> k & 1) ? 3 : 1;
        for (int step = 0; step < 20; ++step) {
            CHECK(verge_market(1, wealth, &price, NULL));
            for (int p = -5; p <= 5; ++p)
                CHECK(potential(wealth, price) <= potential(wealth, p));
            label = (step*bits % 7 < 3) ? 1 : -1;
            CHECK(verge_market(1, wealth, &price, &label));
        }
    }
    for (int k = 0; k < SLOTS; ++k) wealth[k] = 1;
    CHECK(verge_market(1, wealth, &price, NULL) && price == 0);
    price = 1;
    CHECK(!verge_market(1, wealth, &price, &label));
    price = 0;
    label = 1;
    CHECK(verge_market(1, wealth, &price, &label));
    CHECK(wealth[0] == 1 && wealth[7] == 3);
    CHECK(verge_market(1, wealth, &price, NULL) && price == 3);
    label = 0;
    CHECK(!verge_market(1, wealth, &price, &label));
    wealth[0] = UINT64_MAX;
    CHECK(!verge_market(1, wealth, &price, NULL));
    CHECK(!verge_market(1, NULL, &price, NULL));
    CHECK(!verge_market(MAX_N+1, wealth, &price, NULL));

    /* A residual of one after cancellation across several limbs. */
    int32_t a[] = {1, 0, 1, 0, 0, 1, 0, 0, 1};
    int32_t b[] = {1, 0, 1, 0, 0, -1, -2, 0, 0};
    CHECK(verge_dot(3, 3, a, b) == 1);
    b[0] = 0;
    b[6] = -1;
    CHECK(verge_dot(3, 3, a, b) == 0);
    b[0] = -1;
    CHECK(verge_dot(3, 3, a, b) == -1);
    CHECK(verge_dot(3, 65, a, b) == 2);
    CHECK(verge_dot(1, 1, a, NULL) == 2);
    return 0;
}
