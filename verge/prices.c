/* Signed singleton bids 1..4. Each expert may also take zero utility.
 * Wealth is integral in units of 2^-round. No floating point prices. */
#include <stddef.h>
#include <stdint.h>

enum { BIDS = 4, SLOTS = 2*BIDS, MAX_N = 512 };

/* Experts in breakpoint order -4,...,-1,+1,...,+4. Return the first
 * minimizer interval's point nearest zero (or the unique minimizer).
 * Supplying labels updates wealth at these prices after checking the
 * minimum and the directional derivative. */
int verge_market(int n, uint64_t *wealth, int *prices, const int *labels)
{
    if (n < 1 || n > MAX_N || !wealth || !prices) return 0;
    for (int i = 0; i < n; ++i) {
        uint64_t *w = wealth + i*SLOTS;
        uint64_t total = 0, threshold = 0, partial = 0;
        for (int k = 0; k < SLOTS; ++k) {
            if (!w[k] || w[k] > UINT64_MAX/(3*SLOTS)) return 0;
            if (k >= BIDS) threshold += w[k];
            total += w[k];
        }
        /* Phi' starts at -threshold and jumps by w at each breakpoint. */
        int p = 0;
        for (int k = 0; k < SLOTS; ++k) {
            partial += w[k];
            if (partial > threshold || (partial == threshold && k >= BIDS)) {
                p = k-BIDS+(k >= BIDS);
                break;
            }
            if (partial == threshold && k == BIDS-1) break;
        }
        if (!labels) {
            prices[i] = p;
            continue;
        }
        if (prices[i] != p || (labels[i] != 1 && labels[i] != -1)) return 0;
        uint64_t next = 0;
        for (int k = 0; k < SLOTS; ++k) {
            int h = k < BIDS ? -1 : 1;
            int bid = k < BIDS ? BIDS-k : k-BIDS+1;
            int surplus = bid - h*p, gain = h*labels[i];
            /* At zero surplus take the lesser of the slot and outside payoff. */
            if (surplus < 0 || (surplus == 0 && gain > 0)) gain = 0;
            w[k] *= (uint64_t)(2 + gain);
            next += w[k];
        }
        if (next > 2*total) return 0;
    }
    return 1;
}

/* Sign of a dot product of row-wise denominator-cleared integers, each
 * encoded as little-endian signed radix-2^30 digits. At most 1024*64
 * products of int32_t per coefficient, comfortably below 2^127 even
 * with the incoming carry. Return 2 on invalid dimensions. */
int verge_dot(int n, int width, const int32_t *a, const int32_t *b)
{
    if (n < 1 || n > 2*MAX_N || width < 1 || width > 64 || !a || !b) return 2;
    const int64_t base = 1LL << 30;
    __int128 carry = 0;
    int nonzero = 0;
    for (int k = 0; k < 2*width-1; ++k) {
        for (int i = 0; i < n; ++i) {
            int first = k >= width ? k-width+1 : 0;
            for (int j = first; j <= k && j < width; ++j)
                carry += (int64_t)a[i*width+j] * b[i*width+k-j];
        }
        const int64_t remainder = (int64_t)(carry % base);
        nonzero |= remainder != 0;
        carry = carry/base - (remainder < 0); /* floor, including negatives */
    }
    return carry < 0 ? -1 : (carry > 0 || nonzero);
}
