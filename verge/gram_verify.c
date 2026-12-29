/* Checked integer replay of a block Gram certificate. Inputs are signed
 * 64-bit words. Return 1 for a proof, 0 for rejection and -1 to defer to Q.
 * The C11 compiler must provide __int128 and checked arithmetic builtins. */
#include <stdint.h>
#include <stdlib.h>

typedef __int128 wide;
typedef unsigned __int128 magnitude;

enum { ORDER = 512, DIM = 3, MAX_AREA = 1 << 20 };

static magnitude absolute(wide a)
{
    return a < 0 ? 0 - (magnitude)a : (magnitude)a;
}

/* Binary content reduction keeps the Schur update free of division.
 * Only call trailing() with a nonzero argument. */
static int trailing(magnitude a)
{
    return (uint64_t)a ? __builtin_ctzll((uint64_t)a)
                       : 64 + __builtin_ctzll((uint64_t)(a >> 64));
}

static magnitude common(magnitude a, magnitude b)
{
    if (!a || !b) return a | b;
    int shift = trailing(a | b);
    a >>= trailing(a);
    do {
        b >>= trailing(b);
        if (b < a) { magnitude t = b; b = a; a = t; }
        b -= a;
    } while (b);
    return a << shift;
}

/* Remove a known common factor. After shifting out powers of two the odd
 * factor is invertible mod 2^128. Newton doubles the correct bits each
 * round. The true unsigned quotients fit, so the residues are exact. */
static void primitive(wide *row, int n)
{
    magnitude g = 0;
    for (int i = 0; i < n && g != 1; ++i) g = common(g, absolute(row[i]));
    if (g < 2) return;
    int shift = trailing(g);
    magnitude odd = g >> shift, inverse = 1;
    for (int bits = 1; bits < 128; bits *= 2) inverse *= 2 - odd*inverse;
    for (int i = 0; i < n; ++i) {
        wide q = (wide)((absolute(row[i]) >> shift) * inverse);
        row[i] = row[i] < 0 ? -q : q;
    }
}

/* Each row is a positive multiple of the corresponding rational Schur
 * row. The diagonal therefore gives the LDL^T pivot signs of the
 * symmetrically permuted input. */
static int positive(wide *a, int n)
{
    for (int k = 0; k < n; ++k) {
        /* Eliminate a sparse row first to limit fill and minor growth.
         * Apply the same permutation to columns to preserve pivot signs. */
        int best = k, least = n+1;
        for (int j = k; j < n; ++j) {
            int used = 0;
            for (int i = k; i < n; ++i) used += a[j*n+i] != 0;
            if (used < least) { best = j; least = used; }
        }
        if (best != k) {
            for (int i = k; i < n; ++i) {
                wide t = a[k*n+i];
                a[k*n+i] = a[best*n+i];
                a[best*n+i] = t;
            }
            for (int i = k; i < n; ++i) {
                wide t = a[i*n+k];
                a[i*n+k] = a[i*n+best];
                a[i*n+best] = t;
            }
        }
        wide *p = a + k*n;
        if (p[k] <= 0) return 0;
        for (int j = k+1; j < n; ++j) {
            wide *row = a + j*n;
            if (!row[k]) continue;
            for (int i = k+1; i < n; ++i) {
                wide x, y;
                if (__builtin_mul_overflow(p[k], row[i], &x) ||
                    __builtin_mul_overflow(row[k], p[i], &y) ||
                    __builtin_sub_overflow(x, y, &row[i])) return -1;
            }
            primitive(row+k+1, n-k-1);
        }
    }
    return 1;
}

static int clear(wide scale, const int64_t *pair, wide *out)
{
    return !__builtin_mul_overflow(scale/pair[1], pair[0], out);
}

static int replay(int d, int n, int m, int terms, int blocks, const int64_t *shifts,
                  const int64_t *masks, const int64_t *data, wide scale,
                  wide *sums, size_t area, wide *matrix)
{
    int width = 2*m+1, origin = 0, found = 0;
    for (int i = 0; i < d; ++i) origin = width*origin + m;
    wide eps;
    if (!clear(scale, data, &eps)) return -1;
    data += 2;
    for (int h = 0; h < terms; ++h, shifts += d) {
        int r = 0;
        for (int i = 0; i < d; ++i) {
            if (shifts[i] < -m || shifts[i] > m) return -1;
            r = width*r + m + (int)shifts[i];
        }
        if (r == origin) found = 1;
        for (int j = 0; j < h; ++j) {
            int i = 0;
            while (i < d && shifts[i] == shifts[i-(j+1)*d]) ++i;
            if (i == d) return 0;
        }
        for (int i = 0; i < n*n; ++i, data += 2)
            if (!clear(scale, data, &sums[r*n*n+i])) return -1;
    }
    if (!found) return 0;
    for (int i = 0; i < n; ++i) {
        wide *x = sums + origin*n*n + i*n + i;
        if (__builtin_sub_overflow(*x, eps, x)) return -1;
    }
    for (int k = 0; k < blocks; ++k) {
        int taps = (int)*masks++, size = taps*n;
        for (int i = 0; i < size*size; ++i, data += 2)
            if (!clear(scale, data, &matrix[i])) return -1;
        for (int p = 0; p < taps; ++p) {
            for (int q = 0; q < taps; ++q) {
                int r = 0;
                for (int i = 0; i < d; ++i)
                    r = width*r + m + (int)(masks[p*d+i] - masks[q*d+i]);
                for (int i = 0; i < n; ++i) {
                    for (int j = 0; j < n; ++j) {
                        int u = p*n+i, v = q*n+j;
                        wide entry = matrix[u*size+v], *x = sums + r*n*n+i*n+j;
                        if (entry != matrix[v*size+u]) return 0;
                        if (__builtin_sub_overflow(*x, entry, x)) return -1;
                    }
                }
            }
        }
        int ok = positive(matrix, size);
        if (ok != 1) return ok;
        masks += taps*d;
    }
    for (size_t i = 0; i < area; ++i) if (sums[i]) return 0;
    return 1;
}

/* Header d,n,degree,terms,blocks. Then all shifts, each mask (count then
 * taps), followed by num,den pairs for epsilon, C and the Gram blocks.
 * Matrices are row-major. Every extent is checked before being read. */
int verge_gram(const int64_t *v, size_t len)
{
    if (!v || len < 5) return 0;
    if (v[0] < 1 || v[1] < 1 || v[2] < 0 || v[3] < 1 || v[4] < 1) return 0;
    if (v[0] > DIM || v[1] > ORDER || v[2] >= ORDER ||
        v[3] > 4096 || v[4] > ORDER) return -1;
    int d = (int)v[0], n = (int)v[1], m = (int)v[2];
    int terms = (int)v[3], blocks = (int)v[4];
    size_t area = n*n;
    for (int i = 0; i < d; ++i) {
        area *= 2*m+1;
        if (area > MAX_AREA) return -1;
    }
    size_t pos = 5 + terms*d, entries = 1 + (size_t)terms*n*n;
    if (pos > len) return 0;
    const int64_t *masks = v+pos;
    int seen[ORDER], count = 0, largest = 0;
    for (int k = 0; k < blocks; ++k) {
        if (pos == len || v[pos] < 1 || v[pos] > ORDER/n-count) return 0;
        int taps = (int)v[pos++], size = taps*n;
        if (pos + taps*d > len) return 0;
        for (int j = 0; j < taps; ++j) {
            int id = 0;
            for (int i = 0; i < d; ++i) {
                if (v[pos] < 0 || v[pos] > m) return 0;
                id = (m+1)*id + (int)v[pos++];
            }
            for (int i = 0; i < count; ++i) if (seen[i] == id) return 0;
            seen[count++] = id;
        }
        entries += size*size;
        if (size > largest) largest = size;
    }
    if (entries > MAX_AREA) return -1;
    if (len-pos != 2*entries || v[pos] <= 0) return 0;
    wide scale = 1;
    for (size_t i = pos+1; i < len; i += 2) {
        if (v[i] <= 0) return 0;
        if (scale % v[i]) {
            wide g = (wide)common((magnitude)scale, (magnitude)v[i]);
            if (__builtin_mul_overflow(scale/g, v[i], &scale)) return -1;
        }
    }
    wide *sums = calloc(area, sizeof *sums);
    wide *matrix = malloc((size_t)largest*largest*sizeof *matrix);
    int result = -1;
    if (sums && matrix)
        result = replay(d, n, m, terms, blocks, v+5, masks, v+pos, scale, sums, area, matrix);
    free(matrix);
    free(sums);
    return result;
}
