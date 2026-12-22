"""Exact combinatorial workloads and independent certificate replays."""

from fractions import Fraction as Q
from hashlib import sha256
from math import comb, gcd
from itertools import combinations
import random


def is_exact(x):
    return type(x) in (int, Q)  # excludes bool and float


def seed_int(*parts):
    return int.from_bytes(sha256("|".join(map(str, parts)).encode()).digest()[:8], "big")


# ------------------------------------------------------------------ exact LA


def ldl_psd(M):
    """Exact LDL^T.  Returns [(d, ell)] with d>0 and sum d ell ell^T == M, or None."""
    n = len(M)
    R = [[Q(v) for v in row] for row in M]
    out = []
    for p in range(n):
        d = R[p][p]
        if d < 0 or (d == 0 and any(R[p][j] for j in range(p, n))):
            return None
        if d == 0:
            continue
        ell = [Q(0)] * p + [R[p][j] / d for j in range(p, n)]
        out.append((d, ell))
        for i in range(p, n):
            for j in range(p, n):
                R[i][j] -= d * ell[i] * ell[j]
    return out


def sym4(G):
    """Elementary symmetric functions e1..e4 of the eigenvalues of a symmetric 4x4."""
    a, b, c, d = G[0]
    _, e, f, g = G[1]
    _, _, h, i = G[2]
    j = G[3][3]
    e1 = a + e + h + j
    e2 = (a * e - b * b) + (a * h - c * c) + (a * j - d * d) + (e * h - f * f) + (e * j - g * g) + (h * j - i * i)

    def m3(p, q, r, s, t, u):  # [[p,q,r],[q,s,t],[r,t,u]]
        return p * (s * u - t * t) - q * (q * u - t * r) + r * (q * t - s * r)

    e3 = m3(a, b, c, e, f, h) + m3(a, b, d, e, g, j) + m3(a, c, d, h, i, j) + m3(e, f, g, h, i, j)

    def d3(A):
        return (
            A[0] * (A[4] * A[8] - A[5] * A[7])
            - A[1] * (A[3] * A[8] - A[5] * A[6])
            + A[2] * (A[3] * A[7] - A[4] * A[6])
        )

    e4 = (
        a * d3([e, f, g, f, h, i, g, i, j])
        - b * d3([b, f, g, c, h, i, d, i, j])
        + c * d3([b, e, g, c, f, i, d, g, j])
        - d * d3([b, e, f, c, f, h, d, g, i])
    )
    return e1, e2, e3, e4


def neg_from_sym(es):
    """Descartes on a real-rooted characteristic polynomial: exact negative index."""
    s = [1] + [v for v in es if v != 0]
    return sum(1 for u, v in zip(s, s[1:]) if (u > 0) != (v > 0))


def bareiss_jordan(rows):
    """Fraction-free Gauss-Jordan on integer rows. Returns (pivot cols, rows, common pivot)."""
    A = [list(r) for r in rows]
    prev, r, piv = 1, 0, []
    ncol = len(A[0])
    for c in range(ncol):
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pr = A[r]
        pv = pr[c]
        for i in range(len(A)):
            if i != r:
                ri = A[i]
                f = ri[c]
                if f:
                    A[i] = [(pv * x - f * y) // prev for x, y in zip(ri, pr)]
                elif pv != prev:
                    A[i] = [(pv * x) // prev for x in ri]
        prev = pv
        piv.append(c)
        r += 1
        if r == len(A):
            break
    return piv, A, prev


class PackedJordan:
    """Same fraction-free elimination with each integer row packed into one big int.

    Packing sum_j x_j 2^(W j) is Z-linear, so row operations and the exact Bareiss division
    act on all fields at once.  W exceeds twice the Hadamard bound, hence no field overlap."""

    def __init__(self, ncol, maxabs, nrow):
        m = min(ncol, nrow)
        had = (m * maxabs * maxabs) ** m  # square of the Hadamard bound on every minor
        self.W = had.bit_length() + 4  # intermediate |pv*x - f*y| <= 2 * bound^2
        self.n = ncol
        self.half = 1 << (self.W - 1)
        self.mask = (1 << self.W) - 1
        self.bias = sum(self.half << (self.W * j) for j in range(ncol))

    def field(self, X, c):
        return (((X + self.bias) >> (self.W * c)) & self.mask) - self.half

    def run(self, packed):
        A, prev, r, piv = list(packed), 1, 0, []
        W, mask, half, bias, nr = self.W, self.mask, self.half, self.bias, len(packed)
        for c in range(self.n):
            sh = W * c
            col = [(((X + bias) >> sh) & mask) - half for X in A]
            p = next((i for i in range(r, nr) if col[i]), None)
            if p is None:
                continue
            A[r], A[p], col[r], col[p] = A[p], A[r], col[p], col[r]
            pr, pv = A[r], col[r]
            for i in range(nr):
                if i != r:
                    if col[i]:
                        A[i] = (pv * A[i] - col[i] * pr) // prev
                    elif pv != prev and A[i]:
                        A[i] = pv * A[i] // prev
            prev = pv
            piv.append(c)
            r += 1
            if r == nr:
                break
        return piv, A, prev


class SOSRounding:
    """Suite A. Separable sextic p = sum_b p_b(x_b). Choose the 3 free Gram parameters of
    each 4x4 block on a rational grid so that the Gram matrix is PSD of rank <= 2, i.e.
    p_b is a sum of only 2 squares: exact zero of e3 on the PSD cone."""

    name, ordinal, certifiable = "A_SOS_PSD_rounding", True, True

    def __init__(self, seed, blocks=2, q=17):
        rng = random.Random(seed_int("A", seed))
        self.k, self.n, self.q = blocks, 3 * blocks, [q] * (3 * blocks)
        self.G0, self.step, self.poly, self.norm, self.planted = [], [], [], [], []
        for _ in range(blocks):
            while True:
                a = [2 * rng.randint(-3, 3) for _ in range(4)]
                b = [2 * rng.randint(-3, 3) for _ in range(4)]
                if a[3] and b[0] and any(a[i] * b[j] != a[j] * b[i] for i in range(4) for j in range(4)):
                    break
            Gs = [[a[i] * a[j] + b[i] * b[j] for j in range(4)] for i in range(4)]
            st = [rng.randint(1, 3) for _ in range(3)]
            ks = [rng.randint(3, q - 4) for _ in range(3)]
            self.G0.append(self._shift(Gs, [-s * k for s, k in zip(st, ks)]))
            self.step.append(st)
            self.planted += ks
            self.poly.append([sum(Gs[i][t - i] for i in range(4) if 0 <= t - i < 4) for t in range(7)])
            tr = sum(Gs[i][i] for i in range(4))
            self.norm.append(max(1, tr**3 // 16))
        self.cache = {}

    @staticmethod
    def _shift(G, lam):
        G = [list(r) for r in G]
        l1, l2, l3 = lam
        G[0][2] += l1
        G[2][0] += l1
        G[1][1] -= 2 * l1
        G[0][3] += l2
        G[3][0] += l2
        G[1][2] -= l2
        G[2][1] -= l2
        G[1][3] += l3
        G[3][1] += l3
        G[2][2] -= 2 * l3
        return G

    def gram(self, b, ks):
        return self._shift(self.G0[b], [s * k for s, k in zip(self.step[b], ks)])

    def block_defect(self, b, ks):
        key = (b, ks)
        if key not in self.cache:
            es = sym4(self.gram(b, ks))
            neg = neg_from_sym(es)
            self.cache[key] = (
                0 if neg == 0 and es[2] == 0 else (1 + min(999, 1000 * abs(es[2]) // self.norm[b]) + 400 * neg)
            )
        return self.cache[key]

    def evaluate(self, x):
        ds = [self.block_defect(b, tuple(x[3 * b : 3 * b + 3])) for b in range(self.k)]
        cl = tuple(d == 0 for d in ds for _ in range(3))
        return sum(ds), tuple(not c for c in cl), cl

    def certify(self, x):
        steps = []
        for b in range(self.k):
            sos = ldl_psd(self.gram(b, x[3 * b : 3 * b + 3]))
            if sos is None:
                return None
            steps.append({"rule": "NONNEG_WEIGHT", "block": b, "weights": [d for d, _ in sos]})
            steps.append({"rule": "POLY_IDENTITY", "block": b, "forms": [v for _, v in sos]})
        return steps

    def verify(self, steps):
        if len(steps) != 2 * self.k:
            return False
        for b in range(self.k):
            w, f = steps[2 * b], steps[2 * b + 1]
            if w["rule"] != "NONNEG_WEIGHT" or f["rule"] != "POLY_IDENTITY" or w["block"] != b or f["block"] != b:
                return False
            ws, fs = w["weights"], f["forms"]
            if len(ws) > 2 or len(ws) != len(fs) or not all(is_exact(d) and d > 0 for d in ws):
                return False
            if not all(len(v) == 4 and all(map(is_exact, v)) for v in fs):
                return False
            for t in range(7):  # expand from scratch, never via the Gram matrix
                if (
                    sum(d * v[i] * v[t - i] for d, v in zip(ws, fs) for i in range(4) if 0 <= t - i < 4)
                    != self.poly[b][t]
                ):
                    return False
        return True


class SyzygyPivot:
    """Suite B. Pick one column per slot; maximise exact nullity.  True blocks: 4 columns
    in a plane (nullity 2, weight-3 syzygies).  Decoys: 2^4 choices spanning a 3-space
    (nullity 1, denser weight-4 syzygy) from which no single swap improves."""

    name, ordinal, certifiable = "B_RREF_syzygy", False, True

    def __init__(self, seed, blocks=4, q=5):
        rng = random.Random(seed_int("B", seed))
        n = 4 * blocks
        self.k, self.n, self.q, self.rows = blocks, n, [q] * n, n
        cols = {}
        order = list(range(n))
        rng.shuffle(order)
        self.planted = [0] * n

        def vec():
            return [rng.randint(-2, 2) for _ in range(n)]

        def mix(basis):
            while True:
                c = [rng.randint(-2, 2) for _ in basis]
                if all(c):
                    return [sum(a * v[i] for a, v in zip(c, basis)) for i in range(n)]

        for b in range(blocks):
            slots = order[4 * b : 4 * b + 4]
            plane, space = [vec(), vec()], [vec(), vec(), vec()]
            coef = rng.sample([(1, 1), (1, -1), (1, 2), (2, 1), (1, -2), (2, -1)], 4)
            for t, s in enumerate(slots):
                true = [coef[t][0] * u + coef[t][1] * v for u, v in zip(*plane)]
                opts = [true, mix(space), mix(space)] + [vec() for _ in range(q - 3)]
                perm = list(range(q))
                rng.shuffle(perm)
                for lab, o in zip(perm, opts):
                    cols[s, lab] = o
                self.planted[s] = perm[0]
        self.cols = cols
        self.target = 2 * blocks
        self.pj = PackedJordan(n, max(abs(v) for c in cols.values() for v in c), n)
        # packed[i, c][r]: contribution of slot i, choice c to packed row r
        self.packed = {(i, c): [v << (self.pj.W * i) for v in col] for (i, c), col in cols.items()}

    def circuit_components(self):
        """Prove separability of weight-at-most-three relations across slot components.

        For each pair a,b use a nonzero minor to clear denominators when testing c
        for membership in span(a,b). Join slots touched by any possible short
        circuit, regardless of the current selection. No solution labels are used.
        """
        entries = list(self.cols.items())
        parts = [{i} for i in range(self.n)]
        parallel = set()
        if any(not any(a) for _, a in entries):
            return []
        for u, ((i, _), a) in enumerate(entries):
            for v in range(u + 1, len(entries)):
                (j, _), b = entries[v]
                rows = ((r, t, a[r] * b[t] - a[t] * b[r]) for r, t in combinations(range(self.n), 2))
                minor = next((z for z in rows if z[2]), None)
                if minor is None and i == j:
                    continue
                if minor is None:
                    parallel.add(tuple(sorted((i, j))))
                    union = parts[i] | parts[j]
                    for h in union:
                        parts[h] = union
                    continue
                r, t, d = minor
                for (k, _), c in entries[v + 1 :]:
                    if i == j or j == k or i == k:
                        continue
                    x, y = c[r] * b[t] - c[t] * b[r], a[r] * c[t] - a[t] * c[r]
                    if x and y and all(d * z == x * h + y * l for z, h, l in zip(c, a, b)):
                        union = parts[i] | parts[j] | parts[k]
                        for h in union:
                            parts[h] = union
        components = [part for i, part in enumerate(parts) if i == min(part)]
        if any(all(pair in parallel for pair in combinations(sorted(part), 2)) for part in components):
            return []
        return components

    def closed_mask(self, x, parts):
        # An independent pair in each four-slot component bounds its contribution by
        # two independent relations. Rank two attains that exact upper bound.
        mask = [False] * self.n
        for part in parts:
            cols = [self.cols[i, x[i]] for i in sorted(part)]
            if len(bareiss_jordan(list(zip(*cols)))[0]) == 2:
                for i in part:
                    mask[i] = True
        return tuple(mask)

    def evaluate(self, x):
        piv, A, _ = self.pj.run([sum(t) for t in zip(*[self.packed[i, c] for i, c in enumerate(x)])])
        n, field = self.n, self.pj.field
        free = [c for c in range(n) if c not in piv]
        comp = list(range(n))  # matroid components from fundamental circuits
        for f in free:
            hit = {comp[f]} | {comp[p] for r, p in enumerate(piv) if field(A[r], f)}
            lo = min(hit)
            comp = [lo if c in hit else c for c in comp]
        nul = {}
        for f in free:
            nul[comp[f]] = nul.get(comp[f], 0) + 1
        closed = tuple(nul.get(c, 0) * 2 >= comp.count(c) for c in comp)
        return max(0, self.target - len(free)), tuple(not c for c in closed), closed

    def certify(self, x):
        sel = [self.cols[i, c] for i, c in enumerate(x)]
        piv, A, den = bareiss_jordan(list(zip(*sel)))
        steps = []
        for f in range(self.n):
            if f in piv:
                continue
            v = [0] * self.n
            v[f] = den
            for r, p in enumerate(piv):
                v[p] = -A[r][f]
            g = gcd(*v)
            steps.append({"rule": "LINEAR_SYZYGY", "x": tuple(x), "v": [t // g for t in v]})
        return steps

    def verify(self, steps):
        if len(steps) < self.target or any(s["rule"] != "LINEAR_SYZYGY" for s in steps):
            return False
        x = steps[0]["x"]
        if len(x) != self.n or not all(type(c) is int and 0 <= c < q for c, q in zip(x, self.q)):
            return False
        for s in steps:
            v = s["v"]
            if s["x"] != x or len(v) != self.n or not all(map(is_exact, v)):
                return False
            if not 0 < sum(1 for t in v if t) <= 3:
                return False
            if any(sum(v[i] * self.cols[i, x[i]][r] for i in range(self.n)) for r in range(self.rows)):
                return False
        den = 1
        for s in steps:
            for t in s["v"]:
                den = den * Q(t).denominator // gcd(den, Q(t).denominator)
        return len(bareiss_jordan([[int(t * den) for t in s["v"]] for s in steps])[0]) == len(steps)


class SchurQuotient:
    """Suite C (not planted). 4-colour {1..N} with sum-free classes: the translation
    quotient of a triangle-free 4-edge-colouring of K_{N+1}.  S_4 colour symmetry."""

    name, ordinal, certifiable = "C_Schur_quotient", False, True

    def __init__(self, seed, N=32, q=4):
        self.n, self.q, self.colours = N, [q] * N, q
        self.triples = [(a - 1, b - 1, a + b - 1) for a in range(1, N + 1) for b in range(a, N + 1 - a)]

    def evaluate(self, x):
        bad = [t for t in self.triples if x[t[0]] == x[t[1]] == x[t[2]]]
        bl = [False] * self.n
        for t in bad:
            for i in t:
                bl[i] = True
        return len(bad), tuple(bl), (False,) * self.n

    def canon(self, x):
        m = {}
        return tuple(m.setdefault(c, len(m)) for c in x)

    def certify(self, x):
        return [
            {
                "rule": "SUM_FREE_PARTITION",
                "classes": [[i + 1 for i, c in enumerate(x) if c == k] for k in range(self.colours)],
            }
        ]

    def verify(self, steps):
        if len(steps) != 1 or steps[0]["rule"] != "SUM_FREE_PARTITION":
            return False
        cl = steps[0]["classes"]
        if len(cl) > self.colours or not all(type(v) is int for c in cl for v in c):
            return False
        if sorted(v for c in cl for v in c) != list(range(1, self.n + 1)):
            return False
        col = {v: k for k, c in enumerate(cl) for v in c}
        # Independent route: every triangle of K_{N+1}, colour(i,j) = class(|i-j|).
        return all(
            not (col[j - i] == col[k - j] == col[k - i])
            for i in range(self.n + 1)
            for j in range(i + 1, self.n + 1)
            for k in range(j + 1, self.n + 1)
        )


class ScrambledNull:
    """Suite D. Suite C evaluated at a keyed pseudorandom image of x: identical marginal
    defect law under uniform sampling, zero neighbourhood or component structure."""

    name, ordinal, certifiable = "D_scrambled_null", False, False

    def __init__(self, seed):
        self.base = SchurQuotient(seed)
        self.n, self.q, self.key = self.base.n, self.base.q, b"D%d|" % seed

    def evaluate(self, x):
        h = sha256(self.key + bytes(x)).digest()
        return self.base.evaluate(tuple((h[i >> 2] >> (2 * (i & 3))) & 3 for i in range(self.n)))

    def certify(self, x):
        return None

    def verify(self, steps):
        return False


def theta(s):
    """Largest t with P(Bin(s,1/2) >= t) >= 1/s."""
    t = s
    while Q(sum(comb(s, j) for j in range(t, s + 1)), 2**s) < Q(1, s):
        t -= 1
    return t


def trap_d(w, s, th):
    return 0 if w == s else (s + 1 - w if w >= th else 2 + w)


class TrapBlocks:
    """Theorem 2 family G(K,s): K concatenated 2-basin traps on hidden s-bit targets."""

    name, ordinal, certifiable = "T_trap_blocks", False, True

    def __init__(self, seed, K, s):
        rng = random.Random(seed_int("T", seed, K, s))
        self.k, self.s, self.n, self.q, self.th = K, s, K * s, [2] * (K * s), theta(s)
        self.planted = [rng.randint(0, 1) for _ in range(self.n)]

    def ds(self, x):
        s = self.s
        return [
            trap_d(sum(x[i] == self.planted[i] for i in range(b * s, b * s + s)), s, self.th)
            for b in range(self.k)
        ]

    def evaluate(self, x):
        ds = self.ds(x)
        cl = tuple(d == 0 for d in ds for _ in range(self.s))
        return sum(ds), tuple(not c for c in cl), cl

    def matrix(self, x, b):
        """Congruence encoding: negative index of this symmetric matrix is exactly d_b(x)."""
        d, m = self.ds(x)[b], self.s + 1
        L = [[1 if i == j else ((i * j + b) % 3 - 1 if j < i else 0) for j in range(m)] for i in range(m)]
        sg = [-1] * d + [1] * (m - d)
        return [[sum(L[i][k] * sg[k] * L[j][k] for k in range(m)) for j in range(m)] for i in range(m)]

    def certify(self, x):
        return [{"rule": "BLOCK_CERT", "x": tuple(x)}]

    def verify(self, steps):
        if len(steps) != 1 or steps[0]["rule"] != "BLOCK_CERT" or len(steps[0]["x"]) != self.n:
            return False
        x = steps[0]["x"]
        return all(type(c) is int for c in x) and all(
            ldl_psd(self.matrix(x, b)) is not None for b in range(self.k)
        )
