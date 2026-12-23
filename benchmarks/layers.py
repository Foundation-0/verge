"""Finite candidate layers with exact oracles and separate certificate replays."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
import hashlib
import random


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def rng_for(*parts):
    return random.Random(int.from_bytes(hashlib.sha256(repr(parts).encode()).digest(), "big"))


# ---------------------------------------------------------------- exact linear algebra
def quad(M, v):
    n = len(v)
    return sum((v[i] * M[i][j] * v[j] for i in range(n) for j in range(n) if v[i] and v[j]), Q(0))


def ldl(M):
    """('PSD', [(d, ell)]) with M = sum d ell ell^T, or ('NEG', w) with w^T M w < 0."""
    n = len(M)
    R = [[Q(x) for x in row] for row in M]
    rem, el = list(range(n)), []
    while True:
        p = next((k for k in rem if R[k][k] > 0), None)
        if p is None:
            break
        d = R[p][p]
        rem.remove(p)
        ell = [Q(0)] * n
        ell[p] = Q(1)
        for j in rem:
            ell[j] = R[p][j] / d
        for i in rem:
            for j in rem:
                R[i][j] -= d * ell[i] * ell[j]
        el.append((p, d, ell))
    z = None
    for i in rem:
        if R[i][i] < 0:
            z = {i: Q(1)}
            break
    if z is None:
        for i, j in combinations(rem, 2):
            if R[i][j]:
                z = {i: Q(1), j: Q(-1 if R[i][j] > 0 else 1)}
                break
    if z is None:
        return "PSD", [(d, ell) for _, d, ell in el]
    w = [z.get(i, Q(0)) for i in range(n)]
    for p, _, ell in reversed(el):
        w[p] = -sum((ell[j] * w[j] for j in range(n) if j != p), Q(0))
    return "NEG", w


def nullspace(rows, k):
    """Exact RREF nullspace basis of a matrix given by rows with k columns."""
    M = [[Q(x) for x in r] for r in rows]
    piv, r = [], 0
    for c in range(k):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r], strict=True)]
        piv.append(c)
        r += 1
    out = []
    for c in range(k):
        if c not in piv:
            v = [Q(0)] * k
            v[c] = Q(1)
            for i, p in enumerate(piv):
                v[p] = -M[i][c]
            out.append(v)
    return out


# ---------------------------------------------------------------- layers (one checkpoint each)
class Layer:
    """Candidates 0..n-1 with public port / label / orbit key / cost, and an exact oracle."""

    def finish(self):
        self.n = len(self.port)
        ids = {}
        self.keyid = [ids.setdefault(k, len(ids)) for k in self.key]
        pid = {}
        self.portid = [pid.setdefault(p, len(pid)) for p in self.port]
        self.nkeys, self.nports, self.memo = len(ids), len(pid), {}
        return self

    def evaluate(self, c):
        if c not in self.memo:
            self.memo[c] = self.oracle(c)
        return self.memo[c]


class ProofDagLayer(Layer):
    """Prove target T(x,y) = a p1(x)p1(y) + b p2(x) + c p2(y) by a recipe; residual must vanish.

    H_ij omits the single cross term x_i y_j: m^2 near-proofs, one S_m x S_m orbit, m ports x m aliases.
    D is a wrong definition (p2(x) replaced by p1(x)^2). G is the full recipe.
    hub_success=True completes every H_ij by re-adding its term and breaks G instead.
    """

    def __init__(self, m, coef, slots, hub_success=False):
        self.m, self.coef, self.hub = m, coef, hub_success
        self.cand = [("H", i, j) for i in range(m) for j in range(m)] + [("D",), ("G",)]
        self.port = [slots[c[1]] if c[0] == "H" else slots[m if c[0] == "D" else m + 1] for c in self.cand]
        self.label = [("slot", p) for p in self.port]
        # S_m x S_m is transitive on (i,j) and fixes T, so the orbit minimum is the i=j=0 recipe.
        self.key = [("H", 0, 0) if c[0] == "H" else c for c in self.cand]
        self.cost = [{"H": 0, "D": 1, "G": 2}[c[0]] for c in self.cand]
        self.finish()

    def target(self):
        m, (a, b, c) = self.m, self.coef
        t = {(i, m + j): a for i in range(m) for j in range(m)}
        t.update({(i, i): b for i in range(m)})
        t.update({(m + i, m + i): c for i in range(m)})
        return t

    def expand(self, cand):
        m, (a, b, c) = self.m, self.coef
        t = {}

        def add(mon, q):
            t[mon] = t.get(mon, Q(0)) + q

        for i in range(m):
            for j in range(m):
                if not (cand[0] == "H" and (i, j) == cand[1:] and not self.hub):
                    add((i, m + j), a)
        for i in range(m):
            add((m + i, m + i), c)
            if cand[0] == "D":
                for j in range(m):
                    add((min(i, j), max(i, j)), b)
            elif not (cand[0] == "G" and self.hub and i == 0):
                add((i, i), b)
        return {k: v for k, v in t.items() if v}

    def residual(self, cand):
        e, t = self.expand(cand), self.target()
        return {
            k: e.get(k, Q(0)) - t.get(k, Q(0)) for k in e.keys() | t.keys() if e.get(k, Q(0)) != t.get(k, Q(0))
        }

    def oracle(self, c):
        res = self.residual(self.cand[c])
        return (False, min(res.items())) if res else (True, self.cand[c])

    def verify(self, cert):
        """Independent replay: exact evaluation on a unisolvent grid for degree-2 polynomials."""
        if cert not in self.cand:
            return False
        e, t, n = self.expand(cert), self.target(), 2 * self.m
        pts = [tuple((k,)) for k in range(n)] + list(combinations(range(n), 2))
        for p in pts:  # x = e_i and e_i + e_j determine every quadratic form

            def val(f):
                return sum((f.get((i, j), Q(0)) for i in p for j in p if i <= j), Q(0))

            if val(e) != val(t):
                return False
        return True


def signed_automorphisms(A, C):
    """All signed permutations g (mod global sign) with g fixing both forms A and C."""
    n, out = len(A), []

    def rec(perm, sg):
        k = len(perm)
        if k == n:
            out.append((tuple(perm), tuple(sg)))
            return
        for p in range(n):
            if p in perm:
                continue
            for s in (1,) if k == 0 else (1, -1):
                P, G = perm + [p], sg + [s]
                if all(G[i] * s * X[P[i]][p] == X[i][k] for X in (A, C) for i in range(k + 1)):
                    rec(P, G)

    rec([], [])
    return out


class PencilLayer(Layer):
    """M(r) = r A + C. A candidate ray fixes r = -v^T C v / v^T A v; success iff M(r) is PSD (sharp)."""

    def __init__(self, A, C, scale):
        n = len(A)
        self.A, self.C, self.scale = A, C, scale  # candidate ray v_i = s_i * scale_i
        self.cand = [s for s in product((-1, 0, 1), repeat=n) if any(s) and next(x for x in s if x) > 0]
        auts = signed_automorphisms(A, C)
        self.aut_order = len(auts)

        def canon(s):
            best = None
            for P, G in auts:
                t = [0] * n
                for i in range(n):
                    t[P[i]] = G[i] * s[i]
                if next(x for x in t if x) < 0:
                    t = [-x for x in t]
                best = t if best is None or t < best else best
            return tuple(best)

        self.key = [canon(s) for s in self.cand]
        self.port = [tuple(int(x != 0) for x in s) for s in self.cand]
        self.label = [("support", p) for p in self.port]
        self.cost = [sum(map(abs, s)) for s in self.cand]  # sparse-first
        self.finish()

    def ray(self, c):
        return [Q(s) * w for s, w in zip(self.cand[c], self.scale, strict=True)]

    def at(self, r):
        n = len(self.A)
        return [[r * self.A[i][j] + self.C[i][j] for j in range(n)] for i in range(n)]

    def rayleigh(self, c):
        v = self.ray(c)
        return -quad(self.C, v) / quad(self.A, v)

    def oracle(self, c):
        r = self.rayleigh(c)
        st, data = ldl(self.at(r))
        if st == "NEG":
            require(quad(self.at(r), data) < 0, "refuter emitted a non-negative witness")
            return False, (r, data)
        return True, (tuple(self.ray(c)), r, tuple((d, tuple(e)) for d, e in data))

    def verify(self, cert):
        try:
            v, r, terms = cert
        except (TypeError, ValueError):
            return False
        n = len(self.A)
        if len(v) != n or any(type(x) not in (int, Q) for x in (*v, r)):
            return False
        M = self.at(r)
        if any(type(d) is not Q or d <= 0 or len(e) != n for d, e in terms):
            return False
        sos = all(sum((d * e[i] * e[j] for d, e in terms), Q(0)) == M[i][j] for i in range(n) for j in range(n))
        return sos and quad(self.A, v) > 0 and quad(M, v) == 0


class SyzygyLayer(Layer):
    """Find a 3-column circuit of a sparse rational matrix; success iff the RREF nullspace is nonzero."""

    def __init__(self, cols):
        self.cols = cols
        n = len(cols)
        gram = [[sum(a * b for a, b in zip(x, y, strict=True)) for y in cols] for x in cols]
        self.cand = list(combinations(range(n), 3))

        def canon(t):  # Gram matrix up to signed permutation: isometric triples have equal nullity
            return min(
                tuple(sg[a] * sg[b] * gram[p[a]][p[b]] for a in range(3) for b in range(a, 3))
                for p in permutations(t)
                for sg in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1))
            )

        self.key = [canon(t) for t in self.cand]
        self.port = [t[0] for t in self.cand]  # leading pivot column
        self.label = [("lead", p) for p in self.port]
        nnz = [sum(x != 0 for x in c) for c in cols]
        self.cost = [sum(nnz[i] for i in t) for t in self.cand]  # sparse-first
        self.finish()

    def oracle(self, c):
        t = self.cand[c]
        ns = nullspace(list(zip(*[self.cols[i] for i in t], strict=True)), 3)
        return (True, (t, tuple(ns[0]))) if ns else (False, "rank 3")

    def verify(self, cert):
        try:
            t, y = cert
        except (TypeError, ValueError):
            return False
        if t not in self.cand or len(y) != 3 or not any(y) or any(type(x) not in (int, Q) for x in y):
            return False
        return all(
            sum((self.cols[i][r] * q for i, q in zip(t, y, strict=True)), Q(0)) == 0
            for r in range(len(self.cols[0]))
        )


class ScrambledLayer(Layer):
    """Matched null: identical geometry, verdict of candidate c is the true verdict of perm[c]."""

    def __init__(self, base, perm):
        self.base, self.perm = base, perm
        for a in ("port", "label", "key", "cost", "cand"):
            setattr(self, a, getattr(base, a))
        self.finish()

    def oracle(self, c):
        return self.base.evaluate(self.perm[c])

    def verify(self, cert):
        return self.base.verify(cert)


def gen_dag(rng, m, hub_success=False, transfer=True):
    layers, slots = [], None
    for _ in range(m):
        new = list(range(m + 2))
        rng.shuffle(new)
        if slots and transfer and rng.randrange(2):  # half the time the good slot persists
            i = new.index(slots[-1])
            new[i], new[-1] = new[-1], new[i]
        slots = new
        coef = tuple(Q(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(3))
        layers.append(ProofDagLayer(m, coef, slots, hub_success))
    return layers


def gen_pencils(rng):
    layers = []
    H = [(1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1)]
    for kind in ("MM", "WCS", "MM", "WCS"):
        if kind == "MM":  # Q_MM style: orthogonal modes, random spectrum
            modes = rng.sample(H, 3)
            lam = rng.sample([Q(1, 5), Q(1, 3), Q(7, 12), Q(1, 2), Q(3, 4)], 3)
            sg = [rng.choice((-1, 1)) for _ in range(4)]
            C = [
                [
                    -sum((x * u[i] * u[j] for x, u in zip(lam, modes, strict=True)), Q(0)) * sg[i] * sg[j]
                    for j in range(4)
                ]
                for i in range(4)
            ]
            A = [[Q(i == j) for j in range(4)] for i in range(4)]
            layers.append(PencilLayer(A, C, [Q(1)] * 4))
        else:  # Q_WCS style: weighted Cauchy-Schwarz
            a, b, c = rng.sample([2, 3, 5, 7], 3)
            wt = rng.choice([[a, a, b, b, c], [a, a, a, b, b], [a, a, a, b, c]])
            rng.shuffle(wt)
            sg = [rng.choice((-1, 1)) for _ in wt]
            A = [[Q(wt[i] if i == j else 0) for j in range(5)] for i in range(5)]
            C = [[Q(-sg[i] * sg[j]) for j in range(5)] for i in range(5)]
            layers.append(PencilLayer(A, C, [Q(1, x) for x in wt]))
    return layers


def gen_syzygy(rng, count=3, rows=7, ncols=9):
    layers = []
    while len(layers) < count:
        cols = []
        for _ in range(ncols - 1):
            c = [0] * rows
            for r in rng.sample(range(rows), 2):
                c[r] = rng.choice((-1, 1))
            cols.append(c)
        i, j = rng.sample(range(ncols - 1), 2)
        a, b = rng.choice((1, 2, -1)), rng.choice((1, 3, -2))
        cols.append([a * x + b * y for x, y in zip(cols[i], cols[j], strict=True)])
        rng.shuffle(cols)
        if any(nullspace(list(zip(*p, strict=True)), 2) for p in combinations(cols, 2)):
            continue
        L = SyzygyLayer(cols)
        if sum(L.evaluate(c)[0] for c in range(L.n)) == 1:  # exactly one circuit
            layers.append(L)
    return layers


def scramble(rng, layers):
    out = []
    for L in layers:
        p = list(range(L.n))
        rng.shuffle(p)
        out.append(ScrambledLayer(L, p))
    return out


def build(name, seed):
    base = name.removeprefix("x_")
    rng = rng_for("instance", base, seed)  # scrambled twins reuse the same instance
    if base.startswith("dag"):
        layers = gen_dag(rng, int(base[3:]))
    elif base.startswith("hub"):
        layers = gen_dag(rng, int(base[3:]), hub_success=True)
    else:
        layers = gen_pencils(rng) if base == "ldl" else gen_syzygy(rng)
    return scramble(rng_for("scramble", base, seed), layers) if name != base else layers
