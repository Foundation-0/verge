"""Small exact subproblems. These tests make no claim about a full conjecture."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.exact import require
from verge.lakatos import exact_psd_or_refute_all
from verge.meta_search import (
    COMBINATORIAL_PRODUCT,
    FINITE_LAYER,
    OracleFeedback,
    OrbitKeySpec,
    SearchManifest,
    search,
)


class Target:
    def certificate(self, x):
        return [{"rule": self.rule, "x": x}]

    def verify_independent(self, payload):
        (step,) = payload["steps"]
        x = step["x"]
        if set(step) != {"rule", "x"} or step["rule"] != self.rule:
            return False
        if hasattr(self, "q"):
            if len(x) != len(self.q) or any(type(i) is not int or not 0 <= i < q for i, q in zip(x, self.q)):
                return False
        return self.replay(x)


def patterns():
    """Admissible five-point patterns for odd girth at least seven, up to relabelling."""
    reps = {()}
    for n in range(1, 5):
        edges = [(i, j) for j in range(n + 1) for i in range(j)]
        perms = [
            tuple(edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges) for p in permutations(range(n + 1))
        ]
        new = set()
        for g, extra in product(reps, product(range(3), repeat=n)):
            if any(
                sorted((v, extra[i], extra[j])) in ([1, 1, 1], [0, 1, 1], [1, 2, 2]) for v, (i, j) in zip(g, edges)
            ):
                continue
            new.add(min(tuple((g + extra)[i] for i in p) for p in perms))
        reps = new
    return sorted(reps)


class FlagBlocks(Target):
    """Round two independent 2x2 rooted Gram blocks, with a separate row budget for each."""

    rule = "FLAG_PSD"
    q = (9, 9)
    ordinal = True

    def __init__(self):
        self.graphs = patterns()
        require(len(self.graphs) == 127, "pattern enumeration")
        self.rows = [self.coefficients(g) for g in self.graphs]

    @staticmethod
    def coefficients(g):
        a = [[0] * 5 for _ in range(5)]
        for v, (i, j) in zip(g, ((i, j) for j in range(5) for i in range(j))):
            a[i][j] = a[j][i] = v
        rows = [[0, 0], [0, 0]]
        for i, j, k, x, y in permutations(range(5)):
            if a[i][j] == a[i][k] == a[j][k] and a[i][j] in (0, 2):
                flags = [tuple(a[u][v] for v in (i, j, k)) for u in (x, y)]
                if all(f in ((0, 0, 0), (2, 2, 2)) for f in flags):
                    rows[a[i][j] // 2][int(flags[0] != flags[1])] += 1
        return rows

    def evaluate(self, x):
        ds = []
        for j, value in enumerate(x):
            # A unit diagonal fixes the trace. Bound each mixed entry by -1/2.
            off = Q(value - 4, 2)
            negative = int(abs(off) > 1)
            misses = sum((off + Q(1, 2)) * row[j][1] > 0 for row in self.rows)
            ds.append(negative + misses)
        return OracleFeedback(sum(ds), tuple(bool(d) for d in ds), tuple(d == 0 for d in ds), True)

    def replay(self, x):
        for j, v in enumerate(x):
            b = Q(v - 4, 2)
            if exact_psd_or_refute_all([[Q(1), b], [b, Q(1)]])[0] != "CERTIFIED":
                return False
            for g in self.graphs:
                diag, mixed = self.coefficients(g)[j]
                if Q(diag) - Q(mixed, 2) < diag + b * mixed:
                    return False
        return True


class UnionFamily(Target):
    """Cyclic generator search. The uniform frequency inequality is a rational weight certificate."""

    rule = "FREQUENCY"
    size = 1 << 6

    def orbit(self, i):
        return min(((i << k) | (i >> (6 - k))) & 63 for k in range(6))

    def evaluate(self, i):
        f = {0}
        for k in range(6):
            g = ((i << k) | (i >> (6 - k))) & 63
            f |= {u | g for u in f}
        ok = len(f) >= 8 and all(2 * sum((u >> k) & 1 for u in f) >= len(f) for k in range(6))
        return OracleFeedback(int(not ok))

    def replay(self, i):
        if type(i) is not int or not 0 <= i < 64:
            return False
        generators = [{(j + k) % 6 for j in range(6) if i & (1 << j)} for k in range(6)]
        f = {frozenset().union(*s) for n in range(7) for s in combinations(generators, n)}
        return len(f) >= 8 and all(Q(sum(k in u for u in f), len(f)) >= Q(1, 2) for k in range(6))


class Tensor(Target):
    """Solve output factors over F2 for fixed input forms. Each output is independent."""

    rule = "CONTRACTION"

    def __init__(self, width):
        self.width = width
        self.pairs = (
            ((9, 9), (12, 1), (1, 10), (8, 5), (3, 8), (5, 3), (10, 12))
            if width == 2
            else ((1, 1), (2, 2), (4, 1), (8, 2))
        )
        self.q = (1 << len(self.pairs),) * (2 * width)
        self.masks = [
            sum(1 << (i * 2 * width + j) for i in range(4) for j in range(2 * width) if a >> i & b >> j & 1)
            for a, b in self.pairs
        ]

    def orbit(self, x):
        return tuple(sorted((a, b, tuple(v >> r & 1 for v in x)) for r, (a, b) in enumerate(self.pairs)))

    def evaluate(self, x):
        residual = []
        for out, v in enumerate(x):
            row, col = divmod(out, self.width)
            target = sum(1 << ((2 * row + k) * 2 * self.width + k * self.width + col) for k in range(2))
            for r, mask in enumerate(self.masks):
                if v >> r & 1:
                    target ^= mask
            residual.append(target.bit_count())
        return OracleFeedback(
            sum(residual), tuple(bool(d) for d in residual), tuple(d == 0 for d in residual), True
        )

    def replay(self, x):
        for i, j, k in product(range(4), range(2 * self.width), range(2 * self.width)):
            value = sum((a >> i & 1) * (b >> j & 1) * (x[k] >> r & 1) for r, (a, b) in enumerate(self.pairs))
            if value % 2 != int(
                i // 2 == k // self.width and i % 2 == j // self.width and j % self.width == k % self.width
            ):
                return False
        return True


class TwinGraph(Target):
    """Two independent twin classes with complete cross edges, including stars."""

    rule = "SQUARE_ENERGY"
    ordinal = True
    q = (9, 9)

    @staticmethod
    def orbit(x):
        return tuple(sorted(x))

    def evaluate(self, x):
        a, b = (v + 1 for v in x)
        return OracleFeedback(abs(a * b - a - b + 1) + int(a + b < 6), (True, True))

    def replay(self, x):
        a, b = (v + 1 for v in x)
        # Twin differences span the zero space. On class constants the characteristic
        # polynomial is t^2-ab. Congruence at 0 must give one eigenvalue of each sign.
        n = a + b
        matrix = [[Q(int((i < a) != (j < a))) for i in range(n)] for j in range(n)]

        # The Sturm chain [t^2-ab, 2t, ab] loses one sign variation
        # on each side of zero. Twin differences supply n-2 zero roots.
        def variations(t):
            values = [v for v in (t * t - a * b, 2 * t, a * b) if v]
            return sum(u * v < 0 for u, v in zip(values, values[1:]))

        if [variations(t) for t in (-n, 0, n)] != [2, 1, 0]:
            return False
        # A + (1/2) ss^T = (1/2) 11^T for the signed class indicator s.
        signs = [1 if i < a else -1 for i in range(n)]
        lifted = [[m + Q(signs[i] * signs[j], 2) for j, m in enumerate(row)] for i, row in enumerate(matrix)]
        if exact_psd_or_refute_all(lifted)[0] != "CERTIFIED":
            return False
        trace2 = sum(v * v for row in matrix for v in row)
        return n >= 6 and trace2 == 2 * a * b and trace2 == 2 * (n - 1)


def run():
    rows = {}
    for name, p in (
        ("flags", FlagBlocks()),
        ("frequency", UnionFamily()),
        ("rank7", Tensor(2)),
        ("rank4", Tensor(1)),
        ("twins", TwinGraph()),
    ):
        kind = FINITE_LAYER if hasattr(p, "size") else COMBINATORIAL_PRODUCT
        key = OrbitKeySpec(p.orbit, True) if hasattr(p, "orbit") else None
        manifest = SearchManifest(
            name, kind, 4000, 1, frozenset({p.rule}), name, key, ordinal_coords=getattr(p, "ordinal", False)
        )
        receipt = search(manifest, p)
        require(receipt.admitted and p.replay(receipt.payload["steps"][0]["x"]), name)
        rows[name] = receipt.evals_used
    return rows


if __name__ == "__main__":
    print(run())
