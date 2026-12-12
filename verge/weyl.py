"""Continuous interval-Weyl certificates for real rational Laurent blocks.

The C code is a search accelerator. A certificate is only a preorder string
of splits and leaves. Replay derives every phase, shift and pivot from the
input, including the number of semicircles needed to cover the torus.
"""

from __future__ import annotations

import ctypes as ct
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile

from verge.stability import STABLE, certify, rational


@lru_cache(maxsize=1)
def load_engine():
    """Build once per process, outside the checkout, with a strict C11 compiler."""
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp) / "weyl.so"
        subprocess.run(["cc", "-std=c11", "-O3", "-pedantic", "-Wall", "-Wextra", "-Werror",
                        "-fPIC", "-shared", str(Path(__file__).with_suffix(".c")),
                        "-lm", "-o", str(lib)], check=True)
        fn = ct.CDLL(str(lib)).verge_cover
    fn.restype = ct.c_int
    fn.argtypes = [ct.c_int, ct.c_int, ct.c_int, ct.POINTER(ct.c_int), ct.POINTER(ct.c_double),
                   ct.c_int, ct.c_int, ct.POINTER(ct.c_ubyte), ct.POINTER(ct.c_double)]
    return fn


def _terms(coeffs):
    if not coeffs:
        raise ValueError("empty Fourier symbol")
    d = len(next(iter(coeffs)))
    origin = (0,) * d
    n = len(coeffs.get(origin, ()))
    if not 1 <= d <= 3 or not 1 <= n <= 32 or len(coeffs) > 8191:
        raise ValueError("expected 1..3 periods, order 1..32 and at most 4095 pairs")
    blocks = {}
    for r, block in coeffs.items():
        if len(r) != d or any(type(i) is not int or abs(i) > 64 for i in r):
            raise ValueError("invalid Fourier index")
        if len(block) != n or any(len(row) != n for row in block):
            raise ValueError("inconsistent block shapes")
        blocks[r] = tuple(tuple(map(rational, row)) for row in block)
    for r, block in blocks.items():
        if blocks.get(tuple(-i for i in r)) != tuple(zip(*block)):
            raise ValueError("missing transpose at opposite frequency")
    return [(r, blocks[r]) for r in sorted(blocks) if r >= origin]


def _units(chart, center):
    pairs = []
    for j, t in enumerate(center):
        x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        if j == 0:
            x, y = -y, x
        elif chart & (1 << (j-1)):
            x, y = -x, -y
        pairs.append((x, y))
    return tuple(pairs)


def _phase(units, r):
    a, b = 1, 0
    for (x, y), s in zip(units, r, strict=True):
        if s < 0:
            y = -y
        for _ in range(abs(s)):
            a, b = a*x-b*y, a*y+b*x
    return a, b


def _norm(rows):
    return max(sum(map(abs, row)) for row in rows)


class Weyl:
    """Compile a symbol once. Search in either C or exact Python, replay in Q."""

    def __init__(self, coeffs):
        self.terms = _terms(coeffs)
        origin, constant = self.terms[0]
        self.d, self.n = len(origin), len(constant)
        self.charts = 1 << (self.d-1)
        self.harmonics = []
        scale = 1 + _norm(constant)
        for r, block in self.terms[1:]:
            a = tuple(tuple(x+y for x, y in zip(row, col)) for row, col in zip(block, zip(*block)))
            b = tuple(tuple(x-y for x, y in zip(row, col)) for row, col in zip(block, zip(*block)))
            norm = _norm(tuple(u+v for u, v in zip(a, b)))
            self.harmonics.append((r, a, b, norm))
            scale += norm
        self.slack = (len(self.terms) + 2*self.n)*scale / (1 << 38)

    def enclosure(self, chart, center, half):
        """Return the realified center matrix and a rational spectral radius.

        Coordinates in [-1,1] parameterize unit semicircles. The first
        derivative is summed before taking norms to retain cancellations.
        """
        n, d = self.n, self.d
        center, half = tuple(map(rational, center)), tuple(map(rational, half))
        if (type(chart) is not int or not 0 <= chart < self.charts
                or len(center) != d or len(half) != d
                or any(h < 0 or abs(c)+h > 1 for c, h in zip(center, half))):
            raise ValueError("invalid semicircle box")
        units = _units(chart, center)
        constant = self.terms[0][1]
        rows = [list(row) + [0]*n for row in constant]
        gradient = [[[0]*(2*n) for _ in range(n)] for _ in range(d)]
        delta = Q(0)
        for r, a, b, norm in self.harmonics:
            x, y = _phase(units, r)
            radius = 2*sum(abs(s)*h for s, h in zip(r, half))
            delta += norm*radius**2 / 2
            for i in range(n):
                for j in range(n):
                    u, v = a[i][j], b[i][j]
                    rows[i][j] += x*u
                    rows[i][j+n] -= y*v
                    for g, s in zip(gradient, r):
                        g[i][j] -= s*y*u
                        g[i][j+n] -= s*x*v
        delta += 2*sum(h*_norm(g) for h, g in zip(half, gradient))
        matrix = rows + [[-x for x in row[n:]] + row[:n] for row in rows]
        return matrix, delta

    def _check(self, chart, center, half):
        # Scalar symbols have two identical 1x1 Sylvester pivots.
        if self.d == self.n == 1:
            x, y = _units(chart, center)[0]
            value = self.terms[0][1][0][0]
            derivative = curvature = 0
            for (r,), a, _, norm in self.harmonics:
                if r == 1:
                    c, s = x, y
                elif r == 2:
                    c, s = x*x-y*y, 2*x*y
                else:
                    c, s = _phase(((x, y),), (r,))
                value += a[0][0]*c
                derivative -= r*a[0][0]*s
                curvature += norm*r*r
            h = 2*half[0]
            delta = h*(abs(derivative) + h*curvature/2)
            return -1 if value <= 0 else int(value > delta + self.slack)
        matrix, delta = self.enclosure(chart, center, half)
        for i, row in enumerate(matrix):
            row[i] -= delta + self.slack
        if certify(matrix).verdict == STABLE:
            return 1
        for i, row in enumerate(matrix):
            row[i] += delta + self.slack
        return 0 if certify(matrix).verdict == STABLE else -1

    def _walk(self, tree, depth, budget):
        # With an input tree only leaves need evaluation. An empty, partial,
        # overlong or malformed forest must never pass.
        center, half = [Q(0)]*self.d, [Q(1)]*self.d
        out = bytearray()
        position = 0
        sample = None

        def visit(level):
            nonlocal position, sample
            if position >= budget:
                return False
            position += 1
            if tree is None:
                status = self._check(chart, center, half)
                if status < 0:
                    sample = _units(chart, center)
                    return False
                split = 1-status
                out.append(split)
            else:
                split = tree[position-1]
                if split == 0:
                    return self._check(chart, center, half) == 1
            if not split:
                return True
            if split != 1 or level >= depth:
                return False
            j = level % self.d
            prev = center[j]
            half[j] /= 2
            center[j] = prev-half[j]
            left = visit(level+1)
            if sample or (tree is not None and not left):
                return False
            center[j] = prev+half[j]
            right = visit(level+1)
            center[j] = prev
            half[j] *= 2
            return left and right

        complete = True
        for chart in range(self.charts):
            if not visit(0):
                if tree is not None:
                    return False
                if sample:
                    return sample
                complete = False
        if tree is not None:
            return position == len(tree)
        return bytes(out) if complete else None

    def replay(self, tree: bytes) -> bool:
        return type(tree) is bytes and self._walk(tree, 48, len(tree))

    def search(self, *, engine="c", depth=40, budget=65536):
        """Propose tree bytes, rational unit pairs at a suspect point, or None.

        C proposals always require independent replay before use.
        """
        if type(depth) is not int or not 0 <= depth <= 48 or type(budget) is not int or not (
                1 <= budget <= 1 << 24):
            raise ValueError("invalid search limits")
        if engine == "python":
            return self._walk(None, depth, budget)
        if engine != "c":
            raise ValueError("expected c or python")
        m, d, n = len(self.terms), self.d, self.n
        shifts = (ct.c_int * (m*d))(*(j for r, _ in self.terms for j in r))
        blocks = (ct.c_double * (m*n*n))(*(x for _, b in self.terms for row in b for x in row))
        out, sample = (ct.c_ubyte * budget)(), (ct.c_double * (d+1))()
        used = load_engine()(d, n, m, shifts, blocks, depth, budget, out, sample)
        if used == 0:
            return _units(int(sample[0]), tuple(map(Q, sample[1:])))
        return bytes(out[:used]) if used > 0 else None

    def sample(self, units):
        """Compute exact inertia and a rational direction at any rational phase."""
        if len(units) != self.d or any(rational(x)**2 + rational(y)**2 != 1 for x, y in units):
            raise ValueError("expected a rational unit point for each axis")
        n = self.n
        rows = [list(row) + [0]*n for row in self.terms[0][1]]
        for r, a, b, _ in self.harmonics:
            x, y = _phase(units, r)
            for i in range(n):
                for j in range(n):
                    rows[i][j] += x*a[i][j]
                    rows[i][j+n] -= y*b[i][j]
        return certify(rows + [[-x for x in row[n:]] + row[:n] for row in rows])
