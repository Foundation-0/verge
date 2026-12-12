"""Exact identification and fixed-step compilation of constant Lorentz generators."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import csv

AXES = range(4)
ETA = (-1, 1, 1, 1)
UNIT = tuple(tuple(Q(i == j) for j in AXES) for i in AXES)
HEADER = ["h", "u0", "u1", "u2", "u3", "U0", "U1", "U2", "U3"]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def metric(u, v):
    return dot(tuple(e * x for e, x in zip(ETA, u, strict=True)), v)


def mv(a, x):
    return tuple(dot(row, x) for row in a)


def transpose(a):
    return tuple(zip(*a, strict=True))


def product(a, b):
    return transpose(tuple(mv(a, col) for col in transpose(b)))


def combine(a, scale, b):
    return tuple(tuple(a[i][j] + scale * b[i][j] for j in AXES) for i in AXES)


def solve(a, b):
    """Exact RREF of A X = B. All excess observations are constraints."""
    rows = [[Q(v) for v in (*l, *r)] for l, r in zip(a, b, strict=True)]
    for i in AXES:
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            raise ValueError("ABSTAIN_LOW_SNR: rank below four")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[i]:
                rows[j] = [v - row[i] * w for v, w in zip(row, rows[i], strict=True)]
    if any(any(row) for row in rows[4:]):
        raise ValueError("FAULT_NONCONSERVATIVE: inconsistent field")
    return tuple(tuple(row[4:]) for row in rows[:4])


def cone(u):
    if len(u) != 4 or any(type(x) not in (Q, int) for x in u):
        raise ValueError("required exact 4-vector")
    if u[0] <= 0:
        raise ValueError("FAULT_PAST")
    shell = metric(u, u)
    if shell >= 0:
        raise ValueError("FAULT_NULL" if shell == 0 else "FAULT_SPACELIKE")
    if shell != -1:
        raise ValueError("FAULT_MASS")


def check_field(f):
    if any(ETA[i] * f[i][j] + ETA[j] * f[j][i] != 0 for i in AXES for j in AXES):
        raise ValueError("FAULT_NONCONSERVATIVE: generator is not metric-skew")


def discover(pairs):
    """Fit U-u = (h/2) F (U+u) without a field label or canonical frame."""
    a, b = [], []
    for h, u, v in pairs:
        if type(h) not in (Q, int) or h <= 0:
            raise ValueError("positive exact observation interval required")
        cone(u)
        cone(v)
        a.append(tuple(Q(h, 2) * (x + y) for x, y in zip(u, v, strict=True)))
        b.append(tuple(y - x for x, y in zip(u, v, strict=True)))
    f = transpose(solve(a, b))
    check_field(f)
    return f


def cayley(f, h):
    check_field(f)
    if type(h) not in (Q, int) or h <= 0:
        raise ValueError("positive exact step required")
    c = solve(combine(UNIT, -Q(h, 2), f), combine(UNIT, Q(h, 2), f))
    cols = transpose(c)
    if any(metric(cols[i], cols[j]) != ETA[i] * UNIT[i][j] for i in AXES for j in AXES):
        raise ValueError("non-isometric Cayley map")
    if c[0][0] < 1:
        raise ValueError("FAULT_PAST: map reverses time")
    midpoint = product(f, combine(c, 1, UNIT))
    if combine(UNIT, Q(h, 2), midpoint) != c:
        raise ValueError("invalid cleared midpoint residual")
    return c


def casimirs(f):
    electric = f[0][1:]
    magnetic = (f[2][3], f[3][1], f[1][2])
    return dot(magnetic, magnetic) - dot(electric, electric), dot(electric, magnetic)


def observations(path: Path):
    with path.open(encoding="ascii", newline="") as stream:
        rows = csv.reader(stream, strict=True)
        if next(rows, None) != HEADER:
            raise ValueError("expected " + ",".join(HEADER))
        for n, row in enumerate(rows, 1):
            if len(row) != 9 or n > 4096 or any(len(v) > 48 or
                    not set(v) <= set("0123456789-/") for v in row):
                raise ValueError("invalid rational observation")
            data = tuple(map(Q, row))
            yield data[0], data[1:5], data[5:]


def model_header(f, h):
    c = cayley(f, h)
    values = (h, *(x for m in (f, c) for row in m for x in row))
    denom = lcm(*(v.denominator for v in values))

    def scaled(x):
        z = Q(x) * denom
        if z.denominator != 1 or abs(z) > 2**28:
            raise ValueError("model exceeds certified integer envelope")
        return str(z.numerator)

    def matrix(m):
        return "{\n" + ",\n".join("        {" + ", ".join(map(scaled, r)) + "}"
                                    for r in m) + "\n    }"

    return ("#ifndef VG_MODEL_H\n#define VG_MODEL_H\n"
            "static const struct vg_model vg = {\n"
            f"    .denom = {scaled(1)}, .h = {scaled(h)},\n"
            f"    .f = {matrix(f)},\n    .c = {matrix(c)}\n"
            "};\n#endif\n")
