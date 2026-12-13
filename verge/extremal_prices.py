"""Exact LP and monotone LCP certificates with a signed price market.

A finite pool of bids predicts a basis. Inaccurate predictions only cost
pivots. The verifiers need neither prices nor the solver's pivot history.
"""

from __future__ import annotations

import ctypes as ct
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
from pathlib import Path
import subprocess
import tempfile

from verge.exact import require
from verge.stability import Matrix, Vector, certify, rational


@dataclass(frozen=True)
class LP:
    """Optimal (x,y), infeasible (u), or unbounded (x,ray)."""

    x: Vector = ()
    y: Vector = ()
    u: Vector = ()
    ray: Vector = ()


@dataclass(frozen=True)
class LCP:
    """Complementary (z,w) or infeasible (u)."""

    z: Vector = ()
    w: Vector = ()
    u: Vector = ()


def _data(rows, rhs, costs=None):
    a = tuple(tuple(map(rational, row)) for row in rows)
    b = tuple(map(rational, rhs))
    c = None if costs is None else tuple(map(rational, costs))
    n = len(b) if c is None else len(c)
    if (not b or not n or len(a) != len(b) or any(len(row) != n for row in a)
            or max(n, len(b)) > 512):
        raise ValueError("inconsistent or unsupported dimensions")
    if c is None:
        symmetric = tuple(tuple(x+y for x, y in zip(row, col)) for row, col in zip(a, zip(*a)))
        if certify(symmetric).inertia[2]:
            raise ValueError("expected a monotone LCP")
    return a, b, c


@lru_cache(maxsize=1)
def load_engine():
    """Build the integer market and dot-product kernels outside the checkout."""
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp) / "prices.so"
        subprocess.run(["cc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                        "-fPIC", "-shared", str(Path(__file__).with_name("prices.c")),
                        "-o", str(lib)], check=True)
        engine = ct.CDLL(str(lib))
    engine.verge_market.argtypes = [ct.c_int, ct.POINTER(ct.c_uint64),
                                    ct.POINTER(ct.c_int), ct.POINTER(ct.c_int)]
    engine.verge_dot.argtypes = [ct.c_int, ct.c_int, ct.POINTER(ct.c_int32),
                                 ct.POINTER(ct.c_int32)]
    return engine


def _integers(row):
    scale = lcm(*(x.denominator for x in row))
    return [x.numerator * (scale // x.denominator) for x in row]


def _dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True) if x and y), Q(0))


def _sign(a, b, native):
    if native:
        left, right = _integers(a), _integers(b)
        bits = max(x.bit_length() for x in left + right)
        width = max(1, (bits + 29)//30)
        if width <= 64:
            def pack(values):
                return (ct.c_int32 * (len(a)*width))(*(
                    (1 if x >= 0 else -1) * ((abs(x) >> (30*j)) & ((1 << 30)-1))
                    for x in values for j in range(width)))

            sign = load_engine().verge_dot(len(a), width, pack(left), pack(right))
            require(-1 <= sign <= 1, "invalid native dot product")
            return sign
    value = _dot(a, b)
    return (value > 0) - (value < 0)


def _valid(v, n):
    return type(v) is tuple and len(v) == n and all(type(x) in (int, Q) for x in v)


def verify_lp(A, b, c, cert: LP, *, native=False) -> bool:
    """Check all signs, equalities and the duality gap on the original data."""
    if type(cert) is not LP or c is None:
        return False
    try:
        a, b, c = _data(A, b, c)
    except (ValueError, TypeError):
        return False
    x, y, u, ray = cert.x, cert.y, cert.u, cert.ray
    m, n = len(b), len(c)
    if not all(type(v) is tuple for v in (x, y, u, ray)):
        return False
    if u:
        return (not (x or y or ray) and _valid(u, m) and _sign(b, u, native) > 0
                and all(_sign(col, u, native) <= 0 for col in zip(*a)))
    if (not _valid(x, n) or min(x) < 0
            or any(_sign(row + (-r,), x + (1,), native) for row, r in zip(a, b))):
        return False
    if ray:
        return (not y and _valid(ray, n) and min(ray) >= 0 and _sign(c, ray, native) < 0
                and all(_sign(row, ray, native) == 0 for row in a))
    return (_valid(y, m) and all(_sign(col + (-r,), y + (1,), native) <= 0
                                for col, r in zip(zip(*a), c))
            and _sign(c + tuple(-r for r in b), x + y, native) == 0)


def verify_lcp(M, q, cert: LCP, *, native=False) -> bool:
    """Check monotonicity and either all complementary pairs or a separator."""
    if type(cert) is not LCP:
        return False
    try:
        matrix, q, _ = _data(M, q)
    except (ValueError, TypeError):
        return False
    z, w, u = cert.z, cert.w, cert.u
    n = len(q)
    if not all(type(v) is tuple for v in (z, w, u)):
        return False
    if u:
        return (not (z or w) and _valid(u, n) and min(u) >= 0 and _sign(q, u, native) < 0
                and all(_sign(col, u, native) <= 0 for col in zip(*matrix)))
    return (_valid(z, n) and _valid(w, n) and min(z + w) >= 0
            and all(not (s and t) for s, t in zip(z, w))
            and all(_sign(row + (r-t,), z + (1,), native) == 0
                    for row, r, t in zip(matrix, q, w)))


def _power(exponent):
    return Q(1 << exponent) if exponent >= 0 else Q(1, 1 << -exponent)


def _order(row):
    """Floor of log2 of the largest magnitude, or zero on an empty support."""
    x = max(map(abs, row))
    if not x:
        return 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    return e - (x < _power(e))


def _mul(x, y):
    return tuple(a*b for a, b in zip(x, y, strict=True))


def _scale(a, left, right):
    return tuple(tuple(l*x*r for x, r in zip(row, right)) for l, row in zip(left, a))


def _market(matrix, bias):
    """Price by Jacobi signs at dyadic trial coordinates 2**(price-4).

    For coordinate i the sign is that of bias_i - sum_{j!=i} H_ij x_j.
    Row clearing makes all probes integer operations, even for tiny gaps.
    """
    n = len(bias)
    probes = [_integers((r,) + tuple(-x if i != j else 0 for j, x in enumerate(row)))
              for i, (r, row) in enumerate(zip(bias, matrix))]
    # Eight singleton hypotheses per coordinate, eta=1/2. Choose the first
    # odd k with (3/2)^k > (8n)^2, without floating point logarithms.
    rounds = 1
    while 3**rounds <= (8*n)**2 << rounds:
        rounds += 2
    market = load_engine().verge_market
    wealth = (ct.c_uint64 * (8*n))(*([1]*(8*n)))
    prices = (ct.c_int * n)()
    history = []
    for _ in range(rounds):
        require(market(n, wealth, prices, None), "invalid market state")
        history.append(tuple(prices))
        trial = [256] + [1 << (p+4) for p in prices]
        labels = (ct.c_int * n)(*(1 if sum(a*b for a, b in zip(row, trial)) > 0 else -1
                                  for row in probes))
        require(market(n, wealth, prices, labels), "market gain exceeded zero")
    return tuple(sorted(col)[rounds//2] for col in zip(*history))


def _pivot(table, basis, i, j):
    row = table[i]
    pivot = row[j]
    table[i] = [x/pivot for x in row]
    for k, other in enumerate(table):
        if k != i and other[j]:
            multiplier = other[j]
            table[k] = [a - multiplier*b for a, b in zip(other, table[i])]
    basis[i], outgoing = j, basis[i]
    return outgoing


def _point(table, basis, n, entering=None):
    """Read a basic point, or the direction increasing one nonbasic variable."""
    x = [Q(0)]*n
    if entering is not None and entering < n:
        x[entering] = Q(1)
    for row, j in zip(table, basis):
        if j < n:
            x[j] = row[-1] if entering is None else -row[entering]
    return tuple(x)


def _simplex(a, b, c, priority):
    """Two-phase simplex. Use the same total order for both Bland ties."""
    m, n = len(b), len(c)
    signs = tuple(-1 if r < 0 else 1 for r in b)
    initial = [[s*x for x in row] + [Q(i == k) for k in range(m)] + [abs(r)]
               for i, (s, row, r) in enumerate(zip(signs, a, b))]
    artificials = list(range(n, n+m))
    table, basis = initial.copy(), artificials.copy()
    order = list(range(n)) if priority is None else sorted(range(n), key=lambda j: -priority[j])
    rank = {j: i for i, j in enumerate(order + artificials)}

    def optimize(cost, allowed):
        while True:
            basic = tuple(cost[j] for j in basis)
            j = next((k for k in allowed if k not in basis and
                      cost[k] < _dot(basic, (row[k] for row in table))), None)
            if j is None:
                # Artificial columns track the inverse row operations.
                return tuple(s*_dot(basic, (row[k] for row in table))
                             for s, k in zip(signs, artificials)), None
            i = min((i for i, row in enumerate(table) if row[j] > 0),
                    key=lambda i: (table[i][-1]/table[i][j], rank[basis[i]]), default=None)
            if i is None:
                return (), j
            _pivot(table, basis, i, j)

    if priority is not None:
        # Try a basis from the price order before introducing artificial costs.
        for j in order:
            i = next((k for k, row in enumerate(table) if basis[k] >= n and row[j]), None)
            if i is not None:
                _pivot(table, basis, i, j)
        if any(row[-1] < 0 for row in table):
            table, basis = initial.copy(), artificials.copy()
    if any(j >= n for j in basis):
        u, entering = optimize((Q(0),)*n + (Q(1),)*m, order + artificials)
        require(entering is None, "unbounded phase one")
        if _dot(b, u) > 0:
            return LP(u=u)
        for i in reversed(range(len(table))):
            if basis[i] >= n:
                j = next((k for k in order if table[i][k]), None)
                if j is None:  # A redundant equality in the transformed system.
                    table.pop(i)
                    basis.pop(i)
                else:
                    _pivot(table, basis, i, j)
    y, entering = optimize(c, order)
    x = _point(table, basis, n)
    if entering is None:
        return LP(x=x, y=y)
    return LP(x=x, ray=_point(table, basis, n, entering))


def solve_lp(A: Matrix, b: Vector, c: Vector, *, scaled=True) -> LP:
    """Minimize c.x subject to Ax=b, x>=0. Accept only integers and Fractions."""
    if c is None:
        raise ValueError("missing cost vector")
    a, b, c = _data(A, b, c)
    if not scaled:
        result = _simplex(a, b, c, None)
    else:
        # Balance columns, then rows with their loads, then columns again.
        d = tuple(_power(-_order(col)) for col in zip(*a))
        r = tuple(_power(-_order(_mul(row, d) + (load,))) for row, load in zip(a, b))
        d = tuple(_power(-_order(_mul(col, r))) for col in zip(*a))
        h = _power(-_order(_mul(c, d)))
        matrix, rhs = _scale(a, r, d), _mul(b, r)
        cost = tuple(h*x for x in _mul(c, d))
        cols = tuple(zip(*matrix))
        normal = tuple(tuple(_dot(x, y) for x in cols) for y in cols)
        bias = tuple(_dot(col, rhs) - price for col, price in zip(cols, cost))
        prices = _market(normal, bias)
        d = _mul(d, tuple(map(_power, prices)))
        solution = _simplex(_scale(a, r, d), rhs, tuple(h*x for x in _mul(c, d)), prices)
        result = LP(x=_mul(solution.x, d) if solution.x else (),
                    y=tuple(x/h for x in _mul(solution.y, r)) if solution.y else (),
                    u=_mul(solution.u, r) if solution.u else (),
                    ray=_mul(solution.ray, d) if solution.ray else ())
    require(verify_lp(a, b, c, result), "invalid LP certificate")
    return result


def _lemke(matrix, q, prices):
    """Try the market support, then pivot with a lexicographic RHS perturbation."""
    n = len(q)
    initial = [[Q(i == j) for j in range(n)] + [-x for x in row] + [Q(-1), r]
               for i, (row, r) in enumerate(zip(matrix, q))]
    table, basis = initial.copy(), list(range(n))

    def solution():
        point = _point(table, basis, 2*n)
        return LCP(z=point[n:], w=point[:n])

    if prices is not None:
        for i, price in enumerate(prices):
            if price > 0:
                if not table[i][n+i]:
                    break
                _pivot(table, basis, i, n+i)
        else:
            if all(row[-1] >= 0 for row in table):
                return solution()
        table, basis = initial.copy(), list(range(n))
    if min(q) >= 0:
        return solution()
    # Tableau columns for w encode the coefficients of epsilon, epsilon², ...
    i = min(range(n), key=lambda k: (q[k], -k))
    dropped = _pivot(table, basis, i, 2*n)
    while dropped != 2*n:
        j = (dropped+n) % (2*n)
        i = min((k for k, row in enumerate(table) if row[j] > 0),
                key=lambda k: tuple(x/table[k][j] for x in [table[k][-1]] + table[k][:n]),
                default=None)
        if i is None:
            if not table[basis.index(2*n)][-1]:
                return solution()
            # On a secondary ray monotonicity forces the artificial
            # direction to vanish. Its z direction separates the system.
            return LCP(u=_point(table, basis, 2*n, j)[n:])
        dropped = _pivot(table, basis, i, j)
    return solution()


def solve_lcp(M: Matrix, q: Vector, *, scaled=True) -> LCP:
    """Solve z >= 0, w=Mz+q >= 0, z.w=0 for a monotone rational M."""
    matrix, q, _ = _data(M, q)
    if not scaled:
        result = _lemke(matrix, q, None)
    else:
        # Symmetric equilibration preserves monotonicity and complementarity.
        d = (Q(1),)*len(q)
        for _ in range(6):
            adjustment = tuple(_power(-(_order(row)//2)) for row in _scale(matrix, d, d))
            if all(x == 1 for x in adjustment):
                break
            d = _mul(d, adjustment)
        h = _power(-_order(_mul(q, d)))
        prices = _market(_scale(matrix, d, d), tuple(-h*x for x in _mul(q, d)))
        d = _mul(d, tuple(map(_power, prices)))
        solution = _lemke(_scale(matrix, d, d), tuple(h*x for x in _mul(q, d)), prices)
        result = LCP(z=tuple(x/h for x in _mul(solution.z, d)) if solution.z else (),
                     w=tuple(x/(h*r) for x, r in zip(solution.w, d)),
                     u=_mul(solution.u, d) if solution.u else ())
    require(verify_lcp(matrix, q, result), "invalid LCP certificate")
    return result
