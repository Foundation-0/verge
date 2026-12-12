"""Executable fixed-period F3 certificates, including the alternating trial."""

from __future__ import annotations

from dataclasses import asdict
from fractions import Fraction as Q
from itertools import combinations, product
import json

from verge.exact import require
from verge.lakatos import exact_det, lagrange_poly, poly_eval_1d, primitive_int_vec, quad_eval
from verge.periodic import Bar, Cell, bloch, quotient, supercell
from verge.stability import STABLE, UNSTABLE, critical_stiffness, restrict


def f3() -> Cell:
    """Octahedral motif with pitch 2, intra bars, cross bars and pore ties."""
    axes = range(3)
    joints = tuple(product(axes, (-1, 1)))
    points = tuple(tuple(Q(3 * s, 5) if i == h else 0 for h in axes) for i, s in joints)
    periods = tuple(tuple(2 * int(i == h) for h in axes) for i in axes)
    bars = [Bar(2 * i + 1, 2 * i, tuple(int(i == h) for h in axes), -2) for i in axes]
    for a, b in combinations(range(6), 2):
        (i, s), (j, r) = joints[a], joints[b]
        if i != j:
            bars.append(Bar(a, b, (0, 0, 0), Q(5, 3)))
            shift = tuple(s * (h == i) - r * (h == j) for h in axes)
            bars.append(Bar(a, b, shift, 1))
    return Cell(points, periods, tuple(bars))


def alternating(a: int, b: int):
    """Return both cells in the translation gauge fixing the first joint."""
    return tuple(Q(sign * value - a if h == 0 else 0) for sign in (1, -1)
                 for value in (a, a, b, b, b, b) for h in range(3))[3:]


def third_basis(arrays):
    """Map real arrays A, B to the velocities A_i + s i sqrt(3) B_i."""
    return [tuple(Q((sign if part else 1) * a[3*i + h] if block == part else 0)
                  for block, i, sign, h in product(range(2), range(3), (-1, 1), range(3)))
            for part in range(2) for a in arrays]


def third_block(x):
    return third_basis([
        tuple(x[i] if i == j else 0 for i, j in product(range(3), repeat=2)),
        tuple(x[i] for i, j in product(range(3), repeat=2)),
        tuple(x[j] for i, j in product(range(3), repeat=2)),
    ])


def _polynomial(pencil, basis):
    # The restricted determinant has degree at most the dimension of the block.
    values = [(Q(k), exact_det(restrict(pencil.at(k), basis))) for k in range(len(basis) + 1)]
    coeffs = primitive_int_vec(lagrange_poly(values))
    return [int(a if coeffs[-1] > 0 else -a) for a in coeffs]


def report() -> dict:
    cell = f3()
    k = Q(39, 4)
    periods = {str(n): quotient(cell, (n,), ((1, 1, 1),)) for n in (2, 3, 4)}
    periods["4_layered"] = quotient(cell, (2, 2), ((1, 1, 0), (0, 0, 1)))
    periods["1"] = supercell(cell, (1, 1, 1))
    trial = alternating(12, 13)
    tangent = periods["2"].at(k)
    energy = quad_eval(tangent, trial)
    require(energy == Q(-1784, 15) and quad_eval(tangent, alternating(1, 1)) > 0,
            "unexpected trial energy")
    # The two nontrivial characters at order three are conjugate. The extra
    # characters of both four-cell quotients are already positive at zero.
    symbols = {n: bloch(cell, (Q(1, n),) * 3) for n in (2, 3)}
    bounds = {n: critical_stiffness(p, bracket_only=True) for n, p in symbols.items()}
    polynomials = {
        2: _polynomial(periods["2"], [alternating(1, 0), alternating(0, 1)]),
        3: _polynomial(symbols[3], third_block((1, -1, 0))),
    }
    for n, (lo, hi) in bounds.items():
        poly = polynomials[n]
        require(poly_eval_1d(poly, lo) < 0 < poly_eval_1d(poly, hi),
                "restricted root outside full-symbol bracket")
    results = {}
    for label, pencil in periods.items():
        mechanism = pencil.mechanisms()
        require(mechanism.verdict == STABLE, "nonpositive mechanism restriction")
        result = pencil.certify(k)
        row = dict(mechanisms=mechanism.inertia, verdict=result.verdict, **asdict(result))
        if label != "1":
            n = 3 if label == "3" else 2
            lo, hi = bounds[n]
            below, above = pencil.certify(lo), pencil.certify(hi)
            require(below.verdict == UNSTABLE and above.verdict == STABLE,
                    "critical bracket did not separate full supercell verdicts")
            row.update(bracket=[lo, hi], polynomial_ascending=polynomials[n],
                       below=asdict(below), above=asdict(above))
        results[label] = row
    return dict(stiffness=k, trial=trial, energy=energy, periods=results)


def main() -> None:
    print(json.dumps(report(), default=str, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
