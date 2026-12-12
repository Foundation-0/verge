"""Exact inertia, phase decomposition and F3 boundary regressions."""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge.exact import require
from verge.f3 import f3, report, third_basis, third_block
from verge.lakatos import poly_eval_1d, quad_eval
from verge.lattices import reentrant, triangular
from verge.periodic import Bar, Cell, bloch, scan, supercell
from verge.stability import (
    MARGINAL, STABLE, UNSTABLE, Pencil, certify, critical_stiffness, restrict, witness_energy,
)


def rejects(function, *args):
    try:
        function(*args)
    except (ValueError, TypeError):
        return
    raise RuntimeError(f"accepted malformed input to {function.__name__}")


def inertia_checks():
    # Congruence by a unit triangular matrix preserves every planted sign.
    basis = ((1, Q(2, 7), -1, 0), (0, 1, 0, -3), (0, 0, 1, 2), (0, 0, 0, 1))
    for signs in product((-1, 0, 1), repeat=4):
        matrix = [[sum(s * v[i] * v[j] for s, v in zip(signs, basis))
                   for j in range(4)] for i in range(4)]
        result = certify(matrix)
        require(result.inertia == tuple(signs.count(s) for s in (1, 0, -1)), "congruence")
        if -1 in signs:
            require(result.energy == quad_eval(matrix, result.witness) < 0, "witness")
        else:
            require(result.witness is None and result.energy is None, "spurious witness")
    plane = certify([[0, -2, 0], [-2, 0, 0], [0, 0, 0]])
    require(plane.inertia == (1, 1, 1) and plane.verdict == UNSTABLE, "hyperbolic plane")
    require(witness_energy([(0, 1, -2), (1, 0, -2)], plane.witness) == plane.energy < 0,
            "sparse replay")
    require(certify([[0, 1, 2], [1, 0, -1], [2, -1, 0]]).inertia == (2, 0, 1), "pair Schur")
    tiny = Q(1, 10**100)
    for sign, label in ((-1, UNSTABLE), (0, MARGINAL), (1, STABLE)):
        require(certify([[1, 1], [1, 1 + sign*tiny]]).verdict == label, "near singular")
    rejects(certify, [[0, 1], [2, 0]])
    rejects(certify, [[1, 0]])
    rejects(certify, [[float(1)]])
    rejects(certify, [[True]])


def boundary_checks():
    # Strictly positive on the free mechanism but coupled to a compliant DOF.
    m = [[1, 0], [0, 0]]
    pencil = Pencil(m, [[0, 2], [2, 3]])
    require(pencil.mechanisms().inertia == (1, 0, 0), "mechanism")
    require(critical_stiffness(pencil) == (Q(4, 3),) * 2, "non-dyadic threshold")
    require(pencil.certify(Q(4, 3)).verdict == MARGINAL, "boundary nullity")
    root = Q(17, 10**22 + 1)
    require(critical_stiffness(Pencil([[1]], [[-root]])) == (root, root), "large denominator")
    irrational = Pencil([[1, 0], [0, 1]], [[1, 1], [1, -1]])
    lo, hi = critical_stiffness(irrational)
    require(lo**2 < 2 < hi**2 and hi-lo < Q(1, 10**12), "irrational bracket")
    require(critical_stiffness(Pencil(m, [[0, 0], [0, 1]])) == (0, 0), "zero boundary")
    bad = Pencil(m, [[2, 1], [1, -1]])
    result = bad.mechanisms()
    require(quad_eval(bad.at(100), result.witness) == result.energy < 0, "mechanism lift")
    rejects(critical_stiffness, bad)
    rejects(critical_stiffness, Pencil(m, [[0, 1], [1, 0]]))
    rejects(critical_stiffness, Pencil([[-1]], [[1]]))


def periodic_checks():
    # Two supports can sustain reactions. A free imbalance must fail closed.
    points = ((0, 0), (2, 0))
    bars = (Bar(0, 1, (), -1, 3),)
    rejects(Cell, points, (), bars)
    supported = Cell(points, (), bars, (0, 1, 2))
    require(supercell(supported, ()).certify(5).inertia == (0, 0, 1), "support reaction")
    free = Cell(points, (), (Bar(0, 1, (), 0, 3),))
    require(supercell(free, ()).at(2) == ((24, 0), (0, 0)), "bar weight and length")
    rejects(Cell, points, (), (Bar(0, 1, (), 0, 0),))
    rejects(Cell, points, (), (Bar(0, 0, (), 0),))
    rejects(Cell, points, ((1, 2), (2, 4)), bars)
    cell = reentrant(Q(8, 5), Q(8, 7))
    k = Q(6, 13)
    rejects(bloch, cell, (Q(1, 5), 0))
    rejects(bloch, cell, ((0, 1), (1, 1)))
    rejects(supercell, cell, (1, 0))
    rejects(supercell, cell, (1,))
    phases = [(0, Q(1, n)) for n in (2, 3, 4)]
    result = scan(cell, k, shapes=((1, 2), (1, 3), (1, 4)), phases=phases)
    gamma = result.supercells[1, 1].inertia
    half, third, fourth = [result.sectors[q].inertia for q in phases]
    for n, pieces in [(2, [gamma, half]), (3, [gamma, third]), (4, [gamma, half, fourth])]:
        total = tuple(map(sum, zip(*pieces)))
        require(result.supercells[1, n].inertia == total, "real and complex sums")
    require(not half[2] and not third[2] and fourth[2] and result.verdict == UNSTABLE,
            "longer period regression")
    require(bloch(cell, ((1, 0), (0, 1))) == bloch(cell, phases[-1]), "phase coordinates")
    tri = triangular(Q(8, 5), Q(4, 7))
    point = ((Q(99, 101), Q(20, 101)), (Q(24, 25), Q(7, 25)))
    longer = scan(tri, Q(4, 13), shapes=((2, 2),), phases=(point,))
    require(longer.supercells[2, 2].verdict == STABLE and longer.sectors[point].inertia[2],
            "rational unit circle regression")


def third_order_checks():
    # Check both affine coefficients in the block decomposition from the derivation.
    symbol = bloch(f3(), (Q(1, 3),) * 3)
    rest = third_basis([(1, 0, 0, 0, 1, 0, 0, 0, 1), (1,) * 9,
                        (0, 1, -1, -1, 0, 1, 1, -1, 0)])
    first = third_block((1, -1, 0))
    basis = first + third_block((1, 1, -2)) + rest
    for matrix in (symbol.material, symbol.geometric):
        blocks = restrict(matrix, basis)
        for i, j in product(range(18), repeat=2):
            if i // 6 != j // 6:
                require(blocks[i][j] == 0, "third-turn block leakage")
            if i < 6 and j < 6:
                require(blocks[i+6][j+6] == 3 * blocks[i][j], "third-turn block scale")
    require(certify(restrict(symbol.at(1), rest)).inertia == (6, 0, 0), "third-turn complement")
    require(certify(restrict(symbol.at(2), first)).inertia == (6, 0, 0), "third-turn upper")


def f3_checks():
    data = report()
    require(data["energy"] == Q(-1784, 15), "alternating trial")
    rows = data["periods"]
    require(rows["1"]["inertia"] == (15, 0, 0), "primitive F3")
    require(rows["2"]["polynomial_ascending"] == [-5625, -6325, 696], "quadratic")
    require(rows["3"]["bracket"][1] < rows["2"]["bracket"][0], "odd period")
    poly = rows["3"]["polynomial_ascending"]
    require(len(poly) == 7 and all((x > 0) == (i >= 3) for i, x in enumerate(poly)),
            "one positive sextic root")
    require(poly[-1] % 13 and all(poly_eval_1d(poly, i) % 13 for i in range(13)),
            "sextic rational root obstruction")
    for key, size, modes, negatives in (("2", 33, 6, 3), ("3", 51, 3, 4),
                                       ("4", 69, 6, 3), ("4_layered", 69, 8, 3)):
        row = rows[key]
        lo, hi = row["bracket"]
        require(0 < hi - lo < Q(1, 10**12), "boundary width")
        require(row["mechanisms"] == (modes, 0, 0), "positive mechanism stress")
        require(row["below"]["inertia"] == (size-negatives, 0, negatives), "lower inertia")
        require(row["above"]["inertia"] == (size, 0, 0), "upper inertia")
        if key != "3":
            require(row["bracket"] == rows["2"]["bracket"], "even period")
            require(row["inertia"] == (size-3, 0, 3), "alternating buckling")
        else:
            require(row["inertia"] == (size, 0, 0), "odd period stability")
    for phase in ((0, 0, 0), (Q(1, 4),)*3, (0, 0, Q(1, 2)), (Q(1, 2), Q(1, 2), 0)):
        require(bloch(f3(), phase).certify(0).verdict == STABLE, "extra characters")
    # Independent replay of the two-cell witnesses directly on the oriented bars.
    cell = f3()
    for k, item in ((data["stiffness"], rows["2"]), (rows["2"]["bracket"][0], rows["2"]["below"])):
        v = (0, 0, 0) + item["witness"]
        total = Q(0)
        for c, bar in product((0, 1), cell.bars):
            other = (c + sum(bar.shift)) % 2
            dv = [v[18*other+3*bar.j+h] - v[18*c+3*bar.i+h] for h in range(3)]
            d = [cell.points[bar.j][h] + 2*bar.shift[h] - cell.points[bar.i][h] for h in range(3)]
            total += bar.stress * sum(x*x for x in dv) + k * sum(x*y for x, y in zip(d, dv))**2
        require(total == item["energy"] < 0, "direct bar replay")
    print(json.dumps(data, default=str, sort_keys=True))


if __name__ == "__main__":
    inertia_checks()
    boundary_checks()
    periodic_checks()
    third_order_checks()
    f3_checks()
