"""Independent exact checks, including the signature obstructions and a 100k induction."""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lorentz as l

F = ((0, 0, Q(-3, 4), 0), (0, 0, Q(-5, 4), 0), (Q(-3, 4), Q(5, 4), 0, 0), (0, 0, 0, 0))
U = (Q(3, 2), Q(1, 2), 0, 1)
ZERO = (0, 0, 0, 0)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def reject(fragment, function, *args):
    try:
        function(*args)
    except ValueError as exc:
        require(fragment in str(exc), str(exc))
    else:
        raise RuntimeError("missing rejection " + fragment)


def obstructions():
    rest, dx = (3, 0, 0, 0), (0, 2, 0, 0)
    gram = l.metric(rest, rest)*l.metric(dx, dx) - l.metric(rest, dx)**2
    require(gram == -36, "negative determinant was clamped")
    for k in (1, 2, 10**40):
        ray = (k, 0, 0, k)
        r = l.metric(ray, ray)
        require(r == 0 and ray != ZERO, "null ray")
        for a, b in ((1, 2), (Q(7, 5), Q(3, 2))):
            require(a*r + b*r*r == 0, "stiffness blindness")
        reject("FAULT_NULL", l.cone, ray)
    reject("FAULT_PAST", l.cone, (-1, 0, 0, 0))
    reject("FAULT_SPACELIKE", l.cone, (1, 1, Q(1, 10**60), 0))
    reject("FAULT_MASS", l.cone, (1 + Q(1, 10**60), 0, 0, 0))
    reject("exact 4-vector", l.cone, (1.0, 0, 0, 0))
    return gram


def induction():
    # Conjugate the exact quarter-turn (x,y) -> (-y,x) by a beta=3/5 boost.
    def boost(sign):
        a, b = Q(5, 4), sign*Q(3, 4)
        return ((a, b, 0, 0), (b, a, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))

    turn = ((1, 0, 0, 0), (0, 0, -1, 0), (0, 1, 0, 0), (0, 0, 0, 1))
    c = l.product(boost(1), l.product(turn, boost(-1)))
    require(l.cayley(F, Q(2)) == c, "boosted rotation")
    pure = l.product(boost(-1), l.product(F, boost(1)))
    require(l.casimirs(pure) == l.casimirs(F) == (1, 0), "EM invariants")
    x, u = ZERO, U
    for _ in range(4):
        v = l.mv(c, u)
        dx = tuple(i+j for i, j in zip(u, v))
        x = tuple(i+j for i, j in zip(x, dx))
        l.cone(v)
        fu = l.mv(F, v)
        require(l.metric(fu, fu) == Q(1, 4), "particle Casimir")
        require(dx[0] > 0 and l.metric(dx, dx) < 0 and l.metric(u, v) < 0, "worldline")
        require(tuple(a-b for a, b in zip(v, l.mv(F, x))) == U, "translation charges")
        u = v
    require(u == U and l.mv(F, x) == ZERO, "four-step induction")
    end = [int(a * 25000) for a in x]
    require(x == (15, 9, 0, 8) and end == [375000, 225000, 0, 200000], "period offset")
    return end


def symplectic(f, h):
    # Pull back d x^i wedge d p_i to (x,u) using the triangular gauge.
    c = l.cayley(f, h)
    dx = tuple(tuple(h*(a+b)/2 for a, b in zip(i, j)) for i, j in zip(c, l.UNIT))
    zero = (ZERO,)*4
    g = tuple(tuple(e*x for x in row) for row, e in zip(l.UNIT, l.ETA))
    neg_g = tuple(tuple(-v for v in row) for row in g)

    def block(a, b, c, d):
        return tuple(i+j for i, j in zip(a+c, b+d))

    w = block(l.product(neg_g, f), g, neg_g, zero)
    step = block(l.UNIT, dx, zero, c)
    require(l.product(l.transpose(step), l.product(w, step)) == w, "symplectic form")


def main():
    data = list(l.observations(Path(__file__).resolve().parent / "examples/pairs.csv"))
    require(l.discover(data[::-1]) == F, "blind fit")
    require(l.discover(data[:6]) == F, "held-out fit")
    for h, u, v in data:
        require(l.mv(l.cayley(F, h), u) == v, "unseen prediction")
    reject("rank", l.discover, data[:2]*4)
    reject("inconsistent", l.discover, data + [(Q(1), U, U)])
    reject("positive", l.discover, [(0, U, U)])
    reject("positive", l.cayley, F, -1)
    reject("metric-skew", l.check_field, l.UNIT)
    reject("envelope", l.model_header, F, Q(1, 2**40))
    boost = ((0, 1, 0, 0), (1, 0, 0, 0), ZERO, ZERO)
    reject("rank", l.cayley, boost, 2)
    reject("FAULT_PAST", l.cayley, boost, 3)
    dense = ((0, 1, 2, -1), (1, 0, 3, -2), (2, -3, 0, 1), (-1, 2, -1, 0))
    c = l.cayley(dense, Q(1, 10))
    require(l.discover([(Q(1, 10), u, l.mv(c, u)) for _, u, _ in data]) == dense,
            "dense E and B fit")
    require(l.casimirs(dense) == (8, 2), "nonzero pseudoscalar")
    require(l.mv(l.cayley(ZERO_FIELD, Q(1)), U) == U, "zero field")
    for field, h in [(F, Q(2)), (F, Q(1, 8)), (boost, Q(1)), (dense, Q(1, 10))]:
        symplectic(field, h)
    print(json.dumps({"symplectic_tests": 4, "gram_det": obstructions(), "null_rays": 3,
                      "em_fields": 3, "induction_end_x": induction()}, sort_keys=True))


ZERO_FIELD = (ZERO,)*4
if __name__ == "__main__":
    main()
