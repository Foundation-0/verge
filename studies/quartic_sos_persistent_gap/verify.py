"""Independent coefficient and moment checks over the integers and rationals."""

import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path


total = failures = 0


def check(cond, label):
    global total, failures
    total += 1
    if not cond:
        failures += 1
        print("FAILED", label)


def key(*words):
    return "".join(sorted("".join(words)))


class Poly(dict):
    """A sorted word is a monomial. The empty word is the unit."""

    def __add__(self, other):
        result = Poly(self)
        for word, coeff in poly(other).items():
            result[word] = result.get(word, 0) + coeff
            if not result[word]:
                del result[word]
        return result

    __radd__ = __add__

    def __mul__(self, other):
        result = Poly()
        for a, x in self.items():
            for b, y in poly(other).items():
                result = result + Poly({key(a, b): x*y})
        return result

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return poly(other) + (-1)*self

    def __pow__(self, n):
        result = poly(1)
        for _ in range(n):
            result *= self
        return result


def poly(x):
    if isinstance(x, Poly):
        return x
    return Poly({"": x}) if x else Poly()


def variables(names):
    return [Poly({c: 1}) for c in names]


def quartic(w, x, y, z):
    return w**4 + (x*y)**2 + (y*z)**2 + (z*x)**2 - 4*w*x*y*z


def pair(p, moments):
    return sum(c*moments.get(m, 0) for m, c in p.items())


def matrix(words, moments):
    return [[moments.get(key(a, b), 0) for b in words] for a in words]


def form(a, v):
    return sum(v[i]*c*v[j] for i, row in enumerate(a) for j, c in enumerate(row))


def ldl(a):
    n = len(a)
    low = [[F(i == j) for j in range(n)] for i in range(n)]
    pivots = []
    for j in range(n):
        def residual(i):
            return a[i][j] - sum(low[i][k]*low[j][k]*d for k, d in enumerate(pivots))

        pivot = F(residual(j))
        if pivot <= 0:
            return low, pivots + [pivot]
        for i in range(j+1, n):
            low[i][j] = residual(i)/pivot
        pivots.append(pivot)
    return low, pivots


def search():
    # For fixed a,c,d the smallest admissible b and largest e suffice
    # whenever the numerator is positive.
    for a in range(1, 6):
        for d in range(1, 6):
            for c in range(d, 25):
                b = max(d+1, 3*c*c//a - 2*d + 1)
                e = math.isqrt(c*d-1)
                yield F(4*e-a-3*d, a+3*b+6*c+6*d), (a, b, c, d, e)


def moment_table(params):
    a, b, c, d, e = params
    return {"wwww": a, "xxxx": b, "yyyy": b, "zzzz": b,
            "wwxx": c, "wwyy": c, "wwzz": c,
            "xxyy": d, "xxzz": d, "yyzz": d, "wxyz": e}


letters = "wxyz"
w, x, y, z = variables(letters)
radius = w*w + x*x + y*y + z*z
q = quartic(w, x, y, z)
absolute_terms = [(poly(1), w*w-x*y), (poly(1), z*(y-x)), (2*x*y, w-z)]
absolute = sum(weight*f*f for weight, f in absolute_terms)
check(all(c > 0 for weight, _ in absolute_terms for c in weight.values()),
      "nonnegative weights on magnitudes")
check(q == absolute, "absolute identity")
zeros = []
for bits in range(16):
    signs = [1-2*((bits >> i) & 1) for i in range(4)]
    signed = quartic(*(a*b for a, b in zip(signs, (w, x, y, z))))
    correction = 4-4*math.prod(signs)
    check(correction >= 0 and signed == absolute+correction*w*x*y*z, ("orthant", bits))
    if math.prod(signs) == 1:
        check(quartic(*signs) == 0 and sum(i*i for i in signs) == 4, signs)
        zeros.append(signs)

check(all(c > 0 and all(m.count(i) % 2 == 0 for i in letters)
          for m, c in (radius**2).items()) and
      all((radius**2)[i*4] == 1 for i in letters), "strict radial term")
slices = {
    "z=0": [w*w, x*y],
    "w=x": [x*x-y*z, x*(y-z)],
    "z=y": [w*w-y*y, y*(w-x), y*(w-x)],
}
for name, restriction in [("z=0", quartic(w, x, y, 0)),
                          ("w=x", quartic(x, x, y, z)),
                          ("z=y", quartic(w, x, y, y))]:
    check(restriction == sum(f*f for f in slices[name]), name)

threshold, params = max(search())
check(params == (5, 51, 10, 5, 7) and threshold == F(1, 31), "search")
eps = F(1, 32)
mom = moment_table(params)
basis = "ww xx yy zz wx wy wz xy xz yz".split()
mat = matrix(basis, mom)
low, pivots = ldl(mat)
check(len(pivots) == 10 and min(pivots) > 0, "strict pivots")
for i, m in enumerate(basis):
    for j, n in enumerate(basis):
        check(mat[i][j] == mat[j][i] == pair(Poly({key(m, n): 1}), mom),
              ("Hankel", i, j))
        check(mat[i][j] == sum(low[i][k]*low[j][k]*d for k, d in enumerate(pivots)),
              ("factorization", i, j))

v = variables("ABCDEFGHIJ")
a, b, c, d, e, f, g, h, i, j = v
t = b+c+d
factors = [a+2*t, t, b-c, b+c-2*d, e, f, g, 7*g+5*h, 7*f+5*i, 7*e+5*j]
weights = [150, 10, 690, 230, 6, 6, 6, 6, 6, 6]
check(min(weights) > 0 and 30*form(mat, v) ==
      sum(k*r*r for k, r in zip(weights, factors)), "integer squares")
norm = pair(radius**2, mom)
obj = pair(q, mom)
check(norm == 248 and obj == -8 and -F(obj, norm) == threshold, "separation")
perturbed = q+eps*radius**2
check(32*perturbed == 32*absolute+radius**2, "cleared positive margin")
check(pair(perturbed, mom) == F(-1, 4) and 0 < eps < threshold, "strict perturbation")


def lift(l):
    result = dict(l)
    result.update({m: pair(radius*Poly({m: 1}), l) for m in basis})
    result[""] = pair(radius**2, l)
    return result


u, = variables("U")
linear = variables("KLMN")
shifted = [r+u if k < 4 else r for k, r in enumerate(v)]
all_words = [""] + basis + list(letters)
quartics = sorted({key(m, n) for m in basis for n in basis})
check(len(quartics) == 35, "quartic dimension")
# Each expression is linear in l, so the dual basis covers every functional.
for word in quartics:
    l = {word: 1}
    lifted = lift(l)
    for m in all_words:
        check(pair((1-radius)*Poly({m: 1}), lifted) == 0, ("ideal", word, m))
    even = form(matrix([""]+basis, lifted), [u]+v)
    check(even == form(matrix(basis, l), shifted), ("shift", word))
    odd = sum(form(matrix([key(r, s) for s in letters], l), linear) for r in letters)
    check(form(matrix(all_words, lifted), [u]+v+linear) == even+odd, ("full lift", word))

sph = lift(mom)
full = matrix(all_words, sph)
kernel = [1]+[-1]*4+[0]*10
check(all(sum(c*d for c, d in zip(row, kernel)) == 0 for row in full), "sphere kernel")
minor = [row[1:] for row in full[1:]]
pd = ldl(minor)[1]
check(len(pd) == 14 and min(pd) > 0, "rank fourteen")
check(pair(q, sph) == obj and sph[""] == norm, "sphere gap")
check(form(matrix(list(letters), sph), linear) ==
      sum(k*r*r for k, r in zip([35, 71, 71, 71], linear)), "linear block")

cubics = [w**3-x*y*z]*3
for r, s, t in [(x, y, z), (y, z, x), (z, x, y)]:
    a, b, c = [r*m*m-w*s*t for m in (w, s, t)]
    cubics.extend([a, b, c, a-b, a-c, b+c])
check(3*radius*q == sum(r*r for r in cubics), "sextic squares")
sextic_roots = [f*F(1, 3) for f in cubics for _ in range(3)]
check(sum(f*f for f in sextic_roots) == radius*q,
      "rational sextic SOS")
r = x*x+y*y+z*z
cubic_terms = [x+y*z, y+z*x, z+x*y]*6 + [x*x-y*y, y*y-z*z, z*z-x*x]
proof = sum(f*f for f in cubic_terms)
check(proof == 36*(1+x*y*z)+(r-3)*(2*r+12), "cubic lower certificate")
point = {"x": -1, "y": 1, "z": 1}
check(sum(i*i for i in point.values()) == 3 and math.prod(point.values()) == -1,
      "cubic attainment")
gamma_squared = F(1, 3**3)
check(27*gamma_squared == 1, "unit cubic scaling")

unit = {m: F(c, norm) for m, c in sph.items()}
bound = pair(q, unit)
check(unit[""] == 1 and bound == F(-1, 31) < 0, "normalized dual bound")
for m in all_words:
    check(pair((1-radius)*Poly({m: 1}), unit) == 0, ("normalized ideal", m))
unit_zeros = [[F(i, 2) for i in signs] for signs in zeros]
check(len(unit_zeros) == 8 and all(quartic(*v) == 0 and sum(i*i for i in v) == 1
                                   for v in unit_zeros), "unit attainment")

# Increasing the mixed moment makes the wx,yz block indefinite.
bad = dict(mom, wxyz=8)
bad_pivots = ldl(matrix(basis, bad))[1]
check(bad_pivots[-1] < 0, "reject indefinite moment table")
# Reversing the mixed term would only reflect a coordinate. Flip w^4.
mutant = q-2*w**4
axis_value = pair(mutant, {"wwww": 1})
check(mutant != absolute and axis_value == -1, "reject sign mutation")

cert = {
    "positivity": {
        "Q_CL": q, "S_2": radius, "absolute_weight_root_pairs": absolute_terms,
        "orthant_correction_coefficients": [0, 8], "unit_zeros": unit_zeros,
        "epsilon": eps, "Q_eps": perturbed, "unit_minimum_Q_eps": eps,
    },
    "separation": {
        "basis": basis, "moments": mom, "matrix": mat,
        "ldl_lower": low, "ldl_pivots": pivots,
        "L_Q_CL": obj, "L_S_2_squared": norm, "L_Q_eps": pair(perturbed, mom),
        "epsilon_upper_exclusive": threshold,
    },
    "sphere": {
        "basis": all_words, "normalized_moments": unit, "kernel_vector": kernel,
        "unnormalized_nonconstant_pivots": pd, "rank": len(pd),
        "gamma_upper": bound, "minimum_Q_CL": 0,
    },
    "comparisons": {
        "ternary_square_roots": slices,
        "S_2_Q_CL": {"degree": 6, "verdict": "SOS",
                     "square_roots": sextic_roots},
        "xyz": {"degree": 4, "verdict": "exact", "unit_minimum_sign": -1,
                "unit_minimum_squared": gamma_squared, "scaled_radius_squared": 3,
                "scaled_minimizer": point, "scaled_square_roots": cubic_terms,
                "ideal_factor": 2*r+12},
        "negative_controls": {"invalid_wxyz": bad["wxyz"], "pivots": bad_pivots,
                              "sign_flip": mutant, "w_axis_value": axis_value},
    },
    "checks": {"total": total, "failures": failures},
}
print(f"total={total} failures={failures}")
if failures:
    raise SystemExit(1)
data = (json.dumps(cert, default=str, sort_keys=True, indent=2) + "\n").encode()
path = Path(__file__).with_name("QUARTIC_SOS_GAP_CERT.json")
path.write_bytes(data)
print(path.name, hashlib.sha256(data).hexdigest())
