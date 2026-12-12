"""Synthesize, clear and replay conservation identities over sparse polynomial rings."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from math import lcm
from pathlib import Path


class Poly(dict):
    """Nonzero rational coefficients indexed by sorted tuples of indeterminates."""

    def __add__(self, other):
        result = Poly(self)
        for key, value in as_poly(other).items():
            result[key] = result.get(key, 0) + value
            if not result[key]:
                del result[key]
        return result

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * as_poly(other)

    def __mul__(self, other):
        right = as_poly(other)
        result = Poly()
        for x, a in self.items():
            for y, b in right.items():
                key = tuple(sorted(x + y))
                result[key] = result.get(key, 0) + a * b
        return Poly((k, q) for k, q in result.items() if q)

    __rmul__ = __mul__

    def scale(self):
        return lcm(*(q.denominator for q in self.values()))


def as_poly(value):
    if isinstance(value, Poly):
        return value
    if type(value) not in (int, Q):
        raise TypeError("exact scalar required")
    return Poly({(): Q(value)}) if value else Poly()


def variable(name):
    return Poly({(name,): Q(1)})


def vector(prefix, n):
    old = [variable(f"{prefix}{i}") for i in range(n)]
    new = [variable(f"{prefix.upper()}{i}") for i in range(n)]
    diff = [a - b for a, b in zip(new, old)]
    both = [a + b for a, b in zip(new, old)]
    return old, new, diff, both


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), Poly())


H = variable("h")
HALF = Q(1, 2)
CYCLE = ((1, 2), (2, 0), (0, 1))
ETA = (-1, 1, 1, 1)


@dataclass(frozen=True)
class Law:
    name: str
    delta: Poly | IntegerPoly
    products: tuple


def law(name, delta, weights, residuals):
    terms = tuple((as_poly(w), r) for w, r in zip(weights, residuals, strict=True) if w)
    return Law(name, delta, terms)


def top(prefix, inertia):
    old, new, dx, sx = vector("x", 3)
    residuals = [dx[i] - Q(1, 4) * H * (inertia[k] - inertia[j]) * sx[j] * sx[k]
                 for i, (j, k) in enumerate(CYCLE)]
    for name, a in (("energy", inertia), ("casimir", (1, 1, 1))):
        delta = dot(a, [y * y - x * x for x, y in zip(old, new)])
        weights = [ai * si for ai, si in zip(a, sx)]
        yield law(prefix + "top_" + name, delta, weights, residuals)


def spring(prefix, a, b, gain=0):
    n = 1 if gain else 3
    q, next_q, dq, sq = vector("x", n)
    p, next_p, dp, sp = vector("u", n)
    r, R = dot(q, q), dot(next_q, next_q)
    k = a + b * (r + R)
    rx = [dx - HALF * H * v for dx, v in zip(dq, sp)]
    ru = [dy + HALF * H * (k * x + gain * v) for dy, x, v in zip(dp, sq, sp)]
    delta = dot(next_p, next_p) - dot(p, p) + a * (R - r) + b * (R * R - r * r)
    loss = HALF * H * gain * dot(sp, sp)
    name = "joint_balance" if gain else "orbit_energy"
    yield law(prefix + name, delta + loss, [k * x for x in sq] + sp, rx + ru)
    if gain:
        return
    for i, (j, m) in enumerate(CYCLE):
        before = q[j] * p[m] - q[m] * p[j]
        after = next_q[j] * next_p[m] - next_q[m] * next_p[j]
        yield law(prefix + f"orbit_L{i}", 2 * (after - before),
                  (sp[m], (-1) * sp[j], sq[j], (-1) * sq[m]),
                  (rx[j], rx[m], ru[m], ru[j]))


def electromagnetic(field):
    if len(field) != 4 or any(len(row) != 4 for row in field):
        raise ValueError("expected 4 by 4 field")
    if any(type(v) not in (Q, int) for row in field for v in row):
        raise TypeError("inexact field coefficient")
    for i in range(4):
        for j in range(4):
            if ETA[i] * field[i][j] + ETA[j] * field[j][i] != 0:
                raise ValueError("field fails Minkowski skew test")
    x, X, dx, _ = vector("x", 4)
    u, U, du, su = vector("u", 4)
    rx = [d - HALF * H * s for d, s in zip(dx, su)]
    ru = [d - HALF * H * dot(row, su) for d, row in zip(du, field)]
    delta = dot(ETA, [a * a - b * b for a, b in zip(U, u)])
    yield law("em_shell", delta, [e * s for e, s in zip(ETA, su)], ru)
    for i, row in enumerate(field):
        delta = (U[i] - dot(row, X)) - (u[i] - dot(row, x))
        yield law(f"em_K{i}", delta, [1] + [-v for v in row], [ru[i]] + rx)


def inventory(field):
    yield from top("", (1, 2, 4))
    yield from spring("", 2, 1)
    yield from spring("", 3, 1, 4)
    yield from top("alt_", (1, Q(3, 2), Q(7, 2)))
    yield from spring("alt_", Q(3, 2), Q(7, 4))
    yield from spring("alt_", 2, Q(3, 2), 3)
    yield from electromagnetic(field)


@dataclass(frozen=True)
class IntegerPoly:
    denom: int
    terms: tuple

    def recover(self):
        return Poly((key, Q(value, self.denom)) for key, value in self.terms)


def clear(poly, denom):
    if type(denom) is not int or not 0 < denom <= 2**56:
        raise ValueError("positive bounded denominator required")
    terms = []
    for key, q in sorted(poly.items()):
        scaled = q * denom
        if scaled.denominator != 1 or abs(scaled) > 2**56:
            raise ValueError("nonintegral or out-of-range coefficient")
        terms.append((key, scaled.numerator))
    result = IntegerPoly(denom, tuple(terms))
    if result.recover() != poly:
        raise ValueError("coefficient round-trip failed")
    return result


def certify(identity):
    """Clear a sum of products. Each factor retains its own positive scale."""
    lhs, rhs = identity.delta, identity.products
    if not lhs or sum((w * r for w, r in rhs), Poly()) != lhs:
        raise ValueError("bad polynomial identity " + identity.name)
    denom = lcm(lhs.scale(), *(w.scale() * r.scale() for w, r in rhs))
    products = []
    for w, r in rhs:
        dw = w.scale()
        dr = Q(denom, dw)
        if dr.denominator != 1:
            raise ValueError("invalid scale factorization")
        products.append((clear(w, dw), clear(r, dr.numerator)))
    return Law(identity.name, clear(lhs, denom), tuple(products))


def variables(cert):
    polys = [cert.delta] + [p for pair in cert.products for p in pair]
    return sorted({v for p in polys for key, _ in p.terms for v in key})


def lean_source(certs):
    def render(p):
        terms = [" * ".join([f"({v})" if v < 0 else str(v), *key]) for key, v in p.terms]
        return "(" + " + ".join(terms) + ")"

    lines = ["import Init", "", "namespace VergePhys", "set_option maxHeartbeats 4000000"]
    for c in certs:
        args = " ".join(variables(c))
        rhs = " +\n      ".join(f"{render(w)} * {render(r)}" for w, r in c.products)
        lines.extend(["", f"theorem {c.name} ({args} : Int) :",
                      f"    (0 : Int) < {c.delta.denom} ∧",
                      f"    {render(c.delta)} =\n      {rhs} := by",
                      "  constructor", "  · decide", "  · grobner"])
    return "\n".join([*lines, "", "end VergePhys", ""])


def c_source(certs):
    def encode(poly):
        def packed(key):
            if len(key) > 5:
                raise ValueError("degree limit")
            return sum(vectors[v] for v in key)
        if not 0 < len(poly.terms) <= 64:
            raise ValueError("term count limit")
        data = ", ".join(f"{{{packed(key)}, {value}}}" for key, value in poly.terms)
        return f"{{{poly.denom}, {len(poly.terms)}, {{{data}}}}}"

    rows = []
    for c in certs:
        names = variables(c)
        if len(names) > 17 or not 0 < len(c.products) <= 6:
            raise ValueError("C representation limits")
        vectors = {name: 1 << (3 * i) for i, name in enumerate(names)}
        rhs = ",\n        ".join(f"{{{encode(w)}, {encode(r)}}}" for w, r in c.products)
        rows.append(f'    {{"{c.name}", "{",".join(names)}", {encode(c.delta)}, '
                    f'{len(c.products)}, {{\n        {rhs}\n    }}}}')
    return C_HEADER + ",\n".join(rows) + C_REPLAY.replace("LAW_COUNT", str(len(rows)))


def emit(directory: Path, field):
    return emit_laws(directory, inventory(field))


def emit_laws(directory: Path, laws):
    certs = tuple(certify(identity) for identity in laws)
    if not certs or len({c.name for c in certs}) != len(certs):
        raise ValueError("expected a nonempty suite with unique names")
    for c in certs:
        if any(not s.isascii() or not s.isidentifier() for s in [c.name, *variables(c)]):
            raise ValueError("invalid certificate identifier")
    lean, replay = lean_source(certs), c_source(certs)
    if any(token in source for token in ("/", "Div") for source in (lean, replay)):
        raise ValueError("forbidden division")
    directory.joinpath("GeneratedCert.lean").write_text(lean, encoding="utf-8")
    directory.joinpath("replay.c").write_text(replay, encoding="utf-8")
    return len(certs)


C_HEADER = """#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

typedef __int128 wide;
typedef struct { uint64_t key; int64_t value; } term;
typedef struct { int64_t denom; unsigned n; term terms[64]; } poly;
typedef struct { poly w, r; } product;
typedef struct {
    const char *name, *variables;
    poly left;
    unsigned n;
    product rhs[6];
} law;

static const law laws[] = {
"""

C_REPLAY = r"""
};

typedef struct { uint64_t key; wide value; } entry;
typedef struct { unsigned n; entry terms[512]; } accumulator;

static bool add(accumulator *a, uint64_t key, wide value)
{
    for (unsigned i = 0; i < a->n; ++i) {
        if (a->terms[i].key == key) {
            wide *sum = &a->terms[i].value;
            return !__builtin_add_overflow(*sum, value, sum);
        }
    }
    if (a->n >= 512) return false;
    a->terms[a->n++] = (entry){key, value};
    return true;
}

static int degree(uint64_t key)
{
    int n = 0;
    while (key) {
        n += (int)(key & 7);
        key >>= 3;
    }
    return n;
}

static bool valid(const poly *p)
{
    if (!(p->denom > 0) || !p->n || p->n > 64) return false;
    for (unsigned i = 0; i < p->n; ++i) {
        const term *t = &p->terms[i];
        if (!t->value || (t->key >> 51) || degree(t->key) > 5) return false;
        for (unsigned j = 0; j < i; ++j)
            if (p->terms[j].key == t->key) return false;
    }
    return true;
}

static bool replay(const law *c)
{
    if (!valid(&c->left) || !c->n || c->n > 6) return false;
    accumulator a = {0};
    for (unsigned i = 0; i < c->left.n; ++i) {
        term t = c->left.terms[i];
        if (!add(&a, t.key, -(wide)t.value)) return false;
    }
    for (unsigned i = 0; i < c->n; ++i) {
        const poly *w = &c->rhs[i].w, *r = &c->rhs[i].r;
        if (!valid(w) || !valid(r) || (wide)w->denom * r->denom != c->left.denom)
            return false;
        for (unsigned j = 0; j < w->n; ++j) {
            for (unsigned k = 0; k < r->n; ++k) {
                term x = w->terms[j], y = r->terms[k];
                if (degree(x.key) + degree(y.key) > 5) return false;
                if (!add(&a, x.key + y.key, (wide)x.value * y.value)) return false;
            }
        }
    }
    for (unsigned i = 0; i < a.n; ++i)
        if (a.terms[i].value != 0) return false;
    return true;
}

int main(void)
{
    unsigned controls = 0;
    for (unsigned i = 0; i < LAW_COUNT; ++i) {
        const law *c = &laws[i];
        if (!replay(c)) {
            fprintf(stderr, "failed polynomial %s (%s)\n", c->name, c->variables);
            return 1;
        }
        law bad = *c;
        bad.left.terms[0].value ^= 2;
        if (replay(&bad)) return 2;
        bad = *c;
        bad.rhs[0].r.terms[0].value ^= 2;
        if (replay(&bad)) return 3;
        bad = *c;
        bad.left.denom = 0;
        if (valid(&bad.left)) return 4;
        bad.left.denom = -1;
        if (valid(&bad.left)) return 5;
        controls += 4;
    }
    printf("{\"identities\":LAW_COUNT,\"negative_controls\":%u,\"residual\":0}\n", controls);
    return 0;
}
"""
