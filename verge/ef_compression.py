"""
Suite B: node counts of six polynomial identities in exact Q[x_0..x_{N-1}], with and
without a bank of definitions.

Every count below is a number of expression nodes (opcodes VAR, CONST, ADD, SUB, MUL,
SQUARE, SCALE, DEF_INTRO, DEF_REF).  No inference rules or proof lines are modelled.

For each N the suite reports three counts for the same six target polynomials T1..T6:
  (a) tree_nodes   - the expanded constructions (sums over index pairs and triples)
                     written as unshared expression trees: every use of a variable or of
                     a subterm is a separate node;
  (b) shared_nodes - the same constructions with structural hash-consing (a node with
                     the same opcode and the same operand nodes is stored once) and no
                     definitions;
  (c) bank_nodes   - a hash-consed DAG that introduces the definitions of a bank
                     (DEF_INTRO), refers to them (DEF_REF) and builds each target as a
                     polynomial in them, the polynomial being found by
                     `decide_membership` (exact linear algebra over Q).
(a)/(c) mixes formula size (no sharing) against circuit size and the effect of the
definitions.  (b)/(c) compares two DAGs in which leaves and subterms are shared on both
sides.

Each node value is a dense expansion in Q[x_0..x_{N-1}]; every target root is compared
with an independently generated expansion (`ProofDAG.verify_poly_eq`).  The work of these
expansions and comparisons is reported separately as `oracle_term_ops` and is not part
of any node count.

Controls, measured with the same procedure and the same accounting:
  - B seeded random banks with the shape of the real bank and integer weights 1..7;
  - two asymmetric targets with the real bank available;
  - a bank {x_0, x_1+...+x_{N-1}, x_1^2+...+x_{N-1}^2} none of whose definitions is
    invariant under S_N.
"""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Callable

from verge.exact import frac_str, require

Monomial = tuple[tuple[int, int], ...]
Poly = dict[Monomial, Fraction]

OPCODES = ("VAR", "CONST", "ADD", "SUB", "MUL", "SQUARE", "SCALE", "DEF_INTRO", "DEF_REF")
TARGET_NAMES = ("T1", "T2", "T3", "T4", "T5", "T6")
ASYMMETRIC_TARGET_NAMES = ("A1", "A2")
GRID = (3, 4, 5, 6, 8, 10, 12)
CONTROL_N = 8
MIN_N = 2
MAX_SUPPORT_SEARCHED = 2


def _require_n(N: object, minimum: int, what: str) -> None:
    require(
        isinstance(N, int) and not isinstance(N, bool) and N >= minimum,
        f"{what}: N must be an integer >= {minimum}, got {N!r}",
    )


# ---------------------------------------------------------------------------
# Sparse polynomials over Q
# ---------------------------------------------------------------------------


def p_zero() -> Poly:
    return {}


def p_const(q: Fraction) -> Poly:
    q = Fraction(q)
    return {} if q == 0 else {(): q}


def p_var(idx: int) -> Poly:
    return {((idx, 1),): Fraction(1)}


def p_add(a: Poly, b: Poly) -> Poly:
    res = dict(a)
    for m, c in b.items():
        nv = res.get(m, Fraction(0)) + c
        if nv == 0:
            res.pop(m, None)
        else:
            res[m] = nv
    return res


def p_sub(a: Poly, b: Poly) -> Poly:
    res = dict(a)
    for m, c in b.items():
        nv = res.get(m, Fraction(0)) - c
        if nv == 0:
            res.pop(m, None)
        else:
            res[m] = nv
    return res


def p_scale(q: Fraction, a: Poly) -> Poly:
    q = Fraction(q)
    if q == 0:
        return {}
    return {m: c * q for m, c in a.items()}


def _mul_mon(m1: Monomial, m2: Monomial) -> Monomial:
    d: dict[int, int] = dict(m1)
    for v, e in m2:
        d[v] = d.get(v, 0) + e
    return tuple(sorted(d.items()))


def p_mul(a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return {}
    res: Poly = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            mm = _mul_mon(m1, m2)
            nv = res.get(mm, Fraction(0)) + c1 * c2
            if nv == 0:
                res.pop(mm, None)
            else:
                res[mm] = nv
    return res


def p_normalize(a: Poly) -> Poly:
    """Canonical form: monomial keys sorted by variable, repeated variables merged,
    zero exponents and zero coefficients dropped."""
    res: Poly = {}
    for m, c in a.items():
        d: dict[int, int] = {}
        for v, e in m:
            require(isinstance(v, int) and v >= 0 and isinstance(e, int) and e >= 0,
                    f"malformed monomial {m!r}")
            d[v] = d.get(v, 0) + e
        key = tuple(sorted((v, e) for v, e in d.items() if e != 0))
        nv = res.get(key, Fraction(0)) + Fraction(c)
        if nv == 0:
            res.pop(key, None)
        else:
            res[key] = nv
    return res


def p_degree(a: Poly) -> int:
    require(len(a) > 0, "degree of the zero polynomial is undefined")
    return max(sum(e for _, e in m) for m in a)


def p_eval(a: Poly, point: list[int]) -> Fraction:
    """Value of `a` at an integer point."""
    total = Fraction(0)
    for m, c in a.items():
        t = 1
        for v, e in m:
            t *= point[v] ** e
        total += c * t
    return total


def p_rename(a: Poly, perm: list[int]) -> Poly:
    """Substitute x_v -> x_{perm[v]}."""
    res: Poly = {}
    for m, c in a.items():
        res[tuple(sorted((perm[v], e) for v, e in m))] = c
    return res


def sn_generators(N: int) -> list[list[int]]:
    """A generating set of S_N: the transposition (0 1) and the N-cycle i -> i+1 mod N.
    Empty for N = 1 (S_1 is trivial)."""
    _require_n(N, 1, "sn_generators")
    if N == 1:
        return []
    swap = list(range(N))
    swap[0], swap[1] = 1, 0
    cycle = [(i + 1) % N for i in range(N)]
    return [swap] if N == 2 else [swap, cycle]


def is_sn_invariant(a: Poly, N: int) -> bool:
    """True iff `a` is unchanged by every permutation of x_0..x_{N-1}; checked on the
    generating set returned by `sn_generators`."""
    _require_n(N, 1, "is_sn_invariant")
    for m in a:
        for v, _ in m:
            require(0 <= v < N, f"variable x_{v} outside x_0..x_{N - 1}")
    canon = p_normalize(a)
    return all(p_rename(canon, g) == canon for g in sn_generators(N))


# ---------------------------------------------------------------------------
# Hash-consed expression DAG with lazily computed dense expansions
# ---------------------------------------------------------------------------


class ProofDAG:
    """
    Expression DAG over Q[x_0..x_{N-1}] with structural hash-consing: building a node
    whose opcode and operands equal those of an existing node returns the existing id.

    Node values (dense expansions) are computed only when requested (`value`,
    `verify_poly_eq`).  `oracle_term_ops` counts the term operations of every expansion
    and comparison performed: VAR and CONST 1; ADD and SUB |A| + |B|; MUL |A| * |B|;
    SQUARE |A|^2; SCALE |A|; DEF_INTRO and DEF_REF 0 (they share their operand's value);
    each identity check |value| + |expected|.  Here |P| is the number of terms of P.
    """

    def __init__(self, n_vars: int) -> None:
        _require_n(n_vars, 1, "ProofDAG")
        self.n_vars = n_vars
        self.nodes: list[tuple[str, tuple]] = []
        self._index: dict[tuple[str, tuple], int] = {}
        self.defs: dict[str, int] = {}
        self._values: dict[int, Poly] = {}
        self.oracle_term_ops = 0

    # -- construction ------------------------------------------------------

    def _check_id(self, a: object) -> None:
        require(
            isinstance(a, int) and not isinstance(a, bool) and 0 <= a < len(self.nodes),
            f"invalid node id {a!r} (DAG has {len(self.nodes)} nodes)",
        )

    def _node(self, op: str, args: tuple) -> int:
        key = (op, args)
        nid = self._index.get(key)
        if nid is None:
            nid = len(self.nodes)
            self.nodes.append(key)
            self._index[key] = nid
        return nid

    def var(self, idx: int) -> int:
        require(
            isinstance(idx, int) and not isinstance(idx, bool) and 0 <= idx < self.n_vars,
            f"var index {idx!r} out of bounds",
        )
        return self._node("VAR", (idx,))

    def const(self, q: Fraction) -> int:
        return self._node("CONST", (frac_str(Fraction(q)),))

    def add(self, a: int, b: int) -> int:
        self._check_id(a)
        self._check_id(b)
        return self._node("ADD", (a, b))

    def sub(self, a: int, b: int) -> int:
        self._check_id(a)
        self._check_id(b)
        return self._node("SUB", (a, b))

    def mul(self, a: int, b: int) -> int:
        self._check_id(a)
        self._check_id(b)
        return self._node("MUL", (a, b))

    def square(self, a: int) -> int:
        self._check_id(a)
        return self._node("SQUARE", (a,))

    def scale(self, q: Fraction, a: int) -> int:
        q = Fraction(q)
        require(q != 0, "SCALE by 0 is not allowed")
        self._check_id(a)
        return self._node("SCALE", (frac_str(q), a))

    def def_intro(self, name: str, a: int) -> int:
        require(isinstance(name, str) and name != "", "definition name must be a non-empty string")
        require(name not in self.defs, f"Duplicate definition {name}")
        self._check_id(a)
        nid = self._node("DEF_INTRO", (name, a))
        self.defs[name] = nid
        return nid

    def def_ref(self, name: str) -> int:
        require(name in self.defs, f"Unknown definition {name}")
        return self._node("DEF_REF", (name,))

    # -- structure ---------------------------------------------------------

    def children(self, nid: int) -> tuple[int, ...]:
        op, args = self.nodes[nid]
        if op in ("ADD", "SUB", "MUL"):
            return args
        if op == "SQUARE":
            return args
        if op in ("SCALE", "DEF_INTRO"):
            return (args[1],)
        return ()

    def _deps(self, nid: int) -> tuple[int, ...]:
        op, args = self.nodes[nid]
        if op == "DEF_REF":
            return (self.defs[args[0]],)
        return self.children(nid)

    def reachable(self, roots: list[int]) -> list[int]:
        seen: dict[int, bool] = {}
        stack = list(roots)
        for r in roots:
            self._check_id(r)
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            seen[n] = True
            stack.extend(self._deps(n))
        return sorted(seen)

    def shared_stats(self, roots: list[int]) -> tuple[int, dict[str, int]]:
        """Distinct nodes reachable from `roots`, and their number by opcode."""
        reach = self.reachable(roots)
        ops = {op: 0 for op in OPCODES}
        for n in reach:
            ops[self.nodes[n][0]] += 1
        return len(reach), ops

    def tree_stats(self, roots: list[int]) -> tuple[int, dict[str, int]]:
        """Size of the unshared expression trees of `roots` (each root counted once per
        occurrence in `roots`, each child once per use; a DEF_REF is a leaf, a
        definition's body is counted under its DEF_INTRO), and their number by opcode."""
        mult: dict[int, int] = {}
        for r in roots:
            self._check_id(r)
            mult[r] = mult.get(r, 0) + 1
        for n in range(len(self.nodes) - 1, -1, -1):
            k = mult.get(n, 0)
            if k == 0:
                continue
            for c in self.children(n):
                mult[c] = mult.get(c, 0) + k
        ops = {op: 0 for op in OPCODES}
        total = 0
        for n, k in mult.items():
            ops[self.nodes[n][0]] += k
            total += k
        return total, ops

    # -- values ------------------------------------------------------------

    def value(self, nid: int) -> Poly:
        self._check_id(nid)
        if nid in self._values:
            return self._values[nid]
        need: dict[int, bool] = {}
        stack = [nid]
        while stack:
            n = stack.pop()
            if n in need or n in self._values:
                continue
            need[n] = True
            stack.extend(self._deps(n))
        for n in sorted(need):
            self._values[n] = self._compute(n)
        return self._values[nid]

    def _compute(self, n: int) -> Poly:
        op, args = self.nodes[n]
        v = self._values
        if op == "VAR":
            self.oracle_term_ops += 1
            return p_var(args[0])
        if op == "CONST":
            self.oracle_term_ops += 1
            return p_const(Fraction(args[0]))
        if op == "ADD":
            a, b = v[args[0]], v[args[1]]
            self.oracle_term_ops += len(a) + len(b)
            return p_add(a, b)
        if op == "SUB":
            a, b = v[args[0]], v[args[1]]
            self.oracle_term_ops += len(a) + len(b)
            return p_sub(a, b)
        if op == "MUL":
            a, b = v[args[0]], v[args[1]]
            self.oracle_term_ops += len(a) * len(b)
            return p_mul(a, b)
        if op == "SQUARE":
            a = v[args[0]]
            self.oracle_term_ops += len(a) * len(a)
            return p_mul(a, a)
        if op == "SCALE":
            a = v[args[1]]
            self.oracle_term_ops += len(a)
            return p_scale(Fraction(args[0]), a)
        if op == "DEF_INTRO":
            return v[args[1]]
        if op == "DEF_REF":
            return v[self.defs[args[0]]]
        raise RuntimeError(f"unknown opcode {op}")

    def verify_poly_eq(self, nid: int, expected: Poly, label: str) -> None:
        val = self.value(nid)
        exp = p_normalize(expected)
        self.oracle_term_ops += len(val) + len(exp)
        require(val == exp, f"Ring identity verification failed for {label}")

    def expansion_stats(self) -> tuple[int, int]:
        """(stored terms summed over every expanded node value, largest coefficient size
        in bits = numerator bits + denominator bits over all those terms)."""
        stored = 0
        max_bits = 0
        for n in sorted(self._values):
            val = self._values[n]
            if self.nodes[n][0] in ("DEF_INTRO", "DEF_REF"):
                continue
            stored += len(val)
            for c in val.values():
                b = c.numerator.bit_length() + c.denominator.bit_length()
                if b > max_bits:
                    max_bits = b
        return stored, max_bits


def sum_chain(dag: ProofDAG, ids: list[int]) -> int:
    """Left fold with ADD: ((ids[0] + ids[1]) + ids[2]) + ..."""
    require(len(ids) >= 1, "Empty sum_chain")
    acc = ids[0]
    for nid in ids[1:]:
        acc = dag.add(acc, nid)
    return acc


# ---------------------------------------------------------------------------
# The six targets: ground truth and expanded constructions
# ---------------------------------------------------------------------------


def ground_target_polys(N: int) -> dict[str, Poly]:
    """Ground-truth expansions of T1..T6 in Q[x_0..x_{N-1}], computed directly from
    their defining sums:
      T1 = sum_{i<j} (x_i - x_j)^2           T2 = 2 sum_{i<j} x_i x_j
      T3 = N sum_i (x_i - p1/N)^2            T4 = sum_{i,j} x_i^2 x_j^2
      T5 = sum_{i,j} (x_i+x_j)^2 + (x_i-x_j)^2
      T6 = sum_{i != j} sum_k (x_i - x_j)^2 x_k^2
    """
    _require_n(N, MIN_N, "ground_target_polys")
    xs = [p_var(i) for i in range(N)]
    p1 = p_zero()
    for x in xs:
        p1 = p_add(p1, x)

    t1 = p_zero()
    for i in range(N):
        for j in range(i + 1, N):
            d = p_sub(xs[i], xs[j])
            t1 = p_add(t1, p_mul(d, d))

    t2 = p_zero()
    for i in range(N):
        for j in range(i + 1, N):
            t2 = p_add(t2, p_mul(xs[i], xs[j]))
    t2 = p_scale(Fraction(2), t2)

    mean = p_scale(Fraction(1, N), p1)
    t3 = p_zero()
    for i in range(N):
        d = p_sub(xs[i], mean)
        t3 = p_add(t3, p_mul(d, d))
    t3 = p_scale(Fraction(N), t3)

    t4 = p_zero()
    for i in range(N):
        xi2 = p_mul(xs[i], xs[i])
        for j in range(N):
            xj2 = p_mul(xs[j], xs[j])
            t4 = p_add(t4, p_mul(xi2, xj2))

    t5 = p_zero()
    for i in range(N):
        for j in range(N):
            s = p_add(xs[i], xs[j])
            d = p_sub(xs[i], xs[j])
            t5 = p_add(t5, p_add(p_mul(s, s), p_mul(d, d)))

    t6 = p_zero()
    for i in range(N):
        for j in range(N):
            if i == j:
                continue
            d = p_sub(xs[i], xs[j])
            d2 = p_mul(d, d)
            for k in range(N):
                xk2 = p_mul(xs[k], xs[k])
                t6 = p_add(t6, p_mul(d2, xk2))

    return {"T1": t1, "T2": t2, "T3": t3, "T4": t4, "T5": t5, "T6": t6}


def build_expanded_target(dag: ProofDAG, N: int, name: str) -> int:
    """The expanded construction of one target, term by term as in its defining sum
    (see `ground_target_polys`); the N^2 summands of T6 with i == j, which are
    identically zero, are not built."""
    _require_n(N, MIN_N, "build_expanded_target")
    x = dag.var
    if name == "T1":
        return sum_chain(dag, [dag.square(dag.sub(x(i), x(j)))
                               for i in range(N) for j in range(i + 1, N)])
    if name == "T2":
        return dag.scale(Fraction(2), sum_chain(dag, [dag.mul(x(i), x(j))
                                                      for i in range(N) for j in range(i + 1, N)]))
    if name == "T3":
        terms = []
        for i in range(N):
            mean_i = dag.scale(Fraction(1, N), sum_chain(dag, [x(j) for j in range(N)]))
            terms.append(dag.square(dag.sub(x(i), mean_i)))
        return dag.scale(Fraction(N), sum_chain(dag, terms))
    if name == "T4":
        return sum_chain(dag, [dag.mul(dag.square(x(i)), dag.square(x(j)))
                               for i in range(N) for j in range(N)])
    if name == "T5":
        return sum_chain(dag, [dag.add(dag.square(dag.add(x(i), x(j))),
                                       dag.square(dag.sub(x(i), x(j))))
                               for i in range(N) for j in range(N)])
    if name == "T6":
        return sum_chain(dag, [dag.mul(dag.square(dag.sub(x(i), x(j))), dag.square(x(k)))
                               for i in range(N) for j in range(N) if i != j
                               for k in range(N)])
    raise RuntimeError(f"unknown target {name!r}")


def asymmetric_target_polys(N: int) -> dict[str, Poly]:
    """A1 = sum_{i<j} (i+2j+1)(x_i - x_j)^2,  A2 = sum_{i<j} (3i+j+1) x_i x_j."""
    _require_n(N, 3, "asymmetric_target_polys")
    xs = [p_var(i) for i in range(N)]
    a1 = p_zero()
    a2 = p_zero()
    for i in range(N):
        for j in range(i + 1, N):
            d = p_sub(xs[i], xs[j])
            a1 = p_add(a1, p_scale(Fraction(i + 2 * j + 1), p_mul(d, d)))
            a2 = p_add(a2, p_scale(Fraction(3 * i + j + 1), p_mul(xs[i], xs[j])))
    return {"A1": a1, "A2": a2}


def build_asymmetric_target(dag: ProofDAG, N: int, name: str) -> int:
    _require_n(N, 3, "build_asymmetric_target")
    x = dag.var
    if name == "A1":
        return sum_chain(dag, [dag.scale(Fraction(i + 2 * j + 1), dag.square(dag.sub(x(i), x(j))))
                               for i in range(N) for j in range(i + 1, N)])
    if name == "A2":
        return sum_chain(dag, [dag.scale(Fraction(3 * i + j + 1), dag.mul(x(i), x(j)))
                               for i in range(N) for j in range(i + 1, N)])
    raise RuntimeError(f"unknown target {name!r}")


# ---------------------------------------------------------------------------
# Definition banks
# ---------------------------------------------------------------------------

POWER_SUM_NAMES = ("p1", "p2", "e2", "Delta_2")
RANDOM_BANK_NAMES = ("r1", "r2", "r3", "r4")
SPLIT_BANK_NAMES = ("a", "q1", "q2")


def power_sum_shape_bank(N: int, weights: list[int], names: tuple[str, ...]) -> dict:
    """Bank of shape  d1 = sum w_i x_i,  d2 = sum w_i x_i^2,  d3 = (d1^2 - d2)/2,
    d4 = N d2 - d1^2.  With every weight 1 this is {p1, p2, e2, Delta_2}."""
    _require_n(N, MIN_N, "power_sum_shape_bank")
    require(len(weights) == N and all(isinstance(w, int) and w != 0 for w in weights),
            "weights must be N non-zero integers")
    require(len(names) == 4, "a power-sum-shape bank has four definitions")
    return {"kind": "power_sum_shape", "N": N, "weights": list(weights), "names": list(names)}


def split_bank(N: int) -> dict:
    """Bank a = x_0, q1 = x_1 + ... + x_{N-1}, q2 = x_1^2 + ... + x_{N-1}^2."""
    _require_n(N, MIN_N, "split_bank")
    return {"kind": "split", "N": N, "names": list(SPLIT_BANK_NAMES)}


def build_bank(dag: ProofDAG, bank: dict) -> list[int]:
    """Build the bank's definitions in `dag`; returns the DEF_INTRO node ids in order."""
    N = bank["N"]
    require(dag.n_vars == N, "bank and DAG have different N")
    xs = [dag.var(i) for i in range(N)]
    if bank["kind"] == "power_sum_shape":
        w = bank["weights"]
        n1, n2, n3, n4 = bank["names"]
        sq = [dag.square(x) for x in xs]
        d1 = dag.def_intro(n1, sum_chain(dag, [xs[i] if w[i] == 1 else dag.scale(Fraction(w[i]), xs[i])
                                               for i in range(N)]))
        d2 = dag.def_intro(n2, sum_chain(dag, [sq[i] if w[i] == 1 else dag.scale(Fraction(w[i]), sq[i])
                                               for i in range(N)]))
        r1sq = dag.square(dag.def_ref(n1))
        d3 = dag.def_intro(n3, dag.scale(Fraction(1, 2), dag.sub(r1sq, dag.def_ref(n2))))
        d4 = dag.def_intro(n4, dag.sub(dag.scale(Fraction(N), dag.def_ref(n2)), r1sq))
        return [d1, d2, d3, d4]
    if bank["kind"] == "split":
        a = dag.def_intro("a", xs[0])
        q1 = dag.def_intro("q1", sum_chain(dag, xs[1:]))
        q2 = dag.def_intro("q2", sum_chain(dag, [dag.square(x) for x in xs[1:]]))
        return [a, q1, q2]
    raise RuntimeError(f"unknown bank kind {bank['kind']!r}")


def build_hand_written_proofs(dag: ProofDAG, bank: dict) -> dict[str, int]:
    """Hand-written closed forms of T1..T6 (cross-check for `decide_membership`):
    T1 = T3 = Delta_2, T2 = 2 e2, T4 = p2^2, T5 = 4N p2, T6 = 2 p2 Delta_2.
    For the power-sum bank p1, p2, e2, Delta_2 are its definitions; for the split bank
    p1 = a + q1 and p2 = a^2 + q2 are plain nodes and e2, Delta_2 are built from them
    with the same expressions as in the power-sum bank."""
    N = bank["N"]
    if bank["kind"] == "power_sum_shape":
        require(all(w == 1 for w in bank["weights"]), "hand-written forms need all weights 1")
        n1, n2, n3, n4 = bank["names"]
        P2, E2, D2 = dag.def_ref(n2), dag.def_ref(n3), dag.def_ref(n4)
    elif bank["kind"] == "split":
        P1 = dag.add(dag.def_ref("a"), dag.def_ref("q1"))
        P2 = dag.add(dag.square(dag.def_ref("a")), dag.def_ref("q2"))
        P1sq = dag.square(P1)
        E2 = dag.scale(Fraction(1, 2), dag.sub(P1sq, P2))
        D2 = dag.sub(dag.scale(Fraction(N), P2), P1sq)
    else:
        raise RuntimeError(f"no hand-written forms for bank kind {bank['kind']!r}")
    return {
        "T1": D2,
        "T2": dag.scale(Fraction(2), E2),
        "T3": D2,
        "T4": dag.square(P2),
        "T5": dag.scale(Fraction(4 * N), P2),
        "T6": dag.scale(Fraction(2), dag.mul(P2, D2)),
    }


MASK64 = (1 << 64) - 1


def splitmix64(state: int) -> tuple[int, int]:
    """One SplitMix64 step on a 64-bit state; returns (new state, output)."""
    state = (state + 0x9E3779B97F4A7C15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return state, z ^ (z >> 31)


def random_bank_weights(seed: int, N: int) -> list[int]:
    """Seeded integer weights in 1..7: starting from state = seed, N SplitMix64 outputs
    z_0..z_{N-1}, and w_i = 1 + (z_i mod 7)."""
    _require_n(N, MIN_N, "random_bank_weights")
    require(isinstance(seed, int) and not isinstance(seed, bool) and seed >= 1, "seed must be >= 1")
    state = seed
    out = []
    for _ in range(N):
        state, z = splitmix64(state)
        out.append(1 + (z % 7))
    return out


# ---------------------------------------------------------------------------
# Membership: is a target a polynomial in the bank's definitions?
# ---------------------------------------------------------------------------


def candidate_exponents(def_degrees: list[int], target_degree: int) -> list[tuple[int, ...]]:
    """All exponent vectors e with sum_j e_j * deg(d_j) <= deg(T), i.e. every product of
    definitions whose degree in x does not exceed the target's.  Ordered by number of
    factors, then by descending exponents in definition order."""
    require(all(g >= 1 for g in def_degrees), "every definition must have degree >= 1")
    require(target_degree >= 0, "target degree must be >= 0")
    out: list[tuple[int, ...]] = []

    def rec(j: int, budget: int, acc: list[int]) -> None:
        if j == len(def_degrees):
            out.append(tuple(acc))
            return
        for e in range(budget // def_degrees[j] + 1):
            acc.append(e)
            rec(j + 1, budget - e * def_degrees[j], acc)
            acc.pop()

    rec(0, target_degree, [])
    out.sort(key=lambda e: (sum(e), tuple(-x for x in e)))
    return out


def evaluation_points(N: int, count: int) -> list[list[int]]:
    """Deterministic integer points in [-29, 29]^N: SplitMix64 outputs from state
    20261211, coordinate = (z mod 59) - 29."""
    state = 20261211
    pts = []
    for _ in range(count):
        row = []
        for _ in range(N):
            state, z = splitmix64(state)
            row.append(z % 59 - 29)
        pts.append(row)
    return pts


def _solve_or_refute(rows: list[list[Fraction]], rhs: list[Fraction], ncols: int):
    """Exact Gauss-Jordan elimination on A x = b.  Returns ("solution", x) with free
    variables 0, or ("refuted", lam) with lam A = 0 and lam b != 0."""
    m = len(rows)
    A = [list(r) for r in rows]
    b = list(rhs)
    L = [{i: Fraction(1)} for i in range(m)]
    pivots: list[tuple[int, int]] = []
    r = 0
    for col in range(ncols):
        piv = None
        for i in range(r, m):
            if A[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        b[r], b[piv] = b[piv], b[r]
        L[r], L[piv] = L[piv], L[r]
        pv = A[r][col]
        A[r] = [x / pv for x in A[r]]
        b[r] = b[r] / pv
        L[r] = {k: x / pv for k, x in L[r].items()}
        for i in range(m):
            if i == r or A[i][col] == 0:
                continue
            f = A[i][col]
            A[i] = [x - f * y for x, y in zip(A[i], A[r])]
            b[i] = b[i] - f * b[r]
            li = dict(L[i])
            for k, x in L[r].items():
                nv = li.get(k, Fraction(0)) - f * x
                if nv == 0:
                    li.pop(k, None)
                else:
                    li[k] = nv
            L[i] = li
        pivots.append((col, r))
        r += 1
        if r == m:
            break
    for i in range(r, m):
        if b[i] != 0:
            lam = [L[i].get(k, Fraction(0)) for k in range(m)]
            return "refuted", lam
    x = [Fraction(0)] * ncols
    for col, ri in pivots:
        x[col] = b[ri]
    return "solution", x


def _monomial_poly(def_polys: list[Poly], e: tuple[int, ...], memo: dict) -> Poly:
    if e in memo:
        return memo[e]
    j = max((k for k in range(len(e)) if e[k] > 0), default=-1)
    if j < 0:
        res = p_const(Fraction(1))
    else:
        prev = list(e)
        prev[j] -= 1
        res = p_mul(_monomial_poly(def_polys, tuple(prev), memo), def_polys[j])
    memo[e] = res
    return res


def _combination(def_polys, cands, coeffs, memo) -> Poly:
    total = p_zero()
    for e, c in zip(cands, coeffs):
        if c != 0:
            total = p_add(total, p_scale(c, _monomial_poly(def_polys, e, memo)))
    return total


def decide_membership(target: Poly, def_polys: list[Poly], N: int,
                      max_support: int = MAX_SUPPORT_SEARCHED,
                      cache: dict | None = None) -> dict:
    """
    Decide whether `target` is a Q-linear combination of the products of definitions
    listed by `candidate_exponents` (products whose degree in x is at most deg(target)).

    Method: evaluate every candidate product and the target at m integer points and solve
    the m x k system exactly.  If it is inconsistent, the row combination lam with
    lam A = 0 and lam b != 0 is returned: it is a linear functional (a combination of
    point evaluations) that vanishes on every candidate product and not on the target,
    so the target is not in their span.  If it is consistent, the solution is checked by
    exact expansion; if the check fails, more points are added.

    For a member, the representation returned is the first one, in candidate order, with
    1, then 2, ..., `max_support` non-zero coefficients that passes the expansion check;
    if there is none, the solution of the full system (free coefficients 0) is used.
    The membership decision is exact; the representation is not claimed to be optimal.
    `cache`, if given, memoises the target's values at points (keyed by the point).
    """
    target = p_normalize(target)
    require(len(target) > 0, "target must be a non-zero polynomial")
    for d in def_polys:
        require(len(d) > 0, "definitions must be non-zero")
    cands = candidate_exponents([p_degree(d) for d in def_polys], p_degree(target))
    k = len(cands)
    memo: dict = {}
    m = k + 1
    for _round in range(6):
        pts = evaluation_points(N, m)
        dvals = [[p_eval(d, pt) for d in def_polys] for pt in pts]
        A = []
        for dv in dvals:
            row = []
            for e in cands:
                v = Fraction(1)
                for j, ej in enumerate(e):
                    if ej:
                        v *= dv[j] ** ej
                row.append(v)
            A.append(row)
        if cache is None:
            cache = {}
        b = []
        for pt in pts:
            key = tuple(pt)
            if key not in cache:
                cache[key] = p_eval(target, pt)
            b.append(cache[key])
        kind, sol = _solve_or_refute(A, b, k)
        if kind == "refuted":
            return {"member": False, "candidates": cands, "points_used": m, "functional": sol}
        if _combination(def_polys, cands, sol, memo) != target:
            m *= 2
            continue
        for s in range(1, max_support + 1):
            for support in _supports(k, s):
                sub_rows = [[row[c] for c in support] for row in A]
                kind_s, sol_s = _solve_or_refute(sub_rows, b, s)
                if kind_s != "solution" or any(c == 0 for c in sol_s):
                    continue
                full = [Fraction(0)] * k
                for c, val in zip(support, sol_s):
                    full[c] = val
                if _combination(def_polys, cands, full, memo) == target:
                    return {"member": True, "candidates": cands, "coefficients": full}
        return {"member": True, "candidates": cands, "coefficients": sol}
    raise RuntimeError("membership undecided after 6 rounds of evaluation points")


def _supports(k: int, s: int):
    """All s-element index tuples of range(k) in lexicographic order."""
    idx = list(range(s))
    if s > k:
        return
    while True:
        yield tuple(idx)
        i = s - 1
        while i >= 0 and idx[i] == i + k - s:
            i -= 1
        if i < 0:
            return
        idx[i] += 1
        for j in range(i + 1, s):
            idx[j] = idx[j - 1] + 1


def _power(dag: ProofDAG, r: int, e: int) -> int:
    if e == 1:
        return r
    if e % 2 == 0:
        return dag.square(_power(dag, r, e // 2))
    return dag.mul(_power(dag, r, e - 1), r)


def build_polynomial_in_defs(dag: ProofDAG, names: list[str],
                             terms: list[tuple[tuple[int, ...], Fraction]]) -> int:
    """Build sum_t c_t * prod_j d_j^{e_tj}.  Each power d^e: e = 1 is DEF_REF(d), even e
    is SQUARE(d^{e/2}), odd e > 1 is MUL(d^{e-1}, d); factors are multiplied left to right
    in definition order; a coefficient other than 1 is a SCALE; a product with no factor
    is CONST(c); the terms are summed left to right with ADD."""
    require(len(terms) >= 1, "empty polynomial in definitions")
    nodes = []
    for e, c in terms:
        require(c != 0, "zero coefficient")
        factors = [_power(dag, dag.def_ref(names[j]), ej) for j, ej in enumerate(e) if ej > 0]
        if not factors:
            nodes.append(dag.const(c))
            continue
        acc = factors[0]
        for f in factors[1:]:
            acc = dag.mul(acc, f)
        nodes.append(acc if c == 1 else dag.scale(c, acc))
    return sum_chain(dag, nodes)


# ---------------------------------------------------------------------------
# Measuring a bank against a family of targets
# ---------------------------------------------------------------------------


def measure_baseline(N: int, targets: dict[str, Poly],
                     builder: Callable[[ProofDAG, int, str], int], check: bool = True) -> dict:
    """Build the expanded constructions of all targets in one hash-consed DAG and check
    each against its ground-truth expansion (`check=False` only counts nodes)."""
    dag = ProofDAG(N)
    roots = []
    for name in targets:
        nid = builder(dag, N, name)
        if check:
            dag.verify_poly_eq(nid, targets[name], f"expanded_{name}_N{N}")
        roots.append(nid)
    shared, shared_ops = dag.shared_stats(roots)
    tree, tree_ops = dag.tree_stats(roots)
    return {
        "dag": dag,
        "tree_nodes": tree,
        "tree_op_counts": tree_ops,
        "shared_nodes": shared,
        "shared_op_counts": shared_ops,
        "oracle_term_ops": dag.oracle_term_ops,
    }


def _evidence(res: dict, names: list[str]) -> dict:
    if res["member"]:
        return {
            "member": True,
            "coefficients": [[list(e), frac_str(c)]
                             for e, c in zip(res["candidates"], res["coefficients"]) if c != 0],
        }
    lam = res["functional"]
    den = 1
    for x in lam:
        den = math.lcm(den, x.denominator)
    ints = [int(x * den) for x in lam]
    g = 0
    for v in ints:
        g = math.gcd(g, v)
    return {"member": False, "functional": [v // g for v in ints]}


def measure_bank(N: int, targets: dict[str, Poly],
                 builder: Callable[[ProofDAG, int, str], int], bank: dict,
                 baseline: dict, max_support: int = MAX_SUPPORT_SEARCHED,
                 caches: dict | None = None) -> dict:
    """
    One hash-consed DAG holding the bank's definitions and, for each target, either the
    polynomial in the definitions found by `decide_membership` (checked by expansion) or,
    if the target is not in their span, the target's expanded construction.  Delta-K is
    the baseline count minus this DAG's count, under each accounting.
    """
    dag = ProofDAG(N)
    intro = build_bank(dag, bank)
    names = bank["names"]
    def_polys = [dag.value(i) for i in intro]
    roots = list(intro)
    evidence = {}
    target_nodes = {}
    for name in targets:
        cache = None if caches is None else caches.setdefault(name, {})
        res = decide_membership(targets[name], def_polys, N, max_support, cache)
        evidence[name] = _evidence(res, names)
        if res["member"]:
            terms = [(e, c) for e, c in zip(res["candidates"], res["coefficients"]) if c != 0]
            nid = build_polynomial_in_defs(dag, names, terms)
            dag.verify_poly_eq(nid, targets[name], f"bank_{name}_N{N}")
        else:
            nid = builder(dag, N, name)
        target_nodes[name] = nid
        roots.append(nid)
    shared, shared_ops = dag.shared_stats(roots)
    tree, tree_ops = dag.tree_stats(roots)
    def_shared, _ = dag.shared_stats(intro)
    return {
        "dag": dag,
        "intro": intro,
        "roots": roots,
        "with_bank_shared_nodes": shared,
        "with_bank_shared_op_counts": shared_ops,
        "with_bank_tree_nodes": tree,
        "with_bank_tree_op_counts": tree_ops,
        "definition_nodes": def_shared,
        "definitions_sn_invariant": [is_sn_invariant(p, N) for p in def_polys],
        "targets": evidence,
        "delta_k_tree": baseline["tree_nodes"] - tree,
        "delta_k_shared": baseline["shared_nodes"] - shared,
        "delta_k_tree_baseline_vs_shared_bank": baseline["tree_nodes"] - shared,
    }


def hand_written_bank_nodes(N: int, bank: dict, targets: dict[str, Poly]) -> int:
    dag = ProofDAG(N)
    intro = build_bank(dag, bank)
    proofs = build_hand_written_proofs(dag, bank)
    for name in TARGET_NAMES:
        dag.verify_poly_eq(proofs[name], targets[name], f"hand_{name}_N{N}")
    shared, _ = dag.shared_stats(list(intro) + [proofs[t] for t in TARGET_NAMES])
    return shared


def real_bank(N: int) -> dict:
    return power_sum_shape_bank(N, [1] * N, POWER_SUM_NAMES)


def build_frege_dag(N: int, targets: dict[str, Poly]) -> dict:
    """Historical name, kept because verge/__init__.py exports it.  Builds the expanded
    constructions of T1..T6 (`measure_baseline`) and returns counts (a) and (b).  No
    Frege system (formulas as lines, inference rules) is modelled."""
    base = measure_baseline(N, targets, build_expanded_target)
    return {k: v for k, v in base.items() if k != "dag"}


def build_ef_quotient_dag(N: int, targets: dict[str, Poly]) -> dict:
    """Historical name, kept because verge/__init__.py exports it.  Builds the DAG of
    the power-sum bank and the six targets as polynomials in it (`measure_bank`) and
    returns count (c) with the bank's evidence.  No Extended-Frege system is modelled."""
    base = measure_baseline(N, targets, build_expanded_target)
    meas = measure_bank(N, targets, build_expanded_target, real_bank(N), base)
    return {k: v for k, v in meas.items() if k not in ("dag", "intro", "roots")}


def distinct_polynomials(polys: dict[str, Poly]) -> int:
    seen: list[Poly] = []
    for p in polys.values():
        if all(p != q for q in seen):
            seen.append(p)
    return len(seen)


def scaling_row(N: int, max_support: int = MAX_SUPPORT_SEARCHED, bank: dict | None = None) -> dict:
    """All Suite B counts at one N for the power-sum bank (or `bank`, used by the
    negative controls of the gates below)."""
    targets = ground_target_polys(N)
    base = measure_baseline(N, targets, build_expanded_target)
    if bank is None:
        bank = real_bank(N)
    meas = measure_bank(N, targets, build_expanded_target, bank, base, max_support)
    dag = meas["dag"]
    stored, max_bits = dag.expansion_stats()
    base_stored, base_max_bits = base["dag"].expansion_stats()
    a, b, c = base["tree_nodes"], base["shared_nodes"], meas["with_bank_shared_nodes"]
    require(all(meas["definitions_sn_invariant"]),
            f"N={N}: a definition of the power-sum bank is not S_N-invariant")
    require(all(ev["member"] for ev in meas["targets"].values()),
            f"N={N}: a target is not a polynomial in the power-sum bank")
    hand = hand_written_bank_nodes(N, bank, targets)
    return {
        "N": N,
        "tree_nodes": a,
        "shared_nodes": b,
        "bank_nodes": c,
        "bank_tree_nodes": meas["with_bank_tree_nodes"],
        "bank_definition_nodes": meas["definition_nodes"],
        "hand_written_bank_nodes": hand,
        "delta_k_tree": a - c,
        "delta_k_shared": b - c,
        "ratio_tree_over_bank": frac_str(Fraction(a, c)),
        "ratio_shared_over_bank": frac_str(Fraction(b, c)),
        "tree_op_counts": base["tree_op_counts"],
        "shared_op_counts": base["shared_op_counts"],
        "bank_op_counts": meas["with_bank_shared_op_counts"],
        "shared_stored_terms": base_stored,
        "bank_stored_terms": stored,
        "shared_max_coefficient_bits": base_max_bits,
        "bank_max_coefficient_bits": max_bits,
        "shared_oracle_term_ops": base["oracle_term_ops"],
        "bank_oracle_term_ops": dag.oracle_term_ops,
        "bank_definitions_sn_invariant": meas["definitions_sn_invariant"],
        "targets_sn_invariant": [is_sn_invariant(targets[t], N) for t in TARGET_NAMES],
        "distinct_target_polynomials": distinct_polynomials(targets),
        "targets": meas["targets"],
    }


def check_scaling_gates(rows: list[dict]) -> None:
    """Gates on the real bank, each evaluated on the counts in `rows`:
    Delta-K > 0 against both baselines at every N; Delta-K and both ratios strictly
    increasing in N; (b)/(c) >= 10 at N = 10; the procedure's DAG is not larger than the
    hand-written one."""
    prev = None
    for r in rows:
        require(r["delta_k_tree"] > 0 and r["delta_k_shared"] > 0,
                f"N={r['N']}: Delta-K not positive")
        require(r["bank_nodes"] <= r["hand_written_bank_nodes"],
                f"N={r['N']}: membership procedure larger than the hand-written derivation")
        if prev is not None:
            for key in ("delta_k_tree", "delta_k_shared"):
                require(r[key] > prev[key], f"N={r['N']}: {key} not strictly increasing")
            for key in ("ratio_tree_over_bank", "ratio_shared_over_bank"):
                require(Fraction(r[key]) > Fraction(prev[key]),
                        f"N={r['N']}: {key} not strictly increasing")
        if r["N"] == 10:
            require(Fraction(r["ratio_shared_over_bank"]) >= 10,
                    "N=10: shared baseline / bank < 10")
        prev = r


def compute_crossover(max_n: int = 13) -> dict:
    """Smallest N >= 2 at which Delta-K > 0 against each baseline (scan stops at the
    first positive value for each)."""
    out = {"smallest_n_accepted": MIN_N,
           "smallest_n_delta_k_tree_positive": None,
           "smallest_n_delta_k_shared_positive": None}
    for N in range(MIN_N, max_n + 1):
        if (out["smallest_n_delta_k_tree_positive"] is not None
                and out["smallest_n_delta_k_shared_positive"] is not None):
            break
        targets = ground_target_polys(N)
        base = measure_baseline(N, targets, build_expanded_target)
        meas = measure_bank(N, targets, build_expanded_target, real_bank(N), base)
        if out["smallest_n_delta_k_tree_positive"] is None and meas["delta_k_tree"] > 0:
            out["smallest_n_delta_k_tree_positive"] = N
        if out["smallest_n_delta_k_shared_positive"] is None and meas["delta_k_shared"] > 0:
            out["smallest_n_delta_k_shared_positive"] = N
    return out


# ---------------------------------------------------------------------------
# Controls
# ---------------------------------------------------------------------------


def _sign_counts(values: list[int]) -> dict:
    return {
        "negative": sum(1 for v in values if v < 0),
        "zero": sum(1 for v in values if v == 0),
        "positive": sum(1 for v in values if v > 0),
        "min": min(values),
        "max": max(values),
    }


def _bank_summary(meas: dict) -> dict:
    return {
        "with_bank_tree_nodes": meas["with_bank_tree_nodes"],
        "with_bank_shared_nodes": meas["with_bank_shared_nodes"],
        "definition_nodes": meas["definition_nodes"],
        "definitions_sn_invariant": meas["definitions_sn_invariant"],
        "delta_k_tree": meas["delta_k_tree"],
        "delta_k_shared": meas["delta_k_shared"],
        "delta_k_tree_baseline_vs_shared_bank": meas["delta_k_tree_baseline_vs_shared_bank"],
        "targets": meas["targets"],
    }


def _points_needed(sections: list[dict]) -> int:
    m = 0
    for s in sections:
        for ev in s["targets"].values():
            if not ev["member"]:
                m = max(m, len(ev["functional"]))
    return m


def eval_random_bank_null(N: int = CONTROL_N, n_seeds: int = 20) -> dict:
    """B seeded banks of the power-sum shape with weights from `random_bank_weights`,
    each measured by `measure_bank` against the six targets."""
    _require_n(N, MIN_N, "eval_random_bank_null")
    require(isinstance(n_seeds, int) and not isinstance(n_seeds, bool) and n_seeds >= 1,
            f"n_seeds must be an integer >= 1, got {n_seeds!r}")
    targets = ground_target_polys(N)
    base = measure_baseline(N, targets, build_expanded_target)
    trials = []
    caches: dict = {}
    for seed in range(1, n_seeds + 1):
        w = random_bank_weights(seed, N)
        meas = measure_bank(N, targets, build_expanded_target,
                            power_sum_shape_bank(N, w, RANDOM_BANK_NAMES), base,
                            MAX_SUPPORT_SEARCHED, caches)
        t = {"seed": seed, "weights": w}
        t.update(_bank_summary(meas))
        trials.append(t)
    return {
        "N": N,
        "B": n_seeds,
        "baseline_tree_nodes": base["tree_nodes"],
        "baseline_shared_nodes": base["shared_nodes"],
        "evaluation_points": evaluation_points(N, _points_needed(trials)),
        "trials": trials,
        "delta_k_shared_counts": _sign_counts([t["delta_k_shared"] for t in trials]),
        "delta_k_tree_counts": _sign_counts([t["delta_k_tree"] for t in trials]),
        "delta_k_tree_baseline_vs_shared_bank_counts":
            _sign_counts([t["delta_k_tree_baseline_vs_shared_bank"] for t in trials]),
    }


def eval_asymmetric_target_control(N: int = CONTROL_N) -> dict:
    """The real bank applied to the asymmetric targets A1, A2, measured by
    `measure_bank`; Delta-K under three conventions."""
    _require_n(N, 3, "eval_asymmetric_target_control")
    targets = asymmetric_target_polys(N)
    base = measure_baseline(N, targets, build_asymmetric_target)
    meas = measure_bank(N, targets, build_asymmetric_target, real_bank(N), base)
    out = {
        "N": N,
        "targets_sn_invariant": [is_sn_invariant(targets[t], N) for t in ASYMMETRIC_TARGET_NAMES],
        "baseline_tree_nodes": base["tree_nodes"],
        "baseline_shared_nodes": base["shared_nodes"],
    }
    out.update(_bank_summary(meas))
    out["evaluation_points"] = evaluation_points(N, _points_needed([meas]))
    return out


def eval_split_bank_control(N: int = CONTROL_N) -> dict:
    """The bank {a = x_0, q1, q2} on T1..T6: measured by `measure_bank` and by the
    hand-written forms, compared with the real bank at the same N."""
    _require_n(N, MIN_N, "eval_split_bank_control")
    targets = ground_target_polys(N)
    base = measure_baseline(N, targets, build_expanded_target)
    bank = split_bank(N)
    meas = measure_bank(N, targets, build_expanded_target, bank, base)
    hand = hand_written_bank_nodes(N, bank, targets)
    real = measure_bank(N, targets, build_expanded_target, real_bank(N), base)
    real_nodes = real["with_bank_shared_nodes"]
    best = min(meas["with_bank_shared_nodes"], hand)
    out = {"N": N, "baseline_shared_nodes": base["shared_nodes"]}
    out.update(_bank_summary(meas))
    out["evaluation_points"] = evaluation_points(N, _points_needed([meas]))
    out["hand_written_shared_nodes"] = hand
    out["power_sum_bank_nodes"] = real_nodes
    out["split_bank_not_larger"] = best <= real_nodes
    if best <= real_nodes:
        out["statement"] = (
            f"At N={N} the split bank, none of whose definitions is S_N-invariant, gives "
            f"{best} nodes against {real_nodes} for the S_N-invariant power-sum bank under "
            f"the same accounting, so invariance of the definitions is not what produces "
            f"the compression.")
    else:
        out["statement"] = (
            f"At N={N} the split bank gives {best} nodes against {real_nodes} for the "
            f"power-sum bank under the same accounting.")
    return out


def build_suite_b() -> dict:
    rows = [scaling_row(N) for N in GRID]
    check_scaling_gates(rows)
    return {
        "suite": "Suite_B_definition_bank_node_counts",
        "accounting": {
            "tree_nodes": "(a) six expanded constructions as unshared expression trees",
            "shared_nodes": "(b) the same constructions with structural hash-consing, no definitions",
            "bank_nodes": "(c) hash-consed DAG: power-sum bank definitions plus each target "
                          "as a polynomial in them, found by exact linear algebra",
            "bank_tree_nodes": "(c) counted as unshared trees; DEF_REF is a leaf, each "
                               "definition body is counted once",
            "ratio_tree_over_bank": "(a)/(c): formula size against circuit size together "
                                    "with the effect of the definitions",
            "ratio_shared_over_bank": "(b)/(c): leaves and subterms shared on both sides",
            "op_counts": "number of nodes by opcode",
            "stored_terms": "terms stored over all expanded node values",
            "max_coefficient_bits": "largest numerator bits + denominator bits of any "
                                    "stored coefficient",
            "oracle_term_ops": "term operations of the expansions and identity checks; "
                               "not part of any node count",
        },
        "bank": {
            "names": list(POWER_SUM_NAMES),
            "construction": "p1 = sum x_i; p2 = sum x_i^2; e2 = (p1^2 - p2)/2; Delta_2 = N p2 - p1^2",
        },
        "membership_max_support_searched": MAX_SUPPORT_SEARCHED,
        "theorem_family": [
            "T1_PairwiseSq",
            "T2_PairwiseProd",
            "T3_CenteredVar",
            "T4_GramFrobSq",
            "T5_ParallelogramSum",
            "T6_TripleSymSum",
        ],
        "scaling": rows,
        "crossover": compute_crossover(),
        "random_bank_null": eval_random_bank_null(CONTROL_N, 20),
        "asymmetric_target_control": eval_asymmetric_target_control(CONTROL_N),
        "split_bank_control": eval_split_bank_control(CONTROL_N),
    }
