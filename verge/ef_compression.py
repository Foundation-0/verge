"""
Suite B (M3 + M2 + M16): Extended-Frege Definition Compression Delta-K in exact Q[x_0..x_{N-1}].

Compares unfactored Frege proof DAGs against canonical S_N quotient Extended-Frege proof DAGs
over a 6-theorem N-variable symmetric polynomial family, accounting for irreversible algebraic
steps (M16), exact bit costs (DI-3), B=20 seeded random non-invariant null definitions, and an
asymmetric target control. Both null controls run a bounded exact factoring search, so they report a
positive Delta-K whenever the definitions really do help.

Every DAG is hash-consed: a step repeated with the same operation and arguments is one node. The
baseline therefore already shares all repeated work, and Delta-K measures only what definitions add.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from fractions import Fraction
from itertools import product

from verge.exact import frac_bits, frac_str, require

Monomial = tuple[tuple[int, int], ...]
Poly = dict[Monomial, Fraction]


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


def p_swap_vars(a: Poly, i: int, j: int) -> Poly:
    """Apply the transposition `(i j)` to the variables of `a`."""
    perm = {i: j, j: i}
    return {tuple(sorted((perm.get(v, v), e) for v, e in m)): c for m, c in a.items()}


def is_sn_invariant(a: Poly, n_vars: int) -> bool:
    """
    Exact S_N invariance: the adjacent transpositions `(i, i+1)` generate S_N, so all `n_vars - 1`
    of them must fix `a`. One swap is not enough: `x0 + x1` is fixed by `(0 1)` at N=3.
    """
    return all(p_swap_vars(a, i, i + 1) == a for i in range(n_vars - 1))


def p_bit_cost(a: Poly) -> int:
    return sum(frac_bits(c) for c in a.values())


OPCODES = ("VAR", "CONST", "ADD", "SUB", "MUL", "SQUARE", "SCALE", "DEF_INTRO", "DEF_REF")
OPCODE_BITS = (len(OPCODES) - 1).bit_length()
BIT_FIELDS = ("opcode_bits", "pointer_bits", "literal_bits", "proof_bits", "coeff_bits", "total_bits")


def literal_bits(q: Fraction) -> int:
    """
    Length of a self-delimiting code for `q`: a sign bit, then Elias gamma codes (`2*bits - 1`) for
    `|numerator| + 1` and the denominator.
    """
    q = Fraction(q)
    return 1 + sum(2 * k.bit_length() - 1 for k in (abs(q.numerator) + 1, q.denominator))


class ProofDAG:
    """
    Explicit typed algebraic proof DAG with bottom-up exact ring semantics in Q[x_0..x_{N-1}].

    Nodes are hash-consed on `(op, args)`. The arguments hold child ids, variable indices, literals
    and definition names, so equal keys always carry equal polynomials. `intern=False` keeps one
    node per emitted step, which is only useful for measuring how much the interning removes.

    Tracks:
      - emitted_steps: construction calls, i.e. the node count of the same proof without interning
      - irreversible_steps (M16): non-injective merge/squaring/cancellation ops (ADD, SUB, MUL, SQUARE)
      - reversible_steps: bijective/copy/input ops (VAR, CONST, SCALE(q!=0), DEF_INTRO, DEF_REF)
    """

    def __init__(self, n_vars: int, intern: bool = True) -> None:
        self.n_vars = n_vars
        self.intern = intern
        self.nodes: list[tuple[str, tuple, Poly]] = []
        self.defs: dict[str, int] = {}
        self.index: dict[tuple[str, tuple], int] = {}
        self.emitted_steps = 0
        self.irreversible_steps = 0
        self.reversible_steps = 0

    def copy(self) -> ProofDAG:
        """Independent DAG with the same nodes and definitions."""
        new = ProofDAG(self.n_vars, self.intern)
        new.nodes = list(self.nodes)
        new.defs = dict(self.defs)
        new.index = dict(self.index)
        new.emitted_steps = self.emitted_steps
        new.irreversible_steps = self.irreversible_steps
        new.reversible_steps = self.reversible_steps
        return new

    def _add_node(self, op: str, args: tuple, val: Poly, irreversible: bool) -> int:
        require(op in OPCODES, f"Unknown operation {op}")
        self.emitted_steps += 1
        if self.intern:
            known = self.index.get((op, args))
            if known is not None:
                require(self.nodes[known][2] == val, f"Interned {op}{args} changed its value")
                return known
        nid = len(self.nodes)
        self.index[(op, args)] = nid
        self.nodes.append((op, args, val))
        if irreversible:
            self.irreversible_steps += 1
        else:
            self.reversible_steps += 1
        return nid

    def pointers(self, nid: int) -> tuple[int, ...]:
        """Ids of the nodes that `nid` refers to. A `DEF_REF` points at its `DEF_INTRO`."""
        op, args, _ = self.nodes[nid]
        if op in ("VAR", "CONST"):
            return ()
        if op == "DEF_REF":
            return (self.defs[args[0]],)
        return args[1:] if op in ("SCALE", "DEF_INTRO") else args

    def reachable(self, roots: Iterable[int]) -> set[int]:
        """Every node needed by `roots`, including the definitions they refer to."""
        seen = set(roots)
        stack = list(seen)
        while stack:
            for child in self.pointers(stack.pop()):
                if child not in seen:
                    seen.add(child)
                    stack.append(child)
        return seen

    def bit_costs(self) -> dict[str, int]:
        """
        Exact bit cost of the DAG as stored.

        `proof_bits` is the length of the node list: a fixed-width opcode per node, a fixed-width
        node pointer per reference, a variable index per `VAR` and a literal per `CONST` or `SCALE`.
        `coeff_bits` adds the coefficients of the polynomial checked at each node (DI-3). A
        `DEF_REF` is a pointer: its polynomial was already charged at the `DEF_INTRO`.
        """
        pointer_width = max(len(self.nodes) - 1, 1).bit_length()
        variable_width = max(self.n_vars - 1, 1).bit_length()
        pointer = literal = coeff = 0
        for nid, (op, args, val) in enumerate(self.nodes):
            pointer += pointer_width * len(self.pointers(nid))
            if op == "VAR":
                literal += variable_width
            elif op in ("CONST", "SCALE"):
                literal += literal_bits(Fraction(args[0]))
            if op != "DEF_REF":
                coeff += p_bit_cost(val)
        opcode = OPCODE_BITS * len(self.nodes)
        proof = opcode + pointer + literal
        return {
            "opcode_bits": opcode,
            "pointer_bits": pointer,
            "literal_bits": literal,
            "proof_bits": proof,
            "coeff_bits": coeff,
            "total_bits": proof + coeff,
        }

    def var(self, idx: int) -> int:
        require(0 <= idx < self.n_vars, "var index out of bounds")
        return self._add_node("VAR", (idx,), p_var(idx), irreversible=False)

    def const(self, q: Fraction) -> int:
        return self._add_node("CONST", (frac_str(q),), p_const(q), irreversible=False)

    def add(self, a: int, b: int) -> int:
        return self._add_node(
            "ADD", (a, b), p_add(self.nodes[a][2], self.nodes[b][2]), irreversible=True
        )

    def sub(self, a: int, b: int) -> int:
        return self._add_node(
            "SUB", (a, b), p_sub(self.nodes[a][2], self.nodes[b][2]), irreversible=True
        )

    def mul(self, a: int, b: int) -> int:
        return self._add_node(
            "MUL", (a, b), p_mul(self.nodes[a][2], self.nodes[b][2]), irreversible=True
        )

    def square(self, a: int) -> int:
        pa = self.nodes[a][2]
        return self._add_node("SQUARE", (a,), p_mul(pa, pa), irreversible=True)

    def scale(self, q: Fraction, a: int) -> int:
        q = Fraction(q)
        return self._add_node(
            "SCALE",
            (frac_str(q), a),
            p_scale(q, self.nodes[a][2]),
            irreversible=(q == 0),
        )

    def def_intro(self, name: str, a: int) -> int:
        require(name not in self.defs, f"Duplicate definition {name}")
        nid = self._add_node("DEF_INTRO", (name, a), self.nodes[a][2], irreversible=False)
        self.defs[name] = nid
        return nid

    def def_ref(self, name: str) -> int:
        require(name in self.defs, f"Unknown definition {name}")
        src = self.defs[name]
        return self._add_node("DEF_REF", (name,), self.nodes[src][2], irreversible=False)

    def poly_of(self, nid: int) -> Poly:
        return self.nodes[nid][2]

    def verify_poly_eq(self, nid: int, expected: Poly, label: str) -> None:
        diff = p_sub(self.nodes[nid][2], expected)
        require(len(diff) == 0, f"Ring identity verification failed for {label}")


def sum_chain(dag: ProofDAG, ids: list[int]) -> int:
    require(len(ids) >= 1, "Empty sum_chain")
    acc = ids[0]
    for nid in ids[1:]:
        acc = dag.add(acc, nid)
    return acc


def ground_target_polys(N: int) -> dict[str, Poly]:
    """Independent ground-truth target polynomials in Q[x_0..x_{N-1}] for T1..T6."""
    xs = [p_var(i) for i in range(N)]
    p1 = p_zero()
    p2 = p_zero()
    for x in xs:
        p1 = p_add(p1, x)
        p2 = p_add(p2, p_mul(x, x))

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
            d = p_sub(xs[i], xs[j])
            d2 = p_mul(d, d)
            if not d2:
                continue
            for k in range(N):
                xk2 = p_mul(xs[k], xs[k])
                t6 = p_add(t6, p_mul(d2, xk2))

    return {"T1": t1, "T2": t2, "T3": t3, "T4": t4, "T5": t5, "T6": t6}


def _frege_t1(dag: ProofDAG) -> int:
    N = dag.n_vars
    return sum_chain(
        dag,
        [dag.square(dag.sub(dag.var(i), dag.var(j))) for i in range(N) for j in range(i + 1, N)],
    )


def _frege_t2(dag: ProofDAG) -> int:
    N = dag.n_vars
    terms = [dag.mul(dag.var(i), dag.var(j)) for i in range(N) for j in range(i + 1, N)]
    return dag.scale(Fraction(2), sum_chain(dag, terms))


def _frege_t3(dag: ProofDAG) -> int:
    N = dag.n_vars
    terms = []
    for i in range(N):
        mean = dag.scale(Fraction(1, N), sum_chain(dag, [dag.var(j) for j in range(N)]))
        terms.append(dag.square(dag.sub(dag.var(i), mean)))
    return dag.scale(Fraction(N), sum_chain(dag, terms))


def _frege_t4(dag: ProofDAG) -> int:
    N = dag.n_vars
    return sum_chain(
        dag,
        [
            dag.mul(dag.square(dag.var(i)), dag.square(dag.var(j)))
            for i in range(N)
            for j in range(N)
        ],
    )


def _frege_t5(dag: ProofDAG) -> int:
    N = dag.n_vars
    terms = []
    for i in range(N):
        for j in range(N):
            plus = dag.square(dag.add(dag.var(i), dag.var(j)))
            minus = dag.square(dag.sub(dag.var(i), dag.var(j)))
            terms.append(dag.add(plus, minus))
    return sum_chain(dag, terms)


def _frege_t6(dag: ProofDAG) -> int:
    N = dag.n_vars
    terms = []
    for i in range(N):
        for j in range(N):
            for k in range(N):
                sq_ij = dag.square(dag.sub(dag.var(i), dag.var(j)))
                terms.append(dag.mul(sq_ij, dag.square(dag.var(k))))
    return sum_chain(dag, terms)


FREGE_PROOFS: dict[str, Callable[[ProofDAG], int]] = {
    "T1": _frege_t1,
    "T2": _frege_t2,
    "T3": _frege_t3,
    "T4": _frege_t4,
    "T5": _frege_t5,
    "T6": _frege_t6,
}


def build_frege_proofs(
    N: int, targets: dict[str, Poly], intern: bool = True
) -> tuple[ProofDAG, dict[str, int]]:
    """Proofs of T1..T6 without definitions in one DAG, with the root node of each proof."""
    dag = ProofDAG(N, intern)
    roots: dict[str, int] = {}
    for label, prove in FREGE_PROOFS.items():
        roots[label] = prove(dag)
        dag.verify_poly_eq(roots[label], targets[label], f"Frege_{label}_N{N}")
    return dag, roots


def build_frege_dag(N: int, targets: dict[str, Poly], intern: bool = True) -> dict:
    """Costs of the unfactored Frege proof DAG for T1..T6."""
    dag, _ = build_frege_proofs(N, targets, intern)
    return _dag_costs(dag)


def _dag_costs(dag: ProofDAG) -> dict:
    return {
        "total_nodes": len(dag.nodes),
        "emitted_steps": dag.emitted_steps,
        "irreversible_steps": dag.irreversible_steps,
        "reversible_steps": dag.reversible_steps,
        **dag.bit_costs(),
    }


def build_ef_quotient_dag(N: int, targets: dict[str, Poly], intern: bool = True) -> dict:
    """
    Extended-Frege proof DAG with canonical S_N quotient definitions
    D = {p1, p2, e2, Delta_2} introduced once (O(N)) and reused across T1..T6 (O(1) each).
    """
    dag = ProofDAG(N, intern)

    xs = [dag.var(i) for i in range(N)]
    p1_raw = sum_chain(dag, xs)
    dag.def_intro("p1", p1_raw)

    x2s = [dag.square(x) for x in xs]
    p2_raw = sum_chain(dag, x2s)
    dag.def_intro("p2", p2_raw)

    p1_sq = dag.square(dag.def_ref("p1"))
    e2_raw = dag.scale(Fraction(1, 2), dag.sub(p1_sq, dag.def_ref("p2")))
    dag.def_intro("e2", e2_raw)

    d2_raw = dag.sub(
        dag.scale(Fraction(N), dag.def_ref("p2")),
        dag.square(dag.def_ref("p1")),
    )
    dag.def_intro("Delta_2", d2_raw)

    def_nodes = len(dag.nodes)
    def_irrev = dag.irreversible_steps

    for dname, dnid in dag.defs.items():
        require(
            is_sn_invariant(dag.poly_of(dnid), N),
            f"Definition {dname} failed S_N invariance check",
        )

    n_t1 = dag.def_ref("Delta_2")
    dag.verify_poly_eq(n_t1, targets["T1"], f"EF_T1_N{N}")

    n_t2 = dag.scale(Fraction(2), dag.def_ref("e2"))
    dag.verify_poly_eq(n_t2, targets["T2"], f"EF_T2_N{N}")

    n_t3 = dag.def_ref("Delta_2")
    dag.verify_poly_eq(n_t3, targets["T3"], f"EF_T3_N{N}")

    n_t4 = dag.square(dag.def_ref("p2"))
    dag.verify_poly_eq(n_t4, targets["T4"], f"EF_T4_N{N}")

    n_t5 = dag.scale(Fraction(4 * N), dag.def_ref("p2"))
    dag.verify_poly_eq(n_t5, targets["T5"], f"EF_T5_N{N}")

    n_t6 = dag.scale(Fraction(2), dag.mul(dag.def_ref("p2"), dag.def_ref("Delta_2")))
    dag.verify_poly_eq(n_t6, targets["T6"], f"EF_T6_N{N}")

    return {
        "def_nodes": def_nodes,
        "def_irreversible_steps": def_irrev,
        "factored_proof_nodes": len(dag.nodes) - def_nodes,
        **_dag_costs(dag),
    }


def _solve_two_term(target: Poly, b1: Poly, b2: Poly) -> tuple[Fraction, Fraction] | None:
    """Exact `c1, c2` with `target == c1*b1 + c2*b2`, or None (also None if b1, b2 are parallel)."""
    support = b1.keys() | b2.keys()
    if not target.keys() <= support:
        return None
    zero = Fraction(0)
    m0 = min(b1)
    u1, u2, ut = b1[m0], b2.get(m0, zero), target.get(m0, zero)
    for m in support:
        v1, v2 = b1.get(m, zero), b2.get(m, zero)
        det = u1 * v2 - u2 * v1
        if det != 0:
            vt = target.get(m, zero)
            c1 = (ut * v2 - u2 * vt) / det
            c2 = (u1 * vt - ut * v1) / det
            break
    else:
        return None
    if c1 == 0 or c2 == 0:
        return None
    for m in support:
        if c1 * b1.get(m, zero) + c2 * b2.get(m, zero) != target.get(m, zero):
            return None
    return c1, c2


def _definition_products(dag: ProofDAG) -> list[tuple[tuple[str, ...], Poly]]:
    """Every nonzero definition and every nonzero product of two definitions."""
    names = sorted(dag.defs)
    polys = {name: dag.poly_of(dag.defs[name]) for name in names}
    out: list[tuple[tuple[str, ...], Poly]] = [((name,), polys[name]) for name in names]
    for i, left in enumerate(names):
        for right in names[i:]:
            out.append(((left, right), p_mul(polys[left], polys[right])))
    return [(factors, poly) for factors, poly in out if poly]


def _emit_product(dag: ProofDAG, factors: tuple[str, ...]) -> int:
    if len(factors) == 1:
        return dag.def_ref(factors[0])
    if factors[0] == factors[1]:
        return dag.square(dag.def_ref(factors[0]))
    return dag.mul(dag.def_ref(factors[0]), dag.def_ref(factors[1]))


def _emit_combination(dag: ProofDAG, terms: list[tuple[Fraction, tuple[str, ...]]]) -> int:
    ids = []
    for coeff, factors in terms:
        nid = _emit_product(dag, factors)
        ids.append(nid if coeff == 1 else dag.scale(coeff, nid))
    return sum_chain(dag, ids)


def search_bank_factorings(dag: ProofDAG, roots: dict[str, int]) -> dict:
    """
    Bounded exact search for shorter proofs over the definitions in `dag`.

    `dag` holds the unfactored proof of each target, ending at `roots`, and the definitions. The
    search covers `c1*A` and `c1*A + c2*B`, where A and B are definitions or products of two
    definitions and the coefficients are solved exactly over Q. Each hit is built as real nodes and
    checked against its target, and the smallest hit per target is kept.

    Interned proofs share nodes, so costs do not add up per target. Every way of keeping or
    replacing each proof is therefore measured as one DAG: the nodes reachable from the definitions
    and the chosen proofs. The definitions are always charged, so `delta_k` is negative when no
    choice pays for them.
    """
    require(dag.intern, "Factoring costs are defined on interned DAGs")
    bank = dag.reachable(dag.defs.values())
    unfactored = {label: dag.reachable([root]) for label, root in roots.items()}
    k_base = len(set().union(*unfactored.values()))
    products = _definition_products(dag)

    factored: dict[str, set[int]] = {}
    for label, root in sorted(roots.items()):
        target = dag.poly_of(root)
        require(bool(target), f"Target {label} is identically zero")
        candidates: list[list[tuple[Fraction, tuple[str, ...]]]] = []
        for i, (f1, b1) in enumerate(products):
            if target.keys() == b1.keys():
                m0 = min(b1)
                coeff = target[m0] / b1[m0]
                if p_scale(coeff, b1) == target:
                    candidates.append([(coeff, f1)])
            for f2, b2 in products[i + 1 :]:
                solved = _solve_two_term(target, b1, b2)
                if solved is not None:
                    candidates.append([(solved[0], f1), (solved[1], f2)])
        proofs = []
        for terms in candidates:
            nid = _emit_combination(dag, terms)
            dag.verify_poly_eq(nid, target, f"Factored_{label}")
            proofs.append(dag.reachable([nid]))
        if proofs:
            factored[label] = min(proofs, key=lambda nodes: len(nodes | bank))

    fixed = bank.union(*(nodes for label, nodes in unfactored.items() if label not in factored))
    labels = sorted(factored)
    best_cost, best_choice = min(
        (
            len(fixed.union(*((factored if use else unfactored)[t] for t, use in zip(labels, choice)))),
            choice,
        )
        for choice in product((False, True), repeat=len(labels))
    )
    return {
        "k_def": len(bank),
        "k_base": k_base,
        "factored_targets": [t for t, use in zip(labels, best_choice) if use],
        "delta_k": k_base - best_cost,
    }


def null_definition_weights(N: int, seed: int) -> list[int]:
    """Seeded weights in 1..7 whose first two entries differ, so the bank is not symmetric."""
    state = (1103515245 * seed + 12345) & 0x7FFFFFFF
    coeffs: list[int] = []
    for _ in range(N):
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        coeffs.append(1 + (state % 7))
    if coeffs[0] == coeffs[1]:
        coeffs[1] = (coeffs[1] % 7) + 1
    return coeffs


def eval_random_null_definitions(
    N: int,
    frege_nodes: int,
    n_seeds: int = 20,
    proofs: tuple[ProofDAG, dict[str, int]] | None = None,
) -> dict:
    """
    Matched Null 1: search for factorings of the targets over B seeded non-S_N-invariant banks.

    The default proofs are the unfactored ones of T1..T6. Passing another DAG with its proof roots
    runs the same control on other families, including planted ones that do factor and must yield
    `delta_k > 0`.
    """
    base_dag, roots = proofs or build_frege_proofs(N, ground_target_polys(N))
    require(
        len(base_dag.reachable(roots.values())) == frege_nodes,
        "frege_nodes disagrees with the unfactored proofs",
    )
    trials = []
    for seed in range(1, n_seeds + 1):
        coeffs = null_definition_weights(N, seed)
        dag = base_dag.copy()
        xs = [dag.var(i) for i in range(N)]
        w_xs = [dag.scale(Fraction(coeffs[i]), xs[i]) for i in range(N)]
        r1 = dag.def_intro("r1", sum_chain(dag, w_xs))
        w_x2s = [dag.scale(Fraction(coeffs[i]), dag.square(xs[i])) for i in range(N)]
        r2 = dag.def_intro("r2", sum_chain(dag, w_x2s))
        r3 = dag.def_intro(
            "r3", dag.sub(dag.square(dag.def_ref("r1")), dag.def_ref("r2"))
        )
        r4 = dag.def_intro(
            "r4",
            dag.sub(
                dag.scale(Fraction(N), dag.def_ref("r2")),
                dag.square(dag.def_ref("r1")),
            ),
        )
        require(
            not is_sn_invariant(dag.poly_of(r1), N) and not is_sn_invariant(dag.poly_of(r2), N),
            "Null def unexpectedly S_N-invariant",
        )
        found = search_bank_factorings(dag, roots)
        trials.append(
            {
                "seed": seed,
                "weights": coeffs,
                "k_def": found["k_def"],
                "delta_k": found["delta_k"],
                "symmetry_broken": True,
                "r3_r4_nodes": [r3, r4],
            }
        )
    strictly_negative_count = sum(1 for t in trials if t["delta_k"] < 0)
    return {
        "N": N,
        "B": n_seeds,
        "strictly_negative_count": strictly_negative_count,
        "all_strictly_negative": strictly_negative_count == n_seeds,
        "min_delta_k": min(t["delta_k"] for t in trials),
        "max_delta_k": max(t["delta_k"] for t in trials),
        "sample_trials": trials[:3],
    }


def build_weighted_pair_proofs(
    N: int, sq_weight: Callable[[int, int], int], prod_weight: Callable[[int, int], int]
) -> tuple[ProofDAG, dict[str, int]]:
    """Unfactored proofs of `sum w*(x_i - x_j)^2` and `sum w*x_i*x_j` in one DAG, with their roots."""
    dag = ProofDAG(N)
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    a1 = sum_chain(
        dag,
        [
            dag.scale(Fraction(sq_weight(i, j)), dag.square(dag.sub(dag.var(i), dag.var(j))))
            for i, j in pairs
        ],
    )
    a2 = sum_chain(
        dag,
        [dag.scale(Fraction(prod_weight(i, j)), dag.mul(dag.var(i), dag.var(j))) for i, j in pairs],
    )
    return dag, {"A1": a1, "A2": a2}


def eval_asymmetric_target_control(
    N: int,
    sq_weight: Callable[[int, int], int] = lambda i, j: i + 2 * j + 1,
    prod_weight: Callable[[int, int], int] = lambda i, j: 3 * i + j + 1,
) -> dict:
    """
    Matched Null 2: search for factorings of asymmetric targets over the S_N bank D.

    Both flags are measured. Constant weights make the targets symmetric, and the control then
    reports `delta_k > 0` and `non_compressing_verified = False`.
    """
    dag, roots = build_weighted_pair_proofs(N, sq_weight, prod_weight)
    v_xs = [dag.var(i) for i in range(N)]
    dag.def_intro("p1", sum_chain(dag, v_xs))
    dag.def_intro("p2", sum_chain(dag, [dag.square(x) for x in v_xs]))
    dag.def_intro(
        "e2",
        dag.scale(
            Fraction(1, 2),
            dag.sub(dag.square(dag.def_ref("p1")), dag.def_ref("p2")),
        ),
    )
    dag.def_intro(
        "Delta_2",
        dag.sub(
            dag.scale(Fraction(N), dag.def_ref("p2")),
            dag.square(dag.def_ref("p1")),
        ),
    )
    found = search_bank_factorings(dag, roots)
    return {
        "N": N,
        "asymmetric_targets_break_SN": not any(
            is_sn_invariant(dag.poly_of(root), N) for root in roots.values()
        ),
        "k_def_overhead": found["k_def"],
        "delta_k": found["delta_k"],
        "non_compressing_verified": found["delta_k"] < 0,
    }


def build_suite_b() -> dict:
    ns = [3, 4, 5, 6, 8, 10, 12]
    scaling_rows = []
    for N in ns:
        targets = ground_target_polys(N)
        frege = build_frege_dag(N, targets)
        ef = build_ef_quotient_dag(N, targets)
        delta_k = frege["total_nodes"] - ef["total_nodes"]
        ratio = Fraction(frege["total_nodes"], ef["total_nodes"])
        irrev_ratio = Fraction(ef["irreversible_steps"], frege["irreversible_steps"])
        proof_bits_ratio = Fraction(frege["proof_bits"], ef["proof_bits"])
        total_bits_ratio = Fraction(frege["total_bits"], ef["total_bits"])
        if N >= 4:
            require(delta_k > 0, f"Expected Delta-K > 0 at N={N}")
        if N == 10:
            require(ratio >= Fraction(10, 1), f"Kill gate failed: ratio={ratio} < 10 at N=10")
        scaling_rows.append(
            {
                "N": N,
                "frege_nodes": frege["total_nodes"],
                "ef_def_nodes": ef["def_nodes"],
                "ef_factored_proof_nodes": ef["factored_proof_nodes"],
                "ef_total_nodes": ef["total_nodes"],
                "delta_k": delta_k,
                "compression_ratio_exact": frac_str(ratio),
                "frege_irreversible_steps": frege["irreversible_steps"],
                "ef_irreversible_steps": ef["irreversible_steps"],
                "m16_irrev_ratio_ef_over_frege": frac_str(irrev_ratio),
                "frege_nodes_without_interning": frege["emitted_steps"],
                "ef_nodes_without_interning": ef["emitted_steps"],
                "frege_bits": {k: frege[k] for k in BIT_FIELDS},
                "ef_bits": {k: ef[k] for k in BIT_FIELDS},
                "proof_bit_compression_exact": frac_str(proof_bits_ratio),
                "di3_bit_compression_exact": frac_str(total_bits_ratio),
            }
        )

    row_n8 = [r for r in scaling_rows if r["N"] == 8][0]
    null_random = eval_random_null_definitions(8, row_n8["frege_nodes"], n_seeds=20)
    null_asym = eval_asymmetric_target_control(8)
    require(null_random["all_strictly_negative"], "Random null kill gate failed")
    require(null_asym["asymmetric_targets_break_SN"], "Asymmetric control must break S_N")
    require(null_asym["non_compressing_verified"], "Asymmetric control kill gate failed")

    return {
        "suite": "Suite_B_M3_EF_Compression_M2_Quotient_M16_Irreversibility",
        "quotient_definitions": ["p1", "p2", "e2", "Delta_2"],
        "theorem_family": [
            "T1_PairwiseSq",
            "T2_PairwiseProd",
            "T3_CenteredVar",
            "T4_GramFrobSq",
            "T5_ParallelogramSum",
            "T6_TripleSymSum",
        ],
        "scaling": scaling_rows,
        "matched_null_random_defs": null_random,
        "matched_null_asymmetric_targets": null_asym,
    }
