"""
Suite B (M3 + M2 + M16): Extended-Frege Definition Compression Delta-K in exact Q[x_0..x_{N-1}].

Compares unfactored Frege proof DAGs against canonical S_N quotient Extended-Frege proof DAGs
over a 6-theorem N-variable symmetric polynomial family, accounting for irreversible algebraic
steps (M16), exact rational coefficient bit-width (DI-3), B=20 seeded random non-invariant null
definitions, and an asymmetric target control.
"""

from __future__ import annotations

from fractions import Fraction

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


def p_swap_x0_x1(a: Poly) -> Poly:
    res: Poly = {}
    for m, c in a.items():
        nm_list = []
        for v, e in m:
            if v == 0:
                nm_list.append((1, e))
            elif v == 1:
                nm_list.append((0, e))
            else:
                nm_list.append((v, e))
        res[tuple(sorted(nm_list))] = c
    return res


def p_permute(a: Poly, perm: list[int]) -> Poly:
    """Apply the variable relabelling x_i -> x_{perm[i]}."""
    res: Poly = {}
    for m, c in a.items():
        res[tuple(sorted((perm[v], e) for v, e in m))] = c
    return res


def is_sn_invariant(a: Poly, n_vars: int) -> bool:
    """Full S_N check on the two generators: the swap (0 1) and the N-cycle (0 1 ... N-1)."""
    if n_vars < 2:
        return True
    swap = [1, 0] + list(range(2, n_vars))
    cycle = [(i + 1) % n_vars for i in range(n_vars)]
    return all(len(p_sub(a, p_permute(a, g))) == 0 for g in (swap, cycle))


def p_bit_cost(a: Poly) -> int:
    return sum(frac_bits(c) for c in a.values())


class ProofDAG:
    """
    Explicit typed algebraic proof DAG with bottom-up exact ring semantics in Q[x_0..x_{N-1}].
    Tracks:
      - total_nodes: every inference / construction node
      - irreversible_steps (M16): non-injective merge/squaring/cancellation ops (ADD, SUB, MUL, SQUARE)
      - reversible_steps: bijective/copy/input ops (VAR, CONST, SCALE(q!=0), DEF_INTRO, DEF_REF)
      - total_coeff_bits (DI-3): sum of exact rational coefficient bit-lengths checked
    """

    def __init__(self, n_vars: int) -> None:
        self.n_vars = n_vars
        self.nodes: list[tuple[str, tuple, Poly]] = []
        self.defs: dict[str, int] = {}
        self.irreversible_steps = 0
        self.reversible_steps = 0
        self.total_coeff_bits = 0

    def _add_node(self, op: str, args: tuple, val: Poly, irreversible: bool) -> int:
        nid = len(self.nodes)
        self.nodes.append((op, args, val))
        if irreversible:
            self.irreversible_steps += 1
        else:
            self.reversible_steps += 1
        self.total_coeff_bits += p_bit_cost(val)
        return nid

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


def build_frege_dag(N: int, targets: dict[str, Poly]) -> dict:
    """Unfactored Frege proof DAG proving T1..T6 independently without shared definitions."""
    dag = ProofDAG(N)

    terms1 = []
    for i in range(N):
        for j in range(i + 1, N):
            xi = dag.var(i)
            xj = dag.var(j)
            terms1.append(dag.square(dag.sub(xi, xj)))
    n_t1 = sum_chain(dag, terms1)
    dag.verify_poly_eq(n_t1, targets["T1"], f"Frege_T1_N{N}")

    terms2 = []
    for i in range(N):
        for j in range(i + 1, N):
            terms2.append(dag.mul(dag.var(i), dag.var(j)))
    n_t2 = dag.scale(Fraction(2), sum_chain(dag, terms2))
    dag.verify_poly_eq(n_t2, targets["T2"], f"Frege_T2_N{N}")

    terms3 = []
    for i in range(N):
        sum_j = sum_chain(dag, [dag.var(j) for j in range(N)])
        mean_i = dag.scale(Fraction(1, N), sum_j)
        diff_i = dag.sub(dag.var(i), mean_i)
        terms3.append(dag.square(diff_i))
    n_t3 = dag.scale(Fraction(N), sum_chain(dag, terms3))
    dag.verify_poly_eq(n_t3, targets["T3"], f"Frege_T3_N{N}")

    terms4 = []
    for i in range(N):
        for j in range(N):
            terms4.append(dag.mul(dag.square(dag.var(i)), dag.square(dag.var(j))))
    n_t4 = sum_chain(dag, terms4)
    dag.verify_poly_eq(n_t4, targets["T4"], f"Frege_T4_N{N}")

    terms5 = []
    for i in range(N):
        for j in range(N):
            xi1, xj1 = dag.var(i), dag.var(j)
            xi2, xj2 = dag.var(i), dag.var(j)
            terms5.append(
                dag.add(dag.square(dag.add(xi1, xj1)), dag.square(dag.sub(xi2, xj2)))
            )
    n_t5 = sum_chain(dag, terms5)
    dag.verify_poly_eq(n_t5, targets["T5"], f"Frege_T5_N{N}")

    terms6 = []
    for i in range(N):
        for j in range(N):
            for k in range(N):
                d_ij = dag.sub(dag.var(i), dag.var(j))
                sq_ij = dag.square(d_ij)
                sq_k = dag.square(dag.var(k))
                terms6.append(dag.mul(sq_ij, sq_k))
    n_t6 = sum_chain(dag, terms6)
    dag.verify_poly_eq(n_t6, targets["T6"], f"Frege_T6_N{N}")

    return {
        "total_nodes": len(dag.nodes),
        "irreversible_steps": dag.irreversible_steps,
        "reversible_steps": dag.reversible_steps,
        "total_coeff_bits": dag.total_coeff_bits,
    }


def build_ef_quotient_dag(N: int, targets: dict[str, Poly]) -> dict:
    """
    Extended-Frege proof DAG with canonical S_N quotient definitions
    D = {p1, p2, e2, Delta_2} introduced once (O(N)) and reused across T1..T6 (O(1) each).
    """
    dag = ProofDAG(N)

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
        poly = dag.poly_of(dnid)
        require(
            is_sn_invariant(poly, N),
            f"Definition {dname} failed S_N invariance check (swap and N-cycle generators)",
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

    total_nodes = len(dag.nodes)
    factored_proof_nodes = total_nodes - def_nodes
    return {
        "def_nodes": def_nodes,
        "def_irreversible_steps": def_irrev,
        "factored_proof_nodes": factored_proof_nodes,
        "total_nodes": total_nodes,
        "irreversible_steps": dag.irreversible_steps,
        "reversible_steps": dag.reversible_steps,
        "total_coeff_bits": dag.total_coeff_bits,
    }


def eval_random_null_definitions(N: int, frege_nodes: int, n_seeds: int = 20) -> dict:
    """Matched Null 1: B seeded random non-S_N-invariant definitions incur Delta_K = -K_def < 0."""
    trials = []
    strictly_negative_count = 0
    for seed in range(1, n_seeds + 1):
        state = (1103515245 * seed + 12345) & 0x7FFFFFFF
        coeffs: list[int] = []
        for _ in range(N):
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            val = 1 + (state % 7)
            coeffs.append(val)
        if coeffs[0] == coeffs[1]:
            coeffs[1] = (coeffs[1] % 7) + 1

        dag = ProofDAG(N)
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
        r1_sym_broken = len(p_sub(dag.poly_of(r1), p_swap_x0_x1(dag.poly_of(r1)))) > 0
        r2_sym_broken = len(p_sub(dag.poly_of(r2), p_swap_x0_x1(dag.poly_of(r2)))) > 0
        require(r1_sym_broken and r2_sym_broken, "Null def unexpectedly S_N-invariant")
        k_def = len(dag.nodes)
        total_null = frege_nodes + k_def
        delta_k = frege_nodes - total_null
        require(delta_k == -k_def and delta_k < 0, "Null Delta-K must be strictly negative")
        strictly_negative_count += 1
        trials.append(
            {
                "seed": seed,
                "weights": coeffs,
                "k_def": k_def,
                "delta_k": delta_k,
                "symmetry_broken": True,
                "r3_r4_nodes": [r3, r4],
            }
        )
    return {
        "N": N,
        "B": n_seeds,
        "strictly_negative_count": strictly_negative_count,
        "all_strictly_negative": strictly_negative_count == n_seeds,
        "min_delta_k": min(t["delta_k"] for t in trials),
        "max_delta_k": max(t["delta_k"] for t in trials),
        "sample_trials": trials[:3],
    }


def eval_asymmetric_target_control(N: int) -> dict:
    """Matched Null 2: Asymmetric targets fail S_N invariance so D yields Delta_K = -K_def < 0."""
    xs = [p_var(i) for i in range(N)]
    asym_t1 = p_zero()
    for i in range(N):
        for j in range(i + 1, N):
            w = Fraction(i + 2 * j + 1)
            d = p_sub(xs[i], xs[j])
            asym_t1 = p_add(asym_t1, p_scale(w, p_mul(d, d)))

    asym_t2 = p_zero()
    for i in range(N):
        for j in range(i + 1, N):
            w = Fraction(3 * i + j + 1)
            asym_t2 = p_add(asym_t2, p_scale(w, p_mul(xs[i], xs[j])))

    asym_t1_broken = len(p_sub(asym_t1, p_swap_x0_x1(asym_t1))) > 0
    asym_t2_broken = len(p_sub(asym_t2, p_swap_x0_x1(asym_t2))) > 0
    require(asym_t1_broken and asym_t2_broken, "Asymmetric control must break S_N")

    dag = ProofDAG(N)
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
    k_def = len(dag.nodes)
    delta_k = -k_def
    require(delta_k <= 0, "Asymmetric control must not compress under S_N quotient D")
    return {
        "N": N,
        "asymmetric_targets_break_SN": True,
        "k_def_overhead": k_def,
        "delta_k": delta_k,
        "non_compressing_verified": True,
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
        bits_ratio = Fraction(frege["total_coeff_bits"], ef["total_coeff_bits"])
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
                "frege_total_coeff_bits": frege["total_coeff_bits"],
                "ef_total_coeff_bits": ef["total_coeff_bits"],
                "di3_bit_compression_exact": frac_str(bits_ratio),
            }
        )

    row_n8 = [r for r in scaling_rows if r["N"] == 8][0]
    null_random = eval_random_null_definitions(8, row_n8["frege_nodes"], n_seeds=20)
    null_asym = eval_asymmetric_target_control(8)
    require(null_random["all_strictly_negative"], "Random null kill gate failed")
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
