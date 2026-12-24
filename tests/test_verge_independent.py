#!/usr/bin/env python3
"""Independent zero-shared-code exact-Q verifier for Verge Stage-1 suites and VergeCore Lean files.

Zero imports from the `verge` package: runs `verge.cli` in an isolated subprocess to emit
a certificate into a temporary file, then independently verifies every SOS residual,
counterexample, Rayleigh cut, symmetric identity, matched null, countermodel, DI-1 guard,
Lean Pure-Init hygiene rule, and Python AST hygiene rule (0 floats, 0 bare asserts).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any


class VerificationError(RuntimeError):
    """Raised on any verification failure (never stripped under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def reject_float(raw: str) -> Any:
    raise VerificationError(f"Float literal forbidden in exact-Q certificate: {raw}")


def parse_frac(val: Any) -> Fraction:
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if isinstance(val, str):
        if "." in val or "e" in val or "E" in val:
            raise VerificationError(f"Non-exact rational string: {val}")
        return Fraction(val)
    raise VerificationError(f"Unexpected rational representation: {val!r}")


def parse_matrix(mat: list[list[Any]]) -> list[list[Fraction]]:
    rows = [[parse_frac(x) for x in row] for row in mat]
    n = len(rows)
    require(n > 0, "Matrix must be non-empty")
    for r in rows:
        require(len(r) == n, "Matrix must be square")
    for i in range(n):
        for j in range(n):
            require(rows[i][j] == rows[j][i], f"Matrix not symmetric at ({i},{j})")
    return rows


def quad_eval(mat: list[list[Fraction]], vec: list[Fraction]) -> Fraction:
    n = len(mat)
    require(len(vec) == n, "Vector dimension mismatch")
    total = Fraction(0, 1)
    for i in range(n):
        row_dot = Fraction(0, 1)
        for j in range(n):
            row_dot += mat[i][j] * vec[j]
        total += vec[i] * row_dot
    return total


def matrix_linear_comb(
    alpha: Fraction,
    mat_a: list[list[Fraction]],
    mat_c: list[list[Fraction]],
) -> list[list[Fraction]]:
    n = len(mat_a)
    return [[alpha * mat_a[i][j] + mat_c[i][j] for j in range(n)] for i in range(n)]


def verify_sos_exact(
    target: list[list[Fraction]],
    sos_terms: list[dict[str, Any]],
    label: str,
) -> None:
    n = len(target)
    rebuilt = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    require(len(sos_terms) >= 1, f"{label}: empty SOS certificate")
    for idx, term in enumerate(sos_terms):
        w = parse_frac(term["weight"])
        require(w > 0, f"{label}: non-positive SOS weight at term {idx}: {w}")
        ell = [parse_frac(x) for x in term["linear_form"]]
        require(len(ell) == n, f"{label}: linear_form dim mismatch at term {idx}")
        for i in range(n):
            for j in range(n):
                rebuilt[i][j] += w * ell[i] * ell[j]
    for i in range(n):
        for j in range(n):
            diff = rebuilt[i][j] - target[i][j]
            require(diff == 0, f"{label}: SOS residual != 0 at ({i},{j}): got {diff}")


def verify_suite_a(suite_a: dict[str, Any]) -> dict[str, Any]:
    require(suite_a.get("all_families_exact_certified") is True, "Suite A not all certified")
    require(suite_a.get("di2_di3_ablation_witnessed") is True, "Suite A DI-2/DI-3 flag false")

    families = suite_a["families"]
    expected_names = {"Q_Schur", "Q_WCS", "Q_MM"}
    require(set(families.keys()) == expected_names, f"Unexpected family set: {set(families.keys())}")

    checked_sos = 0
    checked_refutations = 0
    checked_trace_steps = 0

    for fname in sorted(expected_names):
        fam = families[fname]
        mat_a = parse_matrix(fam["A"])
        mat_c = parse_matrix(fam["C"])
        alpha_star = parse_frac(fam["expected_alpha_star"])
        mat_star = matrix_linear_comb(alpha_star, mat_a, mat_c)

        canon_ray = [parse_frac(x) for x in fam["canonical_minimal_ray"]]
        require(quad_eval(mat_a, canon_ray) > 0, f"{fname}: canonical ray has non-positive A-norm")
        require(quad_eval(mat_star, canon_ray) == 0, f"{fname}: canonical ray not in ker(M(alpha*))")

        for run_key in ("multimode_rref", "sequential_novel"):
            run = fam[run_key]
            require(run["converged"] is True, f"{fname}.{run_key}: did not converge")
            require(parse_frac(run["alpha_star"]) == alpha_star, f"{fname}.{run_key}: alpha* mismatch")
            verify_sos_exact(mat_star, run["sos_certificate"], f"{fname}.{run_key}")
            checked_sos += 1

            trace = run["trace"]
            require(len(trace) >= 2, f"{fname}.{run_key}: trace too short")
            require(trace[-1]["verdict"] == "CERTIFIED", f"{fname}.{run_key}: final step not CERTIFIED")
            require(parse_frac(trace[-1]["alpha"]) == alpha_star, f"{fname}.{run_key}: final alpha mismatch")

            for step in trace[:-1]:
                require(step["verdict"] == "REFUTED", f"{fname}.{run_key}: non-refuted step")
                alpha = parse_frac(step["alpha"])
                next_alpha = parse_frac(step["next_alpha"])
                w = [parse_frac(x) for x in step["primary_witness"]]
                m_cur = matrix_linear_comb(alpha, mat_a, mat_c)
                w_val = quad_eval(m_cur, w)
                require(w_val < 0, f"{fname}.{run_key}: witness not strictly negative")
                require(w_val == parse_frac(step["witness_value"]), f"{fname}.{run_key}: value mismatch")
                a_norm = quad_eval(mat_a, w)
                c_val = quad_eval(mat_c, w)
                require(a_norm > 0, f"{fname}.{run_key}: witness A-norm <= 0")
                rayleigh = -c_val / a_norm
                require(rayleigh == parse_frac(step["rayleigh_cut"]), f"{fname}.{run_key}: rayleigh mismatch")
                require(alpha < next_alpha <= alpha_star, f"{fname}.{run_key}: next_alpha out of bounds")
                checked_trace_steps += 1

        require(fam["multimode_rref"]["tightening_steps"] == 1, f"{fname}: multimode_rref steps != 1")

        dyad = fam["dyadic_bisection_24_steps"]
        require(dyad["exact_hit"] is False, f"{fname}: dyadic 24-step unexpectedly exact")
        lo = parse_frac(dyad["bracket_lo"])
        hi = parse_frac(dyad["bracket_hi"])
        require(lo < alpha_star < hi, f"{fname}: dyadic bracket does not contain alpha*")
        require(hi - alpha_star == parse_frac(dyad["upper_gap_exact"]), f"{fname}: dyadic gap mismatch")

        above = fam["sharpness_above_alpha_star"]
        require(len(above) == 4, f"{fname}: expected 4 above-alpha* probes")
        for probe in above:
            eps = parse_frac(probe["epsilon"])
            require(eps > 0, f"{fname}: non-positive epsilon")
            require(parse_frac(probe["alpha"]) == alpha_star + eps, f"{fname}: above alpha mismatch")
            require(probe["certified"] is True, f"{fname}: alpha* + eps not certified")

        below = fam["sharpness_below_alpha_star"]
        require(len(below) == 4, f"{fname}: expected 4 below-alpha* probes")
        for probe in below:
            eps = parse_frac(probe["epsilon"])
            require(eps > 0, f"{fname}: non-positive epsilon")
            alpha_below = alpha_star - eps
            require(parse_frac(probe["alpha"]) == alpha_below, f"{fname}: below alpha mismatch")
            require(probe["refuted"] is True, f"{fname}: alpha* - eps not refuted")
            m_below = matrix_linear_comb(alpha_below, mat_a, mat_c)

            syn_w = [parse_frac(x) for x in probe["synthesized_witness"]]
            syn_val = quad_eval(m_below, syn_w)
            require(syn_val < 0, f"{fname}: synthesized witness >= 0 at alpha*-{eps}")
            require(syn_val == parse_frac(probe["synthesized_value"]), f"{fname}: syn val mismatch")

            can_w = [parse_frac(x) for x in probe["canonical_ray"]]
            can_val = quad_eval(m_below, can_w)
            require(can_val < 0, f"{fname}: canonical ray >= 0 at alpha*-{eps}")
            require(can_val == parse_frac(probe["canonical_ray_value"]), f"{fname}: canon val mismatch")
            checked_refutations += 2

    ablation = families["Q_MM"]["naive_first_only_ablation"]
    require(ablation["converged"] is False, "Q_MM naive ablation should stall")
    require(
        ablation["stalled_reason"] == "DI2_DI3_LOCAL_MODE_COEFFICIENT_SWELL",
        "Q_MM naive ablation wrong stall reason",
    )
    require(ablation["max_alpha_bits"] > 2000, "Q_MM naive ablation did not witness >2000-bit swell")
    require(
        families["Q_MM"]["multimode_rref"]["max_alpha_bits"] < ablation["max_alpha_bits"],
        "multimode_rref failed to cure coefficient swell",
    )

    return {
        "families_verified": 3,
        "sos_certificates_exact_zero_residual": checked_sos,
        "below_alpha_refutations_verified": checked_refutations,
        "trace_steps_verified": checked_trace_steps,
    }


# ---------------------------------------------------------------------------
# Suite B: own polynomial arithmetic, own constructions, own closed forms and own
# checks of the membership evidence.  Nothing here comes from the verge package; the
# constructions follow the rules stated in the docstrings of verge/ef_compression.py,
# and every count is recomputed from N (and, for the random banks, from the seed).
# ---------------------------------------------------------------------------

SB_GRID = [3, 4, 5, 6, 8, 10, 12]
SB_TARGETS = ["T1", "T2", "T3", "T4", "T5", "T6"]
SB_ASYM = ["A1", "A2"]
SB_OPS = ["VAR", "CONST", "ADD", "SUB", "MUL", "SQUARE", "SCALE", "DEF_INTRO", "DEF_REF"]
SB_POWER_SUM = ["p1", "p2", "e2", "Delta_2"]
SB_RANDOM = ["r1", "r2", "r3", "r4"]
SB_SPLIT = ["a", "q1", "q2"]
SB_CONTROL_N = 8
SB_SEEDS = 20
SB_MASK64 = (1 << 64) - 1


def _sb_closed_forms(n: int) -> dict[str, int]:
    """Closed forms of the Suite B counts for the power-sum bank, valid for n >= 2."""
    return {
        "tree_nodes": 8 * n**3 + (29 * n * n - n) // 2 - 4,
        "shared_nodes": 2 * n**3 + (15 * n * n + 9 * n) // 2 - 5,
        "bank_nodes": 4 * n + 16,
        "bank_tree_nodes": 5 * n + 24,
        "bank_definition_nodes": 4 * n + 9,
        "hand_written_bank_nodes": 4 * n + 16,
        "split_hand_written_nodes": 4 * n + 14,
    }


def _sb_fs(q: Fraction) -> str:
    q = Fraction(q)
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def _sb_mono_mul(m1: tuple, m2: tuple) -> tuple:
    d = dict(m1)
    for v, e in m2:
        d[v] = d.get(v, 0) + e
    return tuple(sorted(d.items()))


def _sb_lin(a: dict, b: dict, cb: Fraction) -> dict:
    out = dict(a)
    for m, c in b.items():
        v = out.get(m, Fraction(0)) + cb * c
        if v == 0:
            out.pop(m, None)
        else:
            out[m] = v
    return out


def _sb_mul(a: dict, b: dict) -> dict:
    out: dict = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = _sb_mono_mul(m1, m2)
            v = out.get(m, Fraction(0)) + c1 * c2
            if v == 0:
                out.pop(m, None)
            else:
                out[m] = v
    return out


def _sb_x(i: int) -> dict:
    return {((i, 1),): Fraction(1)}


def _sb_scaled(q: Fraction, a: dict) -> dict:
    return {m: q * c for m, c in a.items()} if q != 0 else {}


def _sb_degree(a: dict) -> int:
    require(len(a) > 0, "Suite B: degree of zero polynomial")
    return max(sum(e for _, e in m) for m in a)


def _sb_eval(a: dict, pt: list[int]) -> Fraction:
    total = Fraction(0)
    for m, c in a.items():
        t = Fraction(1)
        for v, e in m:
            t *= Fraction(pt[v]) ** e
        total += c * t
    return total


def _sb_invariant(a: dict, n: int) -> bool:
    """Invariance under all adjacent transpositions (i i+1), which generate S_n."""
    for i in range(n - 1):
        img = {}
        for m, c in a.items():
            img[tuple(sorted(((i + 1 if v == i else i if v == i + 1 else v), e) for v, e in m))] = c
        if img != a:
            return False
    return True


def _sb_target_polys(n: int) -> dict[str, dict]:
    """T1..T6 expanded directly from their defining sums."""
    x = [_sb_x(i) for i in range(n)]
    out = {name: {} for name in SB_TARGETS}
    for i in range(n):
        for j in range(n):
            d = _sb_lin(x[i], x[j], Fraction(-1))
            s = _sb_lin(x[i], x[j], Fraction(1))
            d2 = _sb_mul(d, d)
            out["T5"] = _sb_lin(_sb_lin(out["T5"], _sb_mul(s, s), Fraction(1)), d2, Fraction(1))
            out["T4"] = _sb_lin(out["T4"], _sb_mul(_sb_mul(x[i], x[i]), _sb_mul(x[j], x[j])), Fraction(1))
            if i < j:
                out["T1"] = _sb_lin(out["T1"], d2, Fraction(1))
                out["T2"] = _sb_lin(out["T2"], _sb_mul(x[i], x[j]), Fraction(2))
            if i != j:
                for k in range(n):
                    out["T6"] = _sb_lin(out["T6"], _sb_mul(d2, _sb_mul(x[k], x[k])), Fraction(1))
    p1: dict = {}
    for i in range(n):
        p1 = _sb_lin(p1, x[i], Fraction(1))
    for i in range(n):
        c = _sb_lin(x[i], p1, Fraction(-1, n))
        out["T3"] = _sb_lin(out["T3"], _sb_mul(c, c), Fraction(n))
    return out


def _sb_asym_polys(n: int) -> dict[str, dict]:
    x = [_sb_x(i) for i in range(n)]
    a1: dict = {}
    a2: dict = {}
    for i in range(n):
        for j in range(i + 1, n):
            d = _sb_lin(x[i], x[j], Fraction(-1))
            a1 = _sb_lin(a1, _sb_mul(d, d), Fraction(i + 2 * j + 1))
            a2 = _sb_lin(a2, _sb_mul(x[i], x[j]), Fraction(3 * i + j + 1))
    return {"A1": a1, "A2": a2}


def _sb_bank_polys(n: int, kind: str, weights: list[int]) -> list[dict]:
    x = [_sb_x(i) for i in range(n)]
    if kind == "split":
        q1: dict = {}
        q2: dict = {}
        for i in range(1, n):
            q1 = _sb_lin(q1, x[i], Fraction(1))
            q2 = _sb_lin(q2, _sb_mul(x[i], x[i]), Fraction(1))
        return [x[0], q1, q2]
    d1: dict = {}
    d2: dict = {}
    for i in range(n):
        d1 = _sb_lin(d1, x[i], Fraction(weights[i]))
        d2 = _sb_lin(d2, _sb_mul(x[i], x[i]), Fraction(weights[i]))
    d1sq = _sb_mul(d1, d1)
    d3 = _sb_scaled(Fraction(1, 2), _sb_lin(d1sq, d2, Fraction(-1)))
    d4 = _sb_lin(_sb_scaled(Fraction(n), d2), d1sq, Fraction(-1))
    return [d1, d2, d3, d4]


def _sb_weights(seed: int, n: int) -> list[int]:
    """SplitMix64 from state = seed; w_i = 1 + (output_i mod 7)."""
    state = seed
    out = []
    for _ in range(n):
        state = (state + 0x9E3779B97F4A7C15) & SB_MASK64
        z = state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & SB_MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & SB_MASK64
        out.append(1 + ((z ^ (z >> 31)) % 7))
    return out


class _SbDag:
    """Own hash-consed expression DAG: one node per distinct (opcode, operands)."""

    def __init__(self) -> None:
        self.nodes: list[tuple[str, tuple]] = []
        self.index: dict[tuple[str, tuple], int] = {}
        self.defs: dict[str, int] = {}

    def node(self, op: str, args: tuple) -> int:
        key = (op, args)
        if key not in self.index:
            self.index[key] = len(self.nodes)
            self.nodes.append(key)
        return self.index[key]

    def var(self, i: int) -> int:
        return self.node("VAR", (i,))

    def add(self, a: int, b: int) -> int:
        return self.node("ADD", (a, b))

    def sub(self, a: int, b: int) -> int:
        return self.node("SUB", (a, b))

    def mul(self, a: int, b: int) -> int:
        return self.node("MUL", (a, b))

    def sq(self, a: int) -> int:
        return self.node("SQUARE", (a,))

    def sc(self, q: Fraction, a: int) -> int:
        return self.node("SCALE", (Fraction(q), a))

    def cst(self, q: Fraction) -> int:
        return self.node("CONST", (Fraction(q),))

    def intro(self, name: str, a: int) -> int:
        require(name not in self.defs, f"Suite B: duplicate definition {name}")
        nid = self.node("DEF_INTRO", (name, a))
        self.defs[name] = nid
        return nid

    def ref(self, name: str) -> int:
        require(name in self.defs, f"Suite B: unknown definition {name}")
        return self.node("DEF_REF", (name,))

    def kids(self, n: int) -> tuple:
        op, args = self.nodes[n]
        if op in ("ADD", "SUB", "MUL", "SQUARE"):
            return args
        if op in ("SCALE", "DEF_INTRO"):
            return (args[1],)
        return ()

    def deps(self, n: int) -> tuple:
        op, args = self.nodes[n]
        return (self.defs[args[0]],) if op == "DEF_REF" else self.kids(n)

    def reach(self, roots: list[int]) -> list[int]:
        seen: dict[int, bool] = {}
        todo = list(roots)
        while todo:
            n = todo.pop()
            if n not in seen:
                seen[n] = True
                todo.extend(self.deps(n))
        return sorted(seen)

    def counts(self, roots: list[int]) -> dict[str, Any]:
        reach = self.reach(roots)
        shared_ops = {op: 0 for op in SB_OPS}
        for n in reach:
            shared_ops[self.nodes[n][0]] += 1
        mult = [0] * len(self.nodes)
        for r in roots:
            mult[r] += 1
        for n in range(len(self.nodes) - 1, -1, -1):
            for c in self.kids(n):
                mult[c] += mult[n]
        tree_ops = {op: 0 for op in SB_OPS}
        for n, k in enumerate(mult):
            tree_ops[self.nodes[n][0]] += k
        return {
            "shared": len(reach),
            "shared_ops": shared_ops,
            "tree": sum(mult),
            "tree_ops": tree_ops,
        }

    def expand(self, roots: list[int], checks: list[tuple[int, dict, str]]) -> dict[str, Any]:
        """Dense expansion of every node reachable from roots; checks each (node,
        expected) pair.  Term operations: VAR/CONST 1, ADD/SUB |A|+|B|, MUL |A||B|,
        SQUARE |A|^2, SCALE |A|, DEF 0, each check |value|+|expected|."""
        val: dict[int, dict] = {}
        ops = 0
        for n in self.reach(roots):
            op, args = self.nodes[n]
            if op == "VAR":
                val[n] = _sb_x(args[0])
                ops += 1
            elif op == "CONST":
                val[n] = {(): args[0]}
                ops += 1
            elif op in ("ADD", "SUB"):
                a, b = val[args[0]], val[args[1]]
                val[n] = _sb_lin(a, b, Fraction(1 if op == "ADD" else -1))
                ops += len(a) + len(b)
            elif op in ("MUL", "SQUARE"):
                a = val[args[0]]
                b = val[args[1]] if op == "MUL" else a
                val[n] = _sb_mul(a, b)
                ops += len(a) * len(b)
            elif op == "SCALE":
                a = val[args[1]]
                val[n] = _sb_scaled(args[0], a)
                ops += len(a)
            elif op == "DEF_INTRO":
                val[n] = val[args[1]]
            else:
                val[n] = val[self.defs[args[0]]]
        for nid, expected, label in checks:
            require(val[nid] == expected, f"Suite B: {label} does not expand to its target")
            ops += len(val[nid]) + len(expected)
        stored = 0
        max_bits = 0
        for n, v in val.items():
            if self.nodes[n][0] in ("DEF_INTRO", "DEF_REF"):
                continue
            stored += len(v)
            for c in v.values():
                max_bits = max(max_bits, c.numerator.bit_length() + c.denominator.bit_length())
        return {"values": val, "term_ops": ops, "stored": stored, "max_bits": max_bits}


def _sb_chain(dag: _SbDag, ids: list[int]) -> int:
    require(len(ids) > 0, "Suite B: empty sum")
    acc = ids[0]
    for nid in ids[1:]:
        acc = dag.add(acc, nid)
    return acc


def _sb_build_target(dag: _SbDag, n: int, name: str) -> int:
    x = dag.var
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    allp = [(i, j) for i in range(n) for j in range(n)]
    if name == "T1":
        return _sb_chain(dag, [dag.sq(dag.sub(x(i), x(j))) for i, j in pairs])
    if name == "T2":
        return dag.sc(Fraction(2), _sb_chain(dag, [dag.mul(x(i), x(j)) for i, j in pairs]))
    if name == "T3":
        mean = dag.sc(Fraction(1, n), _sb_chain(dag, [x(j) for j in range(n)]))
        return dag.sc(Fraction(n), _sb_chain(dag, [dag.sq(dag.sub(x(i), mean)) for i in range(n)]))
    if name == "T4":
        return _sb_chain(dag, [dag.mul(dag.sq(x(i)), dag.sq(x(j))) for i, j in allp])
    if name == "T5":
        return _sb_chain(dag, [dag.add(dag.sq(dag.add(x(i), x(j))), dag.sq(dag.sub(x(i), x(j))))
                               for i, j in allp])
    if name == "T6":
        return _sb_chain(dag, [dag.mul(dag.sq(dag.sub(x(i), x(j))), dag.sq(x(k)))
                               for i, j in allp if i != j for k in range(n)])
    if name == "A1":
        return _sb_chain(dag, [dag.sc(Fraction(i + 2 * j + 1), dag.sq(dag.sub(x(i), x(j))))
                               for i, j in pairs])
    if name == "A2":
        return _sb_chain(dag, [dag.sc(Fraction(3 * i + j + 1), dag.mul(x(i), x(j))) for i, j in pairs])
    raise VerificationError(f"Suite B: unknown target {name}")


def _sb_build_bank(dag: _SbDag, n: int, kind: str, weights: list[int], names: list[str]) -> list[int]:
    xs = [dag.var(i) for i in range(n)]
    if kind == "split":
        return [
            dag.intro("a", xs[0]),
            dag.intro("q1", _sb_chain(dag, xs[1:])),
            dag.intro("q2", _sb_chain(dag, [dag.sq(v) for v in xs[1:]])),
        ]
    w = weights
    d1 = dag.intro(names[0], _sb_chain(dag, [xs[i] if w[i] == 1 else dag.sc(Fraction(w[i]), xs[i])
                                            for i in range(n)]))
    d2 = dag.intro(names[1], _sb_chain(dag, [dag.sq(xs[i]) if w[i] == 1
                                            else dag.sc(Fraction(w[i]), dag.sq(xs[i]))
                                            for i in range(n)]))
    r1sq = dag.sq(dag.ref(names[0]))
    d3 = dag.intro(names[2], dag.sc(Fraction(1, 2), dag.sub(r1sq, dag.ref(names[1]))))
    d4 = dag.intro(names[3], dag.sub(dag.sc(Fraction(n), dag.ref(names[1])), r1sq))
    return [d1, d2, d3, d4]


def _sb_power(dag: _SbDag, r: int, e: int) -> int:
    if e == 1:
        return r
    if e % 2 == 0:
        return dag.sq(_sb_power(dag, r, e // 2))
    return dag.mul(_sb_power(dag, r, e - 1), r)


def _sb_build_from_terms(dag: _SbDag, names: list[str], terms: list[tuple[tuple, Fraction]]) -> int:
    nodes = []
    for e, c in terms:
        factors = [_sb_power(dag, dag.ref(names[j]), ej) for j, ej in enumerate(e) if ej > 0]
        if not factors:
            nodes.append(dag.cst(c))
            continue
        acc = factors[0]
        for f in factors[1:]:
            acc = dag.mul(acc, f)
        nodes.append(acc if c == 1 else dag.sc(c, acc))
    return _sb_chain(dag, nodes)


def _sb_hand_written(dag: _SbDag, n: int, kind: str) -> dict[str, int]:
    if kind == "split":
        p1 = dag.add(dag.ref("a"), dag.ref("q1"))
        p2 = dag.add(dag.sq(dag.ref("a")), dag.ref("q2"))
        p1sq = dag.sq(p1)
        e2 = dag.sc(Fraction(1, 2), dag.sub(p1sq, p2))
        d2 = dag.sub(dag.sc(Fraction(n), p2), p1sq)
    else:
        p2, e2, d2 = dag.ref("p2"), dag.ref("e2"), dag.ref("Delta_2")
    return {
        "T1": d2,
        "T2": dag.sc(Fraction(2), e2),
        "T3": d2,
        "T4": dag.sq(p2),
        "T5": dag.sc(Fraction(4 * n), p2),
        "T6": dag.sc(Fraction(2), dag.mul(p2, d2)),
    }


def _sb_candidates(degs: list[int], tdeg: int) -> dict[tuple, bool]:
    """Every exponent vector e with sum_j e_j deg(d_j) <= tdeg."""
    out: dict[tuple, bool] = {(): True}
    for g in degs:
        nxt: dict[tuple, bool] = {}
        for e in out:
            used = sum(ei * gi for ei, gi in zip(e, degs))
            for k in range((tdeg - used) // g + 1):
                nxt[e + (k,)] = True
        out = nxt
    return out


def _sb_check_evidence(ev: Any, defs: list[dict], target: dict, points: list[list[int]],
                       label: str) -> list[tuple[tuple, Fraction]] | None:
    """Checks one (target, bank) outcome.  Member: the listed coefficients expand exactly
    to the target.  Non-member: the integer functional on point evaluations vanishes on
    every candidate product and not on the target.  Returns the terms of a member."""
    require(isinstance(ev, dict), f"Suite B: {label}: evidence must be an object")
    cands = _sb_candidates([_sb_degree(d) for d in defs], _sb_degree(target))
    if ev.get("member") is True:
        require(sorted(ev.keys()) == ["coefficients", "member"], f"Suite B: {label}: evidence keys")
        terms: list[tuple[tuple, Fraction]] = []
        seen: dict[tuple, bool] = {}
        total: dict = {}
        for pair in ev["coefficients"]:
            require(isinstance(pair, list) and len(pair) == 2, f"Suite B: {label}: malformed term")
            e = tuple(pair[0])
            c = parse_frac(pair[1])
            require(e in cands and e not in seen and c != 0, f"Suite B: {label}: term {pair} not allowed")
            seen[e] = True
            mono: dict = {(): Fraction(1)}
            for j, ej in enumerate(e):
                for _ in range(ej):
                    mono = _sb_mul(mono, defs[j])
            total = _sb_lin(total, mono, c)
            terms.append((e, c))
        require(len(terms) > 0 and total == target, f"Suite B: {label}: coefficients do not expand to the target")
        return terms
    require(ev.get("member") is False and sorted(ev.keys()) == ["functional", "member"],
            f"Suite B: {label}: evidence must state member true/false")
    lam = ev["functional"]
    require(isinstance(lam, list) and 0 < len(lam) <= len(points)
            and all(isinstance(v, int) and not isinstance(v, bool) for v in lam)
            and any(v != 0 for v in lam), f"Suite B: {label}: malformed functional")
    dvals = [[_sb_eval(d, points[i]) for d in defs] for i in range(len(lam))]
    for e in cands:
        s = Fraction(0)
        for i, li in enumerate(lam):
            if li:
                t = Fraction(li)
                for j, ej in enumerate(e):
                    t *= dvals[i][j] ** ej
                s += t
        require(s == 0, f"Suite B: {label}: functional does not vanish on product {e}")
    tv = sum((li * _sb_eval(target, points[i]) for i, li in enumerate(lam) if li), Fraction(0))
    require(tv != 0, f"Suite B: {label}: functional vanishes on the target")
    return None


def _sb_baseline(n: int, names: list[str], polys: dict[str, dict], expand: bool) -> dict[str, Any]:
    dag = _SbDag()
    roots = [_sb_build_target(dag, n, t) for t in names]
    out = {"counts": dag.counts(roots)}
    if expand:
        out["exp"] = dag.expand(roots, [(r, polys[t], f"expanded {t} N={n}") for r, t in zip(roots, names)])
    return out


def _sb_with_bank(n: int, kind: str, weights: list[int], names: list[str], tnames: list[str],
                  polys: dict[str, dict], evidence: Any, points: list[list[int]],
                  base: dict[str, Any], expand: bool, label: str) -> dict[str, Any]:
    """Own measurement of a bank: checks every evidence entry, then rebuilds the DAG with
    the definitions, the member targets from their coefficients and the non-member
    targets from their expanded constructions, and counts it."""
    require(isinstance(evidence, dict) and sorted(evidence.keys()) == sorted(tnames),
            f"Suite B: {label}: evidence must cover exactly {tnames}")
    defs = _sb_bank_polys(n, kind, weights)
    dag = _SbDag()
    intro = _sb_build_bank(dag, n, kind, weights, names)
    roots = list(intro)
    checks = []
    for t in tnames:
        terms = _sb_check_evidence(evidence[t], defs, polys[t], points, f"{label} {t}")
        if terms is None:
            roots.append(_sb_build_target(dag, n, t))
        else:
            nid = _sb_build_from_terms(dag, names, terms)
            roots.append(nid)
            checks.append((nid, polys[t], f"{label} {t}"))
    cnt = dag.counts(roots)
    out = {
        "with_bank_tree_nodes": cnt["tree"],
        "with_bank_shared_nodes": cnt["shared"],
        "with_bank_shared_op_counts": cnt["shared_ops"],
        "definition_nodes": dag.counts(intro)["shared"],
        "definitions_sn_invariant": [_sb_invariant(d, n) for d in defs],
        "delta_k_tree": base["counts"]["tree"] - cnt["tree"],
        "delta_k_shared": base["counts"]["shared"] - cnt["shared"],
        "delta_k_tree_baseline_vs_shared_bank": base["counts"]["tree"] - cnt["shared"],
        "members": [evidence[t]["member"] for t in tnames],
    }
    if expand:
        exp = dag.expand(roots, checks)
        for d, i in zip(defs, intro):
            require(exp["values"][i] == d, f"Suite B: {label}: definition expansion mismatch")
        out["exp"] = exp
    return out


def _sb_require_equal(label: str, got: Any, expected: dict[str, Any]) -> None:
    require(isinstance(got, dict), f"Suite B: {label} must be an object")
    require(sorted(got.keys()) == sorted(expected.keys()),
            f"Suite B: {label}: keys {sorted(got.keys())} != {sorted(expected.keys())}")
    for k in sorted(expected.keys()):
        require(got[k] == expected[k], f"Suite B: {label}: {k} = {got[k]!r}, recomputed {expected[k]!r}")


def _sb_points(raw: Any, n: int, label: str) -> list[list[int]]:
    require(isinstance(raw, list) and all(isinstance(p, list) and len(p) == n and
                                          all(isinstance(v, int) and not isinstance(v, bool) for v in p)
                                          for p in raw), f"Suite B: {label}: malformed evaluation points")
    return raw


def _sb_points_needed(evidence_sets: list[dict]) -> int:
    m = 0
    for ev in evidence_sets:
        for e in ev.values():
            if isinstance(e, dict) and e.get("member") is False and isinstance(e.get("functional"), list):
                m = max(m, len(e["functional"]))
    return m


def _sb_signs(values: list[int]) -> dict[str, int]:
    return {
        "negative": sum(1 for v in values if v < 0),
        "zero": sum(1 for v in values if v == 0),
        "positive": sum(1 for v in values if v > 0),
        "min": min(values),
        "max": max(values),
    }


def _sb_summary(meas: dict[str, Any], evidence: dict) -> dict[str, Any]:
    return {
        "with_bank_tree_nodes": meas["with_bank_tree_nodes"],
        "with_bank_shared_nodes": meas["with_bank_shared_nodes"],
        "definition_nodes": meas["definition_nodes"],
        "definitions_sn_invariant": meas["definitions_sn_invariant"],
        "delta_k_tree": meas["delta_k_tree"],
        "delta_k_shared": meas["delta_k_shared"],
        "delta_k_tree_baseline_vs_shared_bank": meas["delta_k_tree_baseline_vs_shared_bank"],
        "targets": evidence,
    }


def verify_symmetric_identities_ground(n: int) -> None:
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    xs = [Fraction(primes[i], i + 2) for i in range(n)]
    p1 = sum(xs, Fraction(0, 1))
    p2 = sum((x * x for x in xs), Fraction(0, 1))
    e2 = (p1 * p1 - p2) / 2
    delta2 = n * p2 - p1 * p1

    t1_lhs = sum((xs[i] - xs[j]) ** 2 for i in range(n) for j in range(i + 1, n))
    require(t1_lhs == delta2, f"T1 identity failed at N={n}")

    t2_lhs = 2 * sum(xs[i] * xs[j] for i in range(n) for j in range(i + 1, n))
    require(t2_lhs == 2 * e2, f"T2 identity failed at N={n}")

    t3_lhs = n * sum((n * x - p1) ** 2 for x in xs)
    require(t3_lhs == (n * n) * delta2, f"T3 identity failed at N={n}")

    t4_lhs = sum((xs[i] * xs[j]) ** 2 for i in range(n) for j in range(n))
    require(t4_lhs == p2 * p2, f"T4 identity failed at N={n}")

    t5_lhs = sum(
        (xs[i] + xs[j]) ** 2 + (xs[i] - xs[j]) ** 2
        for i in range(n)
        for j in range(n)
    )
    require(t5_lhs == 4 * n * p2, f"T5 identity failed at N={n}")

    t6_lhs = sum(
        ((xs[i] - xs[j]) ** 2) * (xs[k] ** 2)
        for i in range(n)
        for j in range(n)
        for k in range(n)
    )
    require(t6_lhs == 2 * p2 * delta2, f"T6 identity failed at N={n}")


def verify_suite_b_row(row: Any, n: int) -> dict[str, Any]:
    """Recomputes every field of one scaling row from n; returns the recomputed row."""
    require(isinstance(row, dict) and row.get("N") == n, f"Suite B: row for N={n} missing")
    verify_symmetric_identities_ground(n)
    cf = _sb_closed_forms(n)
    polys = _sb_target_polys(n)
    base = _sb_baseline(n, SB_TARGETS, polys, expand=True)
    bank = _sb_with_bank(n, "power_sum", [1] * n, SB_POWER_SUM, SB_TARGETS, polys, row.get("targets"),
                         [], base, expand=True, label=f"N={n} power-sum bank")
    require(all(bank["members"]), f"Suite B: N={n}: every target must be a member of the power-sum bank")
    hdag = _SbDag()
    hintro = _sb_build_bank(hdag, n, "power_sum", [1] * n, SB_POWER_SUM)
    hand = _sb_hand_written(hdag, n, "power_sum")
    hroots = list(hintro) + [hand[t] for t in SB_TARGETS]
    hdag.expand(hroots, [(hand[t], polys[t], f"hand-written {t} N={n}") for t in SB_TARGETS])
    hand_nodes = hdag.counts(hroots)["shared"]
    a, b, c = base["counts"]["tree"], base["counts"]["shared"], bank["with_bank_shared_nodes"]
    own = {
        "tree_nodes": a,
        "shared_nodes": b,
        "bank_nodes": c,
        "bank_tree_nodes": bank["with_bank_tree_nodes"],
        "bank_definition_nodes": bank["definition_nodes"],
        "hand_written_bank_nodes": hand_nodes,
    }
    for k, v in own.items():
        require(v == cf[k], f"Suite B: N={n}: own construction {k}={v} != closed form {cf[k]}")
    distinct: list[dict] = []
    for t in SB_TARGETS:
        if all(polys[t] != q for q in distinct):
            distinct.append(polys[t])
    expected = dict(own)
    expected.update({
        "N": n,
        "delta_k_tree": a - c,
        "delta_k_shared": b - c,
        "ratio_tree_over_bank": _sb_fs(Fraction(a, c)),
        "ratio_shared_over_bank": _sb_fs(Fraction(b, c)),
        "tree_op_counts": base["counts"]["tree_ops"],
        "shared_op_counts": base["counts"]["shared_ops"],
        "bank_op_counts": bank["with_bank_shared_op_counts"],
        "shared_stored_terms": base["exp"]["stored"],
        "bank_stored_terms": bank["exp"]["stored"],
        "shared_max_coefficient_bits": base["exp"]["max_bits"],
        "bank_max_coefficient_bits": bank["exp"]["max_bits"],
        "shared_oracle_term_ops": base["exp"]["term_ops"],
        "bank_oracle_term_ops": bank["exp"]["term_ops"],
        "bank_definitions_sn_invariant": bank["definitions_sn_invariant"],
        "targets_sn_invariant": [_sb_invariant(polys[t], n) for t in SB_TARGETS],
        "distinct_target_polynomials": len(distinct),
        "targets": row.get("targets"),
    })
    _sb_require_equal(f"scaling row N={n}", row, expected)
    require(all(expected["bank_definitions_sn_invariant"]), f"Suite B: N={n}: bank not S_N-invariant")
    return expected


def verify_suite_b_crossover(cross: Any) -> dict[str, Any]:
    """Own scan from N = 2: smallest N with Delta-K > 0 against each baseline, using the
    own constructions (bank side: hand-written forms, checked by expansion)."""
    found: dict[str, Any] = {"tree": None, "shared": None}
    for n in range(2, 14):
        if found["tree"] is not None and found["shared"] is not None:
            break
        polys = _sb_target_polys(n)
        base = _sb_baseline(n, SB_TARGETS, polys, expand=False)["counts"]
        dag = _SbDag()
        intro = _sb_build_bank(dag, n, "power_sum", [1] * n, SB_POWER_SUM)
        hand = _sb_hand_written(dag, n, "power_sum")
        roots = list(intro) + [hand[t] for t in SB_TARGETS]
        dag.expand(roots, [(hand[t], polys[t], f"crossover {t} N={n}") for t in SB_TARGETS])
        c = dag.counts(roots)["shared"]
        if found["tree"] is None and base["tree"] - c > 0:
            found["tree"] = n
        if found["shared"] is None and base["shared"] - c > 0:
            found["shared"] = n
    expected = {
        "smallest_n_accepted": 2,
        "smallest_n_delta_k_tree_positive": found["tree"],
        "smallest_n_delta_k_shared_positive": found["shared"],
    }
    _sb_require_equal("crossover", cross, expected)
    return expected


def verify_suite_b_random_null(sec: Any) -> dict[str, Any]:
    n = SB_CONTROL_N
    require(isinstance(sec, dict) and isinstance(sec.get("trials"), list), "Suite B: random null missing")
    points = _sb_points(sec.get("evaluation_points"), n, "random null")
    polys = _sb_target_polys(n)
    base = _sb_baseline(n, SB_TARGETS, polys, expand=False)
    trials = []
    for i, seed in enumerate(range(1, SB_SEEDS + 1)):
        got = sec["trials"][i] if i < len(sec["trials"]) else {}
        w = _sb_weights(seed, n)
        ev = got.get("targets") if isinstance(got, dict) else None
        meas = _sb_with_bank(n, "power_sum", w, SB_RANDOM, SB_TARGETS, polys, ev, points, base,
                             expand=False, label=f"random bank seed {seed}")
        exp = {"seed": seed, "weights": w}
        exp.update(_sb_summary(meas, ev))
        trials.append(exp)
    expected = {
        "N": n,
        "B": SB_SEEDS,
        "baseline_tree_nodes": base["counts"]["tree"],
        "baseline_shared_nodes": base["counts"]["shared"],
        "evaluation_points": points,
        "trials": trials,
        "delta_k_shared_counts": _sb_signs([t["delta_k_shared"] for t in trials]),
        "delta_k_tree_counts": _sb_signs([t["delta_k_tree"] for t in trials]),
        "delta_k_tree_baseline_vs_shared_bank_counts":
            _sb_signs([t["delta_k_tree_baseline_vs_shared_bank"] for t in trials]),
    }
    require(len(points) == _sb_points_needed([t["targets"] for t in trials]),
            "Suite B: random null: number of evaluation points")
    _sb_require_equal("random-bank null", sec, expected)
    return expected


def verify_suite_b_asymmetric(sec: Any) -> dict[str, Any]:
    n = SB_CONTROL_N
    require(isinstance(sec, dict), "Suite B: asymmetric control missing")
    points = _sb_points(sec.get("evaluation_points"), n, "asymmetric control")
    polys = _sb_asym_polys(n)
    base = _sb_baseline(n, SB_ASYM, polys, expand=True)
    meas = _sb_with_bank(n, "power_sum", [1] * n, SB_POWER_SUM, SB_ASYM, polys, sec.get("targets"),
                         points, base, expand=False, label="asymmetric control")
    expected = {
        "N": n,
        "targets_sn_invariant": [_sb_invariant(polys[t], n) for t in SB_ASYM],
        "baseline_tree_nodes": base["counts"]["tree"],
        "baseline_shared_nodes": base["counts"]["shared"],
        "evaluation_points": points,
    }
    expected.update(_sb_summary(meas, sec.get("targets")))
    require(len(points) == _sb_points_needed([expected["targets"]]),
            "Suite B: asymmetric control: number of evaluation points")
    _sb_require_equal("asymmetric control", sec, expected)
    return expected


def verify_suite_b_split(sec: Any) -> dict[str, Any]:
    n = SB_CONTROL_N
    require(isinstance(sec, dict), "Suite B: split-bank control missing")
    points = _sb_points(sec.get("evaluation_points"), n, "split-bank control")
    polys = _sb_target_polys(n)
    base = _sb_baseline(n, SB_TARGETS, polys, expand=False)
    meas = _sb_with_bank(n, "split", [], SB_SPLIT, SB_TARGETS, polys, sec.get("targets"), points,
                         base, expand=True, label="split bank")
    hdag = _SbDag()
    hintro = _sb_build_bank(hdag, n, "split", [], SB_SPLIT)
    hand = _sb_hand_written(hdag, n, "split")
    hroots = list(hintro) + [hand[t] for t in SB_TARGETS]
    hdag.expand(hroots, [(hand[t], polys[t], f"split hand-written {t}") for t in SB_TARGETS])
    hand_nodes = hdag.counts(hroots)["shared"]
    cf = _sb_closed_forms(n)
    require(hand_nodes == cf["split_hand_written_nodes"], "Suite B: split hand-written count != closed form")
    best = min(meas["with_bank_shared_nodes"], hand_nodes)
    expected = {"N": n, "baseline_shared_nodes": base["counts"]["shared"], "evaluation_points": points}
    expected.update(_sb_summary(meas, sec.get("targets")))
    expected.update({
        "hand_written_shared_nodes": hand_nodes,
        "power_sum_bank_nodes": cf["bank_nodes"],
        "split_bank_not_larger": best <= cf["bank_nodes"],
        "statement": sec.get("statement"),
    })
    require(len(points) == _sb_points_needed([expected["targets"]]),
            "Suite B: split control: number of evaluation points")
    _sb_require_equal("split-bank control", sec, expected)
    stmt = sec.get("statement")
    phrase = "invariance of the definitions is not what produces the compression"
    require(isinstance(stmt, str) and (phrase in stmt) == (best <= cf["bank_nodes"])
            and f"gives {best} nodes against {cf['bank_nodes']}" in stmt,
            "Suite B: split-bank statement does not match the recomputed comparison")
    return expected


def verify_suite_b_gates(rows: list[dict[str, Any]]) -> None:
    """Gates on recomputed rows: Delta-K > 0 against both baselines at every N; Delta-K
    and both ratios strictly increasing; (b)/(c) >= 10 at N = 10; the membership
    procedure's DAG not larger than the hand-written one."""
    prev: dict[str, Any] | None = None
    for r in rows:
        n = r["N"]
        require(r["delta_k_tree"] > 0 and r["delta_k_shared"] > 0, f"Suite B: N={n}: Delta-K not positive")
        require(r["bank_nodes"] <= r["hand_written_bank_nodes"],
                f"Suite B: N={n}: procedure larger than hand-written derivation")
        if prev is not None:
            for k in ("delta_k_tree", "delta_k_shared"):
                require(r[k] > prev[k], f"Suite B: N={n}: {k} not strictly increasing")
            for k in ("ratio_tree_over_bank", "ratio_shared_over_bank"):
                require(parse_frac(r[k]) > parse_frac(prev[k]), f"Suite B: N={n}: {k} not strictly increasing")
        if n == 10:
            require(parse_frac(r["ratio_shared_over_bank"]) >= 10, "Suite B: N=10: (b)/(c) < 10")
        prev = r


def verify_suite_b(suite_b: dict[str, Any]) -> dict[str, Any]:
    expected_keys = [
        "accounting", "asymmetric_target_control", "bank", "crossover",
        "membership_max_support_searched", "random_bank_null", "scaling",
        "split_bank_control", "suite", "theorem_family",
    ]
    require(isinstance(suite_b, dict) and sorted(suite_b.keys()) == expected_keys,
            f"Suite B: unexpected keys {sorted(suite_b.keys()) if isinstance(suite_b, dict) else suite_b!r}")
    require(suite_b["suite"] == "Suite_B_definition_bank_node_counts", "Suite B: suite name")
    require(isinstance(suite_b["theorem_family"], list) and len(suite_b["theorem_family"]) == 6,
            "Suite B: six targets expected")
    require(isinstance(suite_b["bank"], dict) and suite_b["bank"].get("names") == SB_POWER_SUM,
            "Suite B: bank names")
    scaling = suite_b["scaling"]
    require(isinstance(scaling, list) and [r.get("N") for r in scaling] == SB_GRID, "Unexpected N grid in Suite B")
    rows = [verify_suite_b_row(row, n) for row, n in zip(scaling, SB_GRID)]
    verify_suite_b_gates(rows)
    cross = verify_suite_b_crossover(suite_b["crossover"])
    rnd = verify_suite_b_random_null(suite_b["random_bank_null"])
    asym = verify_suite_b_asymmetric(suite_b["asymmetric_target_control"])
    split = verify_suite_b_split(suite_b["split_bank_control"])
    by_n = {r["N"]: r for r in rows}
    keys = ("tree_nodes", "shared_nodes", "bank_nodes", "ratio_tree_over_bank", "ratio_shared_over_bank")
    return {
        "rows_recomputed_ns": SB_GRID,
        "n10": {k: by_n[10][k] for k in keys},
        "n12": {k: by_n[12][k] for k in keys},
        "crossover": cross,
        "random_bank_delta_k_shared": rnd["delta_k_shared_counts"],
        "asymmetric_delta_k_tree_shared_mixed": [
            asym["delta_k_tree"], asym["delta_k_shared"], asym["delta_k_tree_baseline_vs_shared_bank"]],
        "split_bank_nodes_procedure_hand_written": [
            split["with_bank_shared_nodes"], split["hand_written_shared_nodes"]],
        "power_sum_bank_nodes_n8": split["power_sum_bank_nodes"],
    }


def verify_suite_c(suite_c: dict[str, Any]) -> dict[str, Any]:
    terms = suite_c["proof_terms"]
    by_name = {t["name"]: t for t in terms}
    expected = {
        "P1_SquareBinomial",
        "P2_DiffSquares",
        "P3_SchurIdentity",
        "P4_TightControl_Null",
    }
    require(set(by_name.keys()) == expected, f"Unexpected Suite C terms: {set(by_name.keys())}")

    for name in sorted(expected):
        t = by_name[name]
        amb = set(t["ambient_axioms"])
        minimal = set(t["minimal_footprint"])
        pruned = set(t["pruned_axioms"])
        require(minimal.isdisjoint(pruned), f"{name}: minimal & pruned overlap")
        require(minimal | pruned == amb, f"{name}: minimal U pruned != ambient")
        require(len(pruned) == t["pruned_count"], f"{name}: pruned_count mismatch")
        require(t["min_footprint_checks"] is True, f"{name}: min_footprint_checks false")
        require(t["drop_one_all_failed"] is True, f"{name}: drop_one_all_failed false")
        require(set(t["drop_one_reasons"].keys()) == minimal, f"{name}: drop_one keys mismatch")
        for ax, reason in t["drop_one_reasons"].items():
            require(reason == f"MISSING_AXIOM:{ax}", f"{name}: unexpected drop-one reason {reason}")

    for x in range(0, 5):
        for y in range(0, 5):
            require((x + y) * (x + y) == x * x + (x * y + x * y) + y * y, "P1 failed on N")
            require(1 + y != 0, "N unexpectedly has additive inverse for 1")
            require(2 * y != 1, "N unexpectedly has multiplicative inverse for 2")
    for x in range(-3, 4):
        for y in range(-3, 4):
            require((x - y) * (x + y) == x * x - y * y, "P2 failed on Z")
            require(2 * y != 1, "Z unexpectedly has multiplicative inverse for 2")
            for z in range(-2, 3):
                for a in range(-2, 5):
                    lhs = 2 * (a * x * x + 2 * y * y + 3 * z * z - 2 * x * y - 2 * x * z - 4 * y * z)
                    rhs = (2 * a - 9) * x * x + (2 * y - 2 * z - x) ** 2 + 2 * (z - 2 * x) ** 2
                    require(lhs == rhs, "P3 Schur SOS identity failed on Z")

    require(by_name["P4_TightControl_Null"]["pruned_count"] == 0, "P4 tight control had false prune")

    di1 = suite_c["di1_axiom_inflation_guard"]
    require(di1["all_planted_inflations_caught"] is True, "DI-1 flag false")
    caught = 0
    admitted = 0
    for c in di1["cases"]:
        base_set = set(c["base_axioms"])
        ef_set = set(c["ef_axioms"])
        inflated = sorted(ef_set - base_set)
        require(inflated == c["inflated_axioms"], f"DI-1 inflated mismatch on {c['case']}")
        if inflated:
            require(c["verdict"] == "AXIOM_INFLATION_DETECTED_REJECTED", f"DI-1 failed on {c['case']}")
            caught += 1
        else:
            require(c["verdict"] == "ADMITTED", f"DI-1 falsely rejected {c['case']}")
            admitted += 1
    require(caught == 2 and admitted == 1, f"DI-1 case counts unexpected: {caught}/{admitted}")

    return {
        "proof_terms_verified": 4,
        "tight_control_false_drops": 0,
        "di1_planted_caught": f"{caught}/2",
        "di1_clean_admitted": f"{admitted}/1",
    }


def verify_lean_tree_hygiene(lean_dir: Path) -> dict[str, Any]:
    lean_files = sorted((lean_dir / "VergeCore").glob("*.lean")) + [lean_dir / "VergeCore.lean"]
    require(len(lean_files) == 6, f"Expected 6 VergeCore Lean modules, found {len(lean_files)}")

    forbidden_patterns = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*axiom\b", "axiom"),
        (r"\bunsafe\b", "unsafe"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bby\s+grind\b", "by grind"),
        (r"\bby\s+omega\b", "by omega"),
        (r"\bby\s+simp\b", "by simp"),
        (r"\bby\s+dsimp\b", "by dsimp"),
        (r"^\s*import\s+Mathlib", "import Mathlib"),
        (r"^\s*import\s+Lean", "import Lean"),
    ]

    pub_thms: list[str] = []
    hasher = hashlib.sha256()
    for lp in lean_files:
        src = lp.read_text(encoding="utf-8")
        hasher.update(lp.name.encode("utf-8"))
        hasher.update(src.encode("utf-8"))
        require(re.search(r"/home/[a-zA-Z0-9_.-]+", src) is None, f"Host path leak in {lp.name}")
        code_no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_no_block)
        for pat, label in forbidden_patterns:
            require(
                re.search(pat, code_only, flags=re.M) is None,
                f"Forbidden token {label!r} found in {lp.name}",
            )
        pub_thms.extend(re.findall(r"^theorem\s+([A-Za-z0-9_']+)", code_only, flags=re.M))

    required_thms = {
        "lakatos_schur_sos_identity",
        "lakatos_schur_psd_of_ge",
        "lakatos_schur_refute_witness_eval",
        "lakatos_schur_refute_of_lt",
        "lakatos_schur_sharp_dichotomy",
        "lakatos_rayleigh_tighten_no_overshoot",
        "lakatos_rayleigh_below_cut_iff",
        "lakatos_rayleigh_rational_cut_strict_progress",
        "ef_delta_k_pos_iff",
        "ef_quadratic_family_crossover",
        "ef_cubic_superlinear_dominance",
        "ef_null_definition_penalty",
        "ef_amortization_monotone",
        "m9_weakest_theory_sound",
        "m9_drop_required_breaks",
        "m9_prune_dead_hypothesis",
        "m3_m9_di1_axiom_inflation_rejected",
        "eq_derivable_weaken",
        "eq_derivable_sound",
        "eq_countermodel_refutes_derivability",
        "m14_zero_distortion_iff_sound",
        "m14_monotone_refinement_preserves_zero",
        "m14_nonzero_distortion_breaks_soundness",
        "m14_pareto_dominance_at_zero_distortion",
    }
    missing = sorted(required_thms - set(pub_thms))
    require(not missing, f"Missing required Lean theorems: {missing}")
    require(len(pub_thms) == 78, f"Expected 78 public theorems in VergeCore, got {len(pub_thms)}")

    verify_src = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    printed_count = len(re.findall(r"^#print axioms\s+", verify_src, flags=re.M))
    require(printed_count == 78, f"VerifyAxioms.lean prints {printed_count} theorems, expected 78")

    return {
        "lean_modules_checked": len(lean_files),
        "public_theorems_declared": len(pub_thms),
        "verify_axioms_entries": printed_count,
        "required_key_theorems_present": f"{len(required_thms)}/{len(required_thms)}",
        "lean_tree_sha256": hasher.hexdigest(),
    }


def verify_python_ast_hygiene(repo_root: Path) -> dict[str, Any]:
    py_files = sorted((repo_root / "verge").glob("*.py")) + sorted((repo_root / "tests").glob("*.py"))
    require(len(py_files) >= 6, "Expected verge package + tests Python files")
    for pf in py_files:
        src = pf.read_text(encoding="utf-8")
        require(re.search(r"/home/[a-zA-Z0-9_.-]+", src) is None, f"Host path leak in {pf.name}")
        tree = ast.parse(src, filename=str(pf))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise VerificationError(f"Bare assert forbidden in {pf.name}:{node.lineno}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise VerificationError(f"Float literal forbidden in {pf.name}:{node.lineno}")
    return {"python_files_audited": len(py_files), "float_literals": 0, "bare_asserts": 0}


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    with tempfile.TemporaryDirectory(prefix="verge_indep_verify_") as tmp_dir:
        cert_path = Path(tmp_dir) / "verge_stage1_cert.json"
        env = dict(os.environ)
        env["PYTHONPATH"] = str(repo_root)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            [sys.executable, "-B", "-m", "verge.cli", "--out", str(cert_path)],
            cwd=str(repo_root),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(
            proc.returncode == 0,
            f"verge.cli failed (rc={proc.returncode}): {proc.stderr or proc.stdout}",
        )
        raw_bytes = cert_path.read_bytes()
        cert_sha256 = hashlib.sha256(raw_bytes).hexdigest()
        data = json.loads(raw_bytes.decode("utf-8"), parse_float=reject_float)

    require(data.get("schema_version") == "verge-stage1-exact-q-v1", "Unexpected schema_version")
    summary = {
        "verdict": "PASS",
        "cert_sha256": cert_sha256,
        "suite_a": verify_suite_a(data["suite_a_m13_lakatos"]),
        "suite_b": verify_suite_b(data["suite_b_m3_ef_compression"]),
        "suite_c": verify_suite_c(data["suite_c_m9_reverse_math"]),
        "lean_static": verify_lean_tree_hygiene(repo_root / "lean"),
        "python_ast": verify_python_ast_hygiene(repo_root),
    }
    print(json.dumps(summary, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
