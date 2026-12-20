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


def verify_suite_b(suite_b: dict[str, Any]) -> dict[str, Any]:
    scaling = suite_b["scaling"]
    expected_ns = [3, 4, 5, 6, 8, 10, 12]
    require([row["N"] for row in scaling] == expected_ns, "Unexpected N grid in Suite B")

    prev_delta = -1
    prev_ratio = Fraction(0, 1)
    n10_ratio = Fraction(0, 1)
    n12_ratio = Fraction(0, 1)

    for row in scaling:
        n = row["N"]
        verify_symmetric_identities_ground(n)
        ef_tot = row["ef_def_nodes"] + row["ef_factored_proof_nodes"]
        require(ef_tot == row["ef_total_nodes"], f"N={n}: ef_total_nodes mismatch")
        delta_k = row["frege_nodes"] - ef_tot
        require(delta_k == row["delta_k"], f"N={n}: delta_k mismatch")
        require(delta_k > prev_delta, f"N={n}: delta_k not strictly increasing")
        prev_delta = delta_k

        ratio = Fraction(row["frege_nodes"], ef_tot)
        require(ratio == parse_frac(row["compression_ratio_exact"]), f"N={n}: ratio mismatch")
        require(ratio > prev_ratio, f"N={n}: compression ratio not strictly increasing")
        prev_ratio = ratio
        if n == 10:
            n10_ratio = ratio
        if n == 12:
            n12_ratio = ratio

        bit_ratio = Fraction(row["frege_total_coeff_bits"], row["ef_total_coeff_bits"])
        require(bit_ratio == parse_frac(row["di3_bit_compression_exact"]), f"N={n}: bit ratio mismatch")
        require(bit_ratio > 1, f"N={n}: bit ratio not > 1")

        irrev_ratio = Fraction(row["ef_irreversible_steps"], row["frege_irreversible_steps"])
        require(irrev_ratio == parse_frac(row["m16_irrev_ratio_ef_over_frege"]), f"N={n}: M16 mismatch")
        require(irrev_ratio < 1, f"N={n}: M16 EF irrev steps not < Frege")

    require(n10_ratio >= 10, f"Stage-1 M3 kill gate failed: N=10 ratio {n10_ratio} < 10")

    null_rand = suite_b["matched_null_random_defs"]
    require(null_rand["B"] == 20, "Matched Null 1 B != 20")
    require(null_rand["strictly_negative_count"] == 20, "Matched Null 1 not 20/20 negative")
    require(null_rand["all_strictly_negative"] is True, "Matched Null 1 flag false")
    require(null_rand["max_delta_k"] < 0, "Matched Null 1 max_delta_k >= 0")

    null_asym = suite_b["matched_null_asymmetric_targets"]
    require(null_asym["asymmetric_targets_break_SN"] is True, "Matched Null 2 SN flag false")
    require(null_asym["non_compressing_verified"] is True, "Matched Null 2 flag false")
    require(null_asym["delta_k"] <= 0, "Matched Null 2 delta_k > 0")

    return {
        "ground_identities_verified_ns": expected_ns,
        "n10_exact_ratio": str(n10_ratio),
        "n12_exact_ratio": str(n12_ratio),
        "random_nulls_negative": "20/20",
        "asymmetric_null_delta_k": null_asym["delta_k"],
    }


# Suite C: an equational proof checker and finite-structure evaluator written for this file.
# Terms are ("V", name), ("C", 0), ("C", 1), ("+", s, t), ("*", s, t) and ("~", s) (additive
# inverse). The expected axiom statements, goals and ambient lists below are this file's own
# statement of what Suite C is about; everything else is recomputed from the certificate.

SUITE_C_AXIOMS = {
    "ADD_ASSOC": "(a + b) + c = a + (b + c)",
    "ADD_COMM": "a + b = b + a",
    "ADD_ZERO": "a + 0 = a",
    "ADD_INV": "a + -a = 0",
    "MUL_ASSOC": "(a*b)*c = a*(b*c)",
    "MUL_COMM": "a*b = b*a",
    "MUL_ONE": "a*1 = a",
    "DISTRIB": "a*(b + c) = a*b + a*c",
}
SUITE_C_ALL = list(SUITE_C_AXIOMS)
SUITE_C_GOALS = {
    "P1_SquareBinomial": ("(x + y)*(x + y)", "x*x + (x*y + x*y) + y*y"),
    "P2_DiffSquares": ("(x + -y)*(x + y)", "x*x + -(y*y)"),
    "P3_SchurIdentity": (
        "2*(a*x^2 + 2*y^2 + 3*z^2 - 2*x*y - 4*y*z - 2*x*z)",
        "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z - 2*x)^2",
    ),
    "P4_TightControl_Null": ("a + (b + 0)", "b + a"),
}
SUITE_C_AMBIENT = {
    "P1_SquareBinomial": SUITE_C_ALL,
    "P2_DiffSquares": SUITE_C_ALL,
    "P3_SchurIdentity": SUITE_C_ALL,
    "P4_TightControl_Null": ["ADD_ZERO", "ADD_COMM"],
}
SUITE_C_TIGHT = "P4_TightControl_Null"
SUITE_C_DI1_GOAL = ("0 + a", "a")
SUITE_C_NEGATIVE_CONTROLS = [
    "zero_eq_one_by_ADD_COMM",
    "zero_eq_one_by_REFL",
    "P1_every_label_MUL_ONE",
    "P1_first_two_steps_merged",
    "P4_without_ADD_ZERO_in_ambient",
]
SUITE_C_CROSS_CHECK_LIMIT = 5000


SUITE_C_TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_]*|[0-9]+|[-+*()^]|[ \t\r\n]+|.", re.S)


def suite_c_tokens(text: Any) -> list[str]:
    require(isinstance(text, str), f"Suite C: expression is not a string: {text!r}")
    out = [tok for tok in SUITE_C_TOKEN.findall(text) if tok[0] not in " \t\r\n"]
    for tok in out:
        if len(tok) == 1:
            require(tok.isascii() and (tok.isalnum() or tok in "_-+*()^"), f"Suite C: character {tok!r} in {text[:60]!r}")
    return out


def suite_c_parse(text: Any, notation: bool = False) -> tuple:
    """Shunting-yard parser. notation=True also accepts numerals >= 2, '^2' and binary '-'."""
    prec = {"+": 1, "b-": 1, "*": 2, "u-": 3}
    out: list[tuple] = []
    ops: list[str] = []

    def apply(op: str) -> None:
        if op == "u-":
            require(len(out) >= 1, "Suite C: dangling '-'")
            out.append(("~", out.pop()))
            return
        require(len(out) >= 2, f"Suite C: operator {op} lacks an operand")
        right = out.pop()
        left = out.pop()
        if op == "b-":
            out.append(("+", left, ("~", right)))
        else:
            out.append((op, left, right))

    toks = suite_c_tokens(text)
    require(toks, "Suite C: empty expression")
    expect_operand = True
    i = 0
    while i < len(toks):
        tok = toks[i]
        if expect_operand:
            if tok == "(":
                ops.append("(")
            elif tok == "-":
                ops.append("u-")
            elif tok[0].isdigit():
                require(tok.isdigit(), f"Suite C: bad numeral {tok!r}")
                value = int(tok)
                require(notation or value in (0, 1), f"Suite C: numeral {tok!r} outside the term language")
                if value <= 1:
                    out.append(("C", value))
                else:
                    term: tuple = ("C", 1)
                    for _ in range(value - 1):
                        term = ("+", term, ("C", 1))
                    out.append(term)
                expect_operand = False
            elif tok[0].isalpha() or tok[0] == "_":
                out.append(("V", tok))
                expect_operand = False
            else:
                raise VerificationError(f"Suite C: unexpected {tok!r} in {text!r}")
        else:
            if tok == ")":
                while ops and ops[-1] != "(":
                    apply(ops.pop())
                require(bool(ops), f"Suite C: unbalanced ')' in {text!r}")
                ops.pop()
            elif tok == "^":
                require(notation and i + 1 < len(toks) and toks[i + 1] == "2", f"Suite C: bad '^' in {text!r}")
                base = out.pop()
                out.append(("*", base, base))
                i += 1
            elif tok in ("+", "*") or (tok == "-" and notation):
                op = "b-" if tok == "-" else tok
                while ops and ops[-1] != "(" and prec[ops[-1]] >= prec[op]:
                    apply(ops.pop())
                ops.append(op)
                expect_operand = True
            else:
                raise VerificationError(f"Suite C: unexpected {tok!r} in {text!r}")
        i += 1
    require(not expect_operand, f"Suite C: incomplete expression {text!r}")
    while ops:
        op = ops.pop()
        require(op != "(", f"Suite C: unbalanced '(' in {text!r}")
        apply(op)
    require(len(out) == 1, f"Suite C: not one expression: {text!r}")
    height = 0
    todo = [(out[0], 1)]
    while todo:
        node, h = todo.pop()
        height = max(height, h)
        if node[0] in ("+", "*", "~"):
            todo.extend((sub, h + 1) for sub in node[1:])
    require(height <= 300, f"Suite C: term higher than 300: {text[:60]!r}")
    return out[0]


def suite_c_equation(text: str, notation: bool = False) -> tuple[tuple, tuple]:
    sides = text.split("=")
    require(len(sides) == 2, f"Suite C: not an equation: {text!r}")
    return (suite_c_parse(sides[0], notation), suite_c_parse(sides[1], notation))


SUITE_C_SCHEMAS = {label: suite_c_equation(text) for label, text in SUITE_C_AXIOMS.items()}


def suite_c_bind(pattern: tuple, term: tuple, env: dict[str, tuple]) -> bool:
    if pattern[0] == "V":
        if pattern[1] in env:
            return env[pattern[1]] == term
        env[pattern[1]] = term
        return True
    if pattern[0] != term[0] or len(pattern) != len(term):
        return False
    if pattern[0] == "C":
        return pattern[1] == term[1]
    for p, t in zip(pattern[1:], term[1:]):
        if not suite_c_bind(p, t, env):
            return False
    return True


def suite_c_instance(label: str, old: tuple, new: tuple) -> bool:
    if label == "REFL":
        return old == new
    left, right = SUITE_C_SCHEMAS[label]
    env: dict[str, tuple] = {}
    if suite_c_bind(left, old, env) and suite_c_bind(right, new, env):
        return True
    env = {}
    return suite_c_bind(right, old, env) and suite_c_bind(left, new, env)


def suite_c_get(term: tuple, path: list[int]) -> tuple:
    for k in path:
        require(term[0] in ("+", "*", "~") and 1 <= k < len(term), "Suite C: step position outside the term")
        term = term[k]
    return term


def suite_c_set(term: tuple, path: list[int], new: tuple) -> tuple:
    if not path:
        return new
    k = path[0]
    parts = list(term)
    parts[k] = suite_c_set(term[k], path[1:], new)
    return tuple(parts)


def suite_c_replay(proof: dict[str, Any], ambient: list[str], where: str) -> dict[str, Any]:
    """Re-check every step of a certificate proof. Returns its goal, step count and footprint."""
    require(isinstance(proof, dict), f"{where}: proof is not an object")
    start = suite_c_parse(proof.get("goal_lhs"))
    goal_rhs = suite_c_parse(proof.get("goal_rhs"))
    steps = proof.get("steps")
    require(isinstance(steps, list) and steps, f"{where}: no steps")
    cur = start
    cited: list[str] = []
    for k, st in enumerate(steps):
        require(isinstance(st, dict), f"{where}: step {k} is not an object")
        label = st.get("axiom")
        require(label == "REFL" or label in ambient, f"{where}: step {k} cites {label!r}, not in the ambient list")
        at = st.get("at")
        require(isinstance(at, str), f"{where}: step {k} position is not a string")
        parts = at.split(".") if at else []
        require(all(x in ("1", "2") for x in parts), f"{where}: step {k} position {at!r} is not a path")
        path = [int(x) for x in parts]
        old = suite_c_parse(st.get("old"))
        new = suite_c_parse(st.get("new"))
        require(suite_c_get(cur, path) == old, f"{where}: step {k} 'old' is not the subterm at {at!r}")
        require(suite_c_instance(label, old, new), f"{where}: step {k} is not one instance of {label}")
        cur = suite_c_set(cur, path, new)
        if label != "REFL" and label not in cited:
            cited.append(label)
    require(cur == goal_rhs, f"{where}: the last step does not end at goal_rhs")
    require(proof.get("step_count") == len(steps), f"{where}: step_count differs from the number of steps")
    return {"goal": (start, goal_rhs), "steps": len(steps), "footprint": sorted(cited)}


def suite_c_model(model: Any, where: str) -> dict[str, Any]:
    require(isinstance(model, dict), f"{where}: structure is not an object")
    n = model.get("size")
    require(isinstance(n, int) and not isinstance(n, bool) and n >= 1, f"{where}: bad size")

    def is_elem(v: Any) -> bool:
        return isinstance(v, int) and not isinstance(v, bool) and 0 <= v < n

    require(is_elem(model.get("zero")) and is_elem(model.get("one")), f"{where}: constants out of range")
    neg_t = model.get("neg")
    require(isinstance(neg_t, list) and len(neg_t) == n and all(is_elem(v) for v in neg_t), f"{where}: bad - table")
    for op in ("add", "mul"):
        tab = model.get(op)
        require(isinstance(tab, list) and len(tab) == n, f"{where}: bad {op} table")
        for row in tab:
            require(isinstance(row, list) and len(row) == n and all(is_elem(v) for v in row), f"{where}: bad {op} row")
    return model


def suite_c_value(term: tuple, model: dict[str, Any], env: dict[str, int]) -> int:
    tag = term[0]
    if tag == "V":
        return env[term[1]]
    if tag == "C":
        return model["one"] if term[1] == 1 else model["zero"]
    if tag == "~":
        return model["neg"][suite_c_value(term[1], model, env)]
    table = model["add"] if tag == "+" else model["mul"]
    return table[suite_c_value(term[1], model, env)][suite_c_value(term[2], model, env)]


def suite_c_names(term: tuple, acc: list[str]) -> list[str]:
    if term[0] == "V":
        if term[1] not in acc:
            acc.append(term[1])
    elif term[0] != "C":
        for sub in term[1:]:
            suite_c_names(sub, acc)
    return acc


def suite_c_holds(model: dict[str, Any], eq: tuple[tuple, tuple]) -> bool:
    from itertools import product

    names = sorted(suite_c_names(eq[1], suite_c_names(eq[0], [])))
    for values in product(range(model["size"]), repeat=len(names)):
        env = dict(zip(names, values))
        if suite_c_value(eq[0], model, env) != suite_c_value(eq[1], model, env):
            return False
    return True


def suite_c_fails_at(model: dict[str, Any], eq: tuple[tuple, tuple], env: Any, where: str) -> None:
    names = sorted(suite_c_names(eq[1], suite_c_names(eq[0], [])))
    require(isinstance(env, dict) and sorted(env) == names, f"{where}: assignment does not name the variables {names}")
    for v in env.values():
        require(isinstance(v, int) and not isinstance(v, bool) and 0 <= v < model["size"], f"{where}: assignment out of range")
    require(suite_c_value(eq[0], model, env) != suite_c_value(eq[1], model, env), f"{where}: the equation does not fail at {env}")


def suite_c_check_term(report: dict[str, Any], models: dict[str, Any], holds: Any) -> dict[str, Any]:
    name = report.get("name")
    where = f"Suite C {name}"
    ambient = report.get("ambient_axioms")
    require(ambient == SUITE_C_AMBIENT[name], f"{where}: ambient list differs from {SUITE_C_AMBIENT[name]}")
    replay = suite_c_replay(report, ambient, where)
    lhs, rhs = SUITE_C_GOALS[name]
    require(replay["goal"] == (suite_c_parse(lhs, True), suite_c_parse(rhs, True)), f"{where}: the proof is not about the expected goal")
    require(suite_c_equation(report.get("statement", "")) == replay["goal"], f"{where}: statement differs from the proved goal")
    footprint = replay["footprint"]
    pruned = [a for a in ambient if a not in footprint]
    require(report.get("footprint") == footprint, f"{where}: footprint differs from the labels the steps cite {footprint}")
    require(report.get("pruned_axioms") == pruned, f"{where}: pruned list differs from {pruned}")
    require(report.get("pruned_count") == len(pruned), f"{where}: pruned_count differs")

    necessity = report.get("necessity")
    require(isinstance(necessity, list) and [e.get("axiom") for e in necessity] == footprint, f"{where}: necessity entries do not match the footprint")
    shown_necessary = 0
    for e in necessity:
        label = e["axiom"]
        if e.get("status") == "NOT_SHOWN":
            require(set(e) == {"axiom", "status"}, f"{where}: NOT_SHOWN entry for {label} carries data")
            continue
        require(e.get("status") == "SHOWN", f"{where}: unknown status for {label}")
        mid = e.get("model")
        require(mid in models, f"{where}: necessity of {label} cites unknown structure {mid!r}")
        for other in footprint:
            if other != label:
                require(holds(mid, other), f"{where}: {other} does not hold in {mid}")
        require(not holds(mid, label), f"{where}: {label} holds in {mid}, so {mid} cannot separate it")
        suite_c_fails_at(models[mid], replay["goal"], e.get("goal_fails_at"), f"{where} necessity of {label}")
        shown_necessary += 1

    independence = report.get("independence")
    require(isinstance(independence, list) and [e.get("axiom") for e in independence] == pruned, f"{where}: independence entries do not match the pruned list")
    shown_independent = 0
    for e in independence:
        label = e["axiom"]
        if e.get("status") == "NOT_SHOWN":
            require(set(e) == {"axiom", "status"}, f"{where}: NOT_SHOWN entry for {label} carries data")
            continue
        require(e.get("status") == "SHOWN", f"{where}: unknown status for {label}")
        mid = e.get("model")
        require(mid in models, f"{where}: independence of {label} cites unknown structure {mid!r}")
        for kept in footprint:
            require(holds(mid, kept), f"{where}: footprint label {kept} does not hold in {mid}")
        suite_c_fails_at(models[mid], SUITE_C_SCHEMAS[label], e.get("axiom_fails_at"), f"{where} independence of {label}")
        shown_independent += 1
    return {
        "goal": replay["goal"],
        "steps": replay["steps"],
        "footprint": footprint,
        "pruned": pruned,
        "necessary": shown_necessary,
        "independent": shown_independent,
    }


def suite_c_di1_verdict(base_size: int, cand_size: int, inflated: list[str]) -> str:
    smaller = cand_size < base_size
    if smaller and not inflated:
        return "ADMITTED"
    if smaller:
        return "REJECTED_AXIOM_INFLATION"
    if not inflated:
        return "REJECTED_NOT_SMALLER"
    return "REJECTED_AXIOM_INFLATION_AND_NOT_SMALLER"


def verify_suite_c(suite_c: dict[str, Any]) -> dict[str, Any]:
    require(isinstance(suite_c, dict), "Suite C: section is not an object")

    # Axiom statements: the certificate must state exactly this file's schemas.
    schemas = suite_c.get("axiom_schemas")
    require(isinstance(schemas, dict) and sorted(schemas) == sorted(SUITE_C_AXIOMS), "Suite C: axiom labels differ")
    for label in SUITE_C_ALL:
        require(suite_c_equation(schemas[label]) == SUITE_C_SCHEMAS[label], f"Suite C: schema of {label} differs")

    # Structures: well-formed tables; which labels hold is computed on demand, exhaustively.
    raw_models = suite_c.get("models")
    require(isinstance(raw_models, dict) and raw_models, "Suite C: no structures")
    models = {mid: suite_c_model(m, f"Suite C structure {mid}") for mid, m in raw_models.items()}
    cache: dict[tuple[str, str], bool] = {}

    def holds(mid: str, label: str) -> bool:
        if (mid, label) not in cache:
            cache[(mid, label)] = suite_c_holds(models[mid], SUITE_C_SCHEMAS[label])
        return cache[(mid, label)]

    # Proof terms, cheapest first so that most defects are reported quickly.
    reports = suite_c.get("proof_terms")
    require(isinstance(reports, list), "Suite C: proof_terms is not a list")
    names = [r.get("name") if isinstance(r, dict) else None for r in reports]
    require(sorted(names, key=str) == sorted(SUITE_C_GOALS), f"Unexpected Suite C terms: {names}")
    by_name = {r["name"]: r for r in reports}
    order = sorted(SUITE_C_GOALS, key=lambda n: len(by_name[n].get("steps") or []))
    results: dict[str, dict[str, Any]] = {}
    for name in order[:-1]:
        results[name] = suite_c_check_term(by_name[name], models, holds)

    # Tight control: every ambient label shown necessary, nothing pruned; the planted variant
    # (one extra ambient label) must prune exactly that label, shown independent by a structure.
    tight = results[SUITE_C_TIGHT]
    require(tight["necessary"] == len(SUITE_C_AMBIENT[SUITE_C_TIGHT]), "P4 tight control: an ambient label is not shown necessary")
    require(tight["pruned"] == [], f"P4 tight control pruned {tight['pruned']}")
    control = suite_c.get("tight_control")
    require(isinstance(control, dict) and control.get("term") == SUITE_C_TIGHT, "Suite C: tight_control names another term")
    require(control.get("pruned_axioms") == tight["pruned"], "Suite C: tight_control pruned list differs")
    planted = control.get("planted_variant")
    require(isinstance(planted, dict), "Suite C: planted variant missing")
    extra = planted.get("planted_axiom")
    require(extra in SUITE_C_AXIOMS and extra not in SUITE_C_AMBIENT[SUITE_C_TIGHT], "Suite C: planted label is not a new known label")
    require(planted.get("ambient_axioms") == SUITE_C_AMBIENT[SUITE_C_TIGHT] + [extra], "Suite C: planted ambient list differs")
    planted_pruned = [a for a in planted["ambient_axioms"] if a not in tight["footprint"]]
    require(planted_pruned == [extra], f"Suite C: planted variant prunes {planted_pruned}")
    require(planted.get("pruned_axioms") == planted_pruned, "Suite C: planted variant pruned list differs")
    ind = planted.get("independence")
    require(isinstance(ind, list) and len(ind) == 1 and ind[0].get("axiom") == extra and ind[0].get("status") == "SHOWN", "Suite C: planted label has no independence structure")
    require(ind[0].get("model") in models, "Suite C: planted independence cites an unknown structure")
    for kept in tight["footprint"]:
        require(holds(ind[0]["model"], kept), f"Suite C: {kept} does not hold in the planted independence structure")
    suite_c_fails_at(models[ind[0]["model"]], SUITE_C_SCHEMAS[extra], ind[0].get("axiom_fails_at"), "Suite C planted independence")

    # Negative controls: each must be rejected by this file's checker.
    negatives = suite_c.get("negative_controls")
    require(isinstance(negatives, list) and [n.get("name") for n in negatives] == SUITE_C_NEGATIVE_CONTROLS, "Suite C: negative controls differ")
    rejected = 0
    for nc in negatives:
        try:
            suite_c_replay(dict(nc, step_count=len(nc.get("steps") or [])), nc.get("ambient_axioms"), f"negative control {nc['name']}")
        except (VerificationError, ValueError, IndexError, KeyError, TypeError):
            rejected += 1
            continue
        raise VerificationError(f"Suite C: negative control {nc['name']} is accepted by the independent checker")

    # DI-1: two checked proofs of 0 + a = a per case; sizes are step counts.
    di1 = suite_c.get("di1_axiom_inflation_guard")
    require(isinstance(di1, dict) and isinstance(di1.get("cases"), list) and di1["cases"], "Suite C: DI-1 cases missing")
    di1_goal = (suite_c_parse(SUITE_C_DI1_GOAL[0]), suite_c_parse(SUITE_C_DI1_GOAL[1]))
    inflating = inflating_rejected = admitted = 0
    di1_proofs: list[tuple[str, tuple, list[str]]] = []
    for case in di1["cases"]:
        where = f"Suite C DI-1 {case.get('case')}"
        base = suite_c_replay(case.get("base"), SUITE_C_ALL, where + " base")
        cand = suite_c_replay(case.get("candidate"), SUITE_C_ALL, where + " candidate")
        require(base["goal"] == di1_goal and cand["goal"] == di1_goal, f"{where}: proofs are not about 0 + a = a")
        inflated = sorted(set(cand["footprint"]) - set(base["footprint"]))
        verdict = suite_c_di1_verdict(base["steps"], cand["steps"], inflated)
        require(case.get("base_size") == base["steps"] and case.get("candidate_size") == cand["steps"], f"{where}: sizes differ from step counts")
        require(case.get("delta_k") == base["steps"] - cand["steps"], f"{where}: delta_k differs from base size - candidate size")
        require(case.get("base_footprint") == base["footprint"] and case.get("candidate_footprint") == cand["footprint"], f"{where}: footprints differ")
        require(case.get("inflated_axioms") == inflated, f"{where}: inflated axioms differ from {inflated}")
        require(case.get("verdict") == verdict and case.get("admitted") == (verdict == "ADMITTED"), f"{where}: verdict differs from {verdict}")
        require(case.get("expected_verdict") == verdict, f"{where}: the case does not get the verdict it was built for")
        if inflated:
            inflating += 1
            inflating_rejected += verdict != "ADMITTED"
        admitted += verdict == "ADMITTED"
        di1_proofs.append((where + " base", base["goal"], base["footprint"]))
        di1_proofs.append((where + " candidate", cand["goal"], cand["footprint"]))
    require(di1.get("inflating_candidates") == inflating and di1.get("inflating_candidates_rejected") == inflating_rejected, "Suite C: DI-1 counts differ")
    require(di1.get("admitted") == admitted, "Suite C: DI-1 admitted count differs")

    # The longest proof last (it takes most of the time).
    results[order[-1]] = suite_c_check_term(by_name[order[-1]], models, holds)

    # Soundness cross-check: a checked proof's goal must hold in every listed structure in
    # which its footprint holds (where the number of assignments is at most the limit).
    pairs_checked = pairs_skipped = 0
    for where, goal, footprint in [(n, results[n]["goal"], results[n]["footprint"]) for n in sorted(results)] + di1_proofs:
        nvars = len(suite_c_names(goal[1], suite_c_names(goal[0], [])))
        for mid in sorted(models):
            if all(holds(mid, label) for label in footprint):
                if models[mid]["size"] ** nvars > SUITE_C_CROSS_CHECK_LIMIT:
                    pairs_skipped += 1
                    continue
                require(suite_c_holds(models[mid], goal), f"Suite C {where}: goal fails in {mid} although the footprint holds")
                pairs_checked += 1
    cross = suite_c.get("soundness_cross_check")
    require(isinstance(cross, dict) and cross.get("pairs_checked") == pairs_checked and cross.get("pairs_skipped_too_many_assignments") == pairs_skipped, "Suite C: soundness cross-check counts differ")

    totals = {
        "proof_terms": len(results),
        "proof_steps_checked": sum(r["steps"] for r in results.values()),
        "retained_axioms": sum(len(r["footprint"]) for r in results.values()),
        "retained_shown_necessary": sum(r["necessary"] for r in results.values()),
        "retained_necessity_not_shown": sum(len(r["footprint"]) - r["necessary"] for r in results.values()),
        "pruned_axioms": sum(len(r["pruned"]) for r in results.values()),
        "pruned_shown_independent": sum(r["independent"] for r in results.values()),
        "pruned_independence_not_shown": sum(len(r["pruned"]) - r["independent"] for r in results.values()),
        "negative_controls_rejected": rejected,
    }
    require(suite_c.get("summary") == totals, f"Suite C: summary differs from the recomputed counts {totals}")

    return {
        "proof_terms_checked": totals["proof_terms"],
        "proof_steps_checked": totals["proof_steps_checked"],
        "retained_shown_necessary": f"{totals['retained_shown_necessary']}/{totals['retained_axioms']}",
        "pruned_shown_independent": f"{totals['pruned_shown_independent']}/{totals['pruned_axioms']}",
        "structures_checked": len(models),
        "tight_control_pruned": tight["pruned"],
        "planted_variant_pruned": planted_pruned,
        "negative_controls_rejected": rejected,
        "di1_inflating_rejected": f"{inflating_rejected}/{inflating}",
        "di1_admitted": admitted,
        "soundness_pairs_checked": pairs_checked,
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
