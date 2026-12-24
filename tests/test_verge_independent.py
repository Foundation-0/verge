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


def reject_constant(raw: str) -> Any:
    # json.loads routes NaN, Infinity and -Infinity through parse_constant, not parse_float.
    raise VerificationError(f"Non-finite constant forbidden in exact-Q certificate: {raw}")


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


def _lean_code_only(src: str) -> str:
    """Remove comments (nested block comments included) and string literals from Lean source."""
    out: list[str] = []
    i = 0
    depth = 0
    n = len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0:
            if src.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""')
            i = j + 1
            continue
        out.append(src[i])
        i += 1
    require(depth == 0, "Unterminated Lean block comment")
    return "".join(out)


def verify_lean_tree_hygiene(lean_dir: Path) -> dict[str, Any]:
    lean_files = sorted((lean_dir / "VergeCore").glob("*.lean")) + [lean_dir / "VergeCore.lean"]
    require(len(lean_files) == 6, f"Expected 6 VergeCore Lean modules, found {len(lean_files)}")

    # Matched as whole tokens anywhere in the code (comments and strings removed), not only
    # after `by` or at the start of a line: `first | simp | rfl` and `private axiom` count.
    forbidden_tokens = [
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "native_decide",
        "grind",
        "omega",
        "simp",
        "simp_all",
        "simpa",
        "dsimp",
        "implemented_by",
        "extern",
    ]
    # Option names are dotted (`debug.skipKernelTC`), so these are matched as substrings.
    forbidden_substrings = ["skipKernelTC"]
    pub_thms: list[str] = []
    hasher = hashlib.sha256()
    for lp in lean_files:
        src = lp.read_text(encoding="utf-8")
        hasher.update(lp.name.encode("utf-8"))
        hasher.update(src.encode("utf-8"))
        require(re.search(r"/home/[a-zA-Z0-9_.-]+", src) is None, f"Host path leak in {lp.name}")
        code_only = _lean_code_only(src)
        for tok in forbidden_tokens:
            require(
                re.search(r"(?<![A-Za-z0-9_.'])" + re.escape(tok) + r"(?![A-Za-z0-9_'])", code_only) is None,
                f"Forbidden token {tok!r} found in {lp.name}",
            )
        for sub in forbidden_substrings:
            require(sub not in code_only, f"Forbidden token {sub!r} found in {lp.name}")
        for imp in re.findall(r"^\s*import\s+(\S+)", code_only, flags=re.M):
            require(imp.startswith("VergeCore."), f"Import outside VergeCore in {lp.name}: {imp}")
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


# The exact-Q Stage-1 path: the engines that write the certificate checked above and this
# verifier. Other modules in verge/ and tests/ (numerical cross-checks such as verge/gram.py)
# may use floats; the literal and assert rules below still apply to them.
EXACT_Q_STAGE1_FILES = (
    "verge/__init__.py",
    "verge/__main__.py",
    "verge/cli.py",
    "verge/exact.py",
    "verge/lakatos.py",
    "verge/ef_compression.py",
    "verge/reverse_math.py",
    "tests/test_verge_independent.py",
)
FLOAT_PRODUCING_NAMES = frozenset({"float", "complex"})
FLOAT_PRODUCING_MODULES = frozenset({"cmath", "random", "statistics", "numpy"})


def verify_python_ast_hygiene(repo_root: Path) -> dict[str, Any]:
    py_files = sorted(
        {p for top in ("verge", "tests") for p in (repo_root / top).rglob("*.py") if "__pycache__" not in p.parts}
    )
    require(len(py_files) >= 6, "Expected verge package + tests Python files")
    exact_paths = {repo_root / rel for rel in EXACT_Q_STAGE1_FILES}
    for rel in EXACT_Q_STAGE1_FILES:
        require((repo_root / rel).is_file(), f"Exact-Q Stage-1 file missing: {rel}")
    exact_checked = 0
    for pf in py_files:
        rel = pf.relative_to(repo_root).as_posix()
        src = pf.read_text(encoding="utf-8")
        require(re.search(r"/home/[a-zA-Z0-9_.-]+", src) is None, f"Host path leak in {rel}")
        tree = ast.parse(src, filename=str(pf))
        strict = pf in exact_paths
        exact_checked += 1 if strict else 0
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise VerificationError(f"Bare assert forbidden in {rel}:{node.lineno}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise VerificationError(f"Float literal forbidden in {rel}:{node.lineno}")
            if not strict:
                continue
            if isinstance(node, ast.Constant) and isinstance(node.value, complex):
                raise VerificationError(f"Complex literal forbidden in exact-Q file {rel}:{node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in FLOAT_PRODUCING_NAMES:
                raise VerificationError(f"{node.func.id}() call forbidden in exact-Q file {rel}:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    require(
                        alias.name.split(".")[0] not in FLOAT_PRODUCING_MODULES,
                        f"Import of {alias.name} forbidden in exact-Q file {rel}:{node.lineno}",
                    )
            if isinstance(node, ast.ImportFrom) and node.module:
                require(
                    node.module.split(".")[0] not in FLOAT_PRODUCING_MODULES,
                    f"Import from {node.module} forbidden in exact-Q file {rel}:{node.lineno}",
                )
    return {
        "python_files_audited": len(py_files),
        "exact_q_files_checked_for_float_calls": exact_checked,
        "float_literals": 0,
        "bare_asserts": 0,
    }


def _engine_command(cert_path: Path) -> list[str]:
    """The engine runs under this interpreter's own -O and -W error flags.

    -I cannot be passed on: it implies -P, so `-m verge.cli` would not find the package.
    Its other effects are reproduced: -s here, and a cleaned environment in _engine_env.
    """
    cmd = [sys.executable, "-B", "-s"]
    cmd.extend(["-O"] * sys.flags.optimize)
    for opt in sys.warnoptions:
        cmd.extend(["-W", opt])
    cmd.extend(["-m", "verge.cli", "--out", str(cert_path)])
    return cmd


def _engine_env(repo_root: Path, hash_seed: str) -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env["PYTHONPATH"] = str(repo_root)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONHASHSEED"] = hash_seed
    return env


ENGINE_HASH_SEEDS = ("0", "1")


def generate_certificate_bytes(repo_root: Path) -> bytes:
    """Run the engine once per hash seed, under this interpreter's flags; require equal bytes."""
    certificates: list[bytes] = []
    with tempfile.TemporaryDirectory(prefix="verge_indep_verify_") as tmp_dir:
        for seed in ENGINE_HASH_SEEDS:
            cert_path = Path(tmp_dir) / f"verge_stage1_cert_seed{seed}.json"
            proc = subprocess.run(
                _engine_command(cert_path),
                cwd=str(repo_root),
                env=_engine_env(repo_root, seed),
                capture_output=True,
                text=True,
                check=False,
            )
            require(
                proc.returncode == 0,
                f"verge.cli failed (rc={proc.returncode}, PYTHONHASHSEED={seed}): {proc.stderr or proc.stdout}",
            )
            certificates.append(cert_path.read_bytes())
    require(
        all(c == certificates[0] for c in certificates),
        f"Certificate bytes differ between PYTHONHASHSEED values {list(ENGINE_HASH_SEEDS)}",
    )
    return certificates[0]


def parse_certificate(raw_bytes: bytes) -> Any:
    return json.loads(raw_bytes.decode("utf-8"), parse_float=reject_float, parse_constant=reject_constant)


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    raw_bytes = generate_certificate_bytes(repo_root)
    cert_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    data = parse_certificate(raw_bytes)

    require(data.get("schema_version") == "verge-stage1-exact-q-v1", "Unexpected schema_version")
    summary = {
        "verdict": "PASS",
        "cert_sha256": cert_sha256,
        "engine_hash_seeds_compared": list(ENGINE_HASH_SEEDS),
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
