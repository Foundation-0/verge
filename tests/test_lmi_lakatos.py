#!/usr/bin/env python3
"""
Test suite of `verge.lmi_lakatos` (polynomial and conic Lakatos lifting, exact Q).

Runs, in exact `int` / `fractions.Fraction` arithmetic with zero floats and zero bare asserts:
  1. Univariate tools: Sturm root counts on constructed polynomials, rational roots against
     planted root sets, a polynomial with coefficients far above 10^9, simplest rationals
     against a brute-force search.
  2. One-parameter pencils: the three Suite A pencils, irrational thresholds as enclosures at
     several widths, pencils whose determinant polynomial has coefficients far above 10^9.
  3. The exact LP against brute-force vertex enumeration.
  4. Multi-parameter planted instances for K in {1, 2, 3}, caps, infeasible and unbounded
     instances, and a bit-size gate with an ablation that fails it.
  5. Sum-of-squares lifting of binary quartics and sextics.
  6. The independent checker `results/m13-lmi-lakatos/verify.py` on the committed certificate,
     its negative controls, and an in-process regeneration compared byte for byte.

Several gates of this test are paired with a control that makes them fail (the comparators of
sections 1-3, the bit-size gate of section 4, the control harness, the float loader and the
hygiene scan); not every gate is. The negative controls of the independent checker cover part of its gates;
PROOF.md section 5 gives the measured coverage. Prints one JSON object and exits 0.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import importlib.util
from itertools import combinations
import json
from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verge import lakatos as legacy_lakatos
from verge import lmi_lakatos as L
from verge.exact import frac_str, require

RESULT_DIR = REPO_ROOT / "results" / "m13-lmi-lakatos"

# Bit-size gate of the controlled cutting-plane runs (see `test_multi_parameter`).
POINT_BITS_BOUND = 256
CUT_ENTRY_BITS_BOUND = 32


def legacy_call(name: str, *args, **kwargs):
    """Call verge.lakatos.<name>. What that module returns is printed, never gated: it is being
    changed separately (issue #4), and this test must not depend on its behaviour at fd48e34."""
    try:
        return getattr(legacy_lakatos, name)(*args, **kwargs)
    except Exception as exc:  # reported, not gated
        return f"raised {type(exc).__name__}"


def legacy_roots(poly: list):
    """verge.lakatos.exact_rational_roots(poly) as strings (or the exception it raised)."""
    try:
        found = legacy_lakatos.exact_rational_roots([Fraction(c) for c in poly])
        return [frac_str(Fraction(r)) for r in found]
    except Exception as exc:  # reported, not gated
        return f"raised {type(exc).__name__}"


def load_checker():
    spec = importlib.util.spec_from_file_location("m13_lmi_lakatos_verify", RESULT_DIR / "verify.py")
    require(spec is not None and spec.loader is not None, "cannot load the independent checker")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


class Lcg:
    """Explicit linear congruential generator (fixed seeds, no clocks)."""

    def __init__(self, seed: int) -> None:
        self.state = (1103515245 * seed + 12345) & 0x7FFFFFFF

    def below(self, k: int) -> int:
        self.state = (1103515245 * self.state + 12345) & 0x7FFFFFFF
        return (self.state >> 12) % k

    def between(self, lo: int, hi: int) -> int:
        return lo + self.below(hi - lo + 1)


def poly_product(factors: list[list]) -> list[Fraction]:
    out = [Fraction(1)]
    for f in factors:
        new = [Fraction(0)] * (len(out) + len(f) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(f):
                new[i + j] += a * Fraction(b)
        out = new
    return out


# ---------------------------------------------------------------------------------------
# 1. Univariate tools
# ---------------------------------------------------------------------------------------


def sturm_count_matches(poly: list, lo: Fraction, hi: Fraction, expected: int) -> bool:
    return L.count_real_roots_between(poly, lo, hi) == expected


def brute_force_simplest(lo: Fraction, hi: Fraction) -> Fraction:
    """Minimum-denominator rational of the open interval (lo, hi) by exhaustive search."""
    q = 1
    while True:
        p_min = (lo * q).numerator // (lo * q).denominator + 1
        p_max = -((-(hi * q).numerator) // (hi * q).denominator) - 1
        if p_min <= p_max:
            best = min(range(p_min, p_max + 1), key=abs)
            return Fraction(best, q)
        q += 1


def test_univariate_tools(checker, cert: dict) -> dict:
    F = Fraction
    # (x-1)(x-2)(x^2-2)(x^2+1): real roots 1, 2, +-sqrt(2)
    p1 = poly_product([[-1, 1], [-2, 1], [-2, 0, 1], [1, 0, 1]])
    sturm_cases = [
        (p1, F(1), F(2), 2),  # half-open (1, 2]: sqrt(2) and 2, not 1
        (p1, F(0), F(1), 1),
        (p1, F(-2), F(0), 1),
        (p1, F(2), F(5), 0),
        (poly_product([[-1, 1]] * 3 + [[1, 1]] * 2), F(-3), F(3), 2),  # repeated roots
        ([1, 0, 1], F(-100), F(100), 0),
    ]
    six = poly_product([[-k, 1] for k in range(1, 7)])
    for k in range(1, 7):
        sturm_cases.append((six, F(2 * k - 1, 2), F(2 * k + 1, 2), 1))
    for poly, lo, hi, expected in sturm_cases:
        require(sturm_count_matches(poly, lo, hi, expected), "Sturm count mismatch")
    require(L.count_real_roots(p1) == 4, "p1 must have 4 distinct real roots")
    require(L.poly_squarefree_part(poly_product([[-1, 1]] * 3 + [[1, 1]] * 2)) == [-1, 0, 1], "sqfree")
    # control: the comparator must reject a wrong count
    require(not sturm_count_matches(p1, F(1), F(2), 1), "Sturm comparator accepted a wrong count")

    # isolation and refinement
    intervals = L.isolate_real_roots(p1)
    require(len(intervals) == 4, "p1: four isolating intervals expected")
    sqrt2_interval = L.refine_root_interval(p1, intervals[2][0], intervals[2][1], F(1, 10**6))
    a, b = sqrt2_interval
    require(a * a < 2 < b * b and b - a <= F(1, 10**6) and a > 0, "sqrt(2) not enclosed")

    # rational roots: planted sets (the divisor search of verge.lakatos is reported, not gated)
    g = Lcg(2024)
    irreducible = [[1, 0, 1], [-2, 0, 1], [1, 1, 1], [-3, 0, 0, 1]]
    planted_agree = 0
    legacy_agree = 0
    trials = 40
    for _ in range(trials):
        roots = set()
        factors = []
        for _ in range(g.between(1, 3)):
            r = F(g.between(-9, 9), g.between(1, 6))
            roots.add(r)
            factors.append([-r.numerator, r.denominator])
        factors.append(irreducible[g.below(len(irreducible))])
        poly = poly_product(factors)
        found = L.rational_roots_exact(poly)
        planted_agree += int(found == sorted(roots))
        legacy_agree += int([frac_str(r) for r in found] == legacy_roots(poly))
    require(planted_agree == trials, "rational_roots_exact missed a planted root set")

    # coefficients far above 10^9
    big = 10**12
    root_a, root_b = F(big + 1, big), F(-7, 3 * 10**15)
    big_poly = poly_product([[-(big + 1), big], [7, 3 * 10**15], [-2, 0, 1]])
    big_roots = L.rational_roots_exact(big_poly)
    require(big_roots == sorted([root_a, root_b]), "large-coefficient rational roots not found")
    max_bits = max(abs(z).bit_length() for z in L.poly_primitive_int(big_poly))
    require(max_bits > 2 * (10**9).bit_length(), "large-coefficient case is not large")

    # at fd48e34 the divisor search of verge.lakatos stops above 10^9 (reported, not gated)
    cutoff = 10**9
    require(L.rational_roots_exact([-cutoff, 1]) == [F(cutoff)], "root of x - 10^9")
    require(L.rational_roots_exact([-(cutoff + 1), 1]) == [F(cutoff + 1)], "root of x - (10^9 + 1)")

    # simplest rational: three-way agreement (module, brute force, Stern-Brocot parents rule)
    g = Lcg(7)
    simplest_checked = 0
    midpoint_rejected = 0
    for _ in range(400):
        m1, m2 = g.between(1, 30), g.between(1, 30)
        x, y = F(g.between(-60, 60), m1), F(g.between(-60, 60), m2)
        if x == y:
            continue
        lo, hi = min(x, y), max(x, y)
        s = L.simplest_rational_between(lo, hi)
        require(s == brute_force_simplest(lo, hi), f"simplest rational mismatch on ({lo}, {hi})")
        require(checker.is_simplest_between(s, lo, hi), "parents rule rejects the simplest rational")
        simplest_checked += 1
        mid = (lo + hi) / 2
        if mid != s:
            require(not checker.is_simplest_between(mid, lo, hi), "parents rule accepted a midpoint")
            midpoint_rejected += 1
    require(midpoint_rejected > 0, "simplest-rational control never exercised")
    require(
        L.simplest_rational_between(F(314, 100), F(315, 100)) == F(22, 7), "simplest in (3.14, 3.15)"
    )
    return {
        "sturm_count_cases": len(sturm_cases),
        "rational_root_trials": trials,
        "rational_root_trials_matching_planted_roots": planted_agree,
        "large_coefficient_polynomial": {
            "max_coefficient_bits": max_bits,
            "rational_roots_found": [frac_str(r) for r in big_roots],
        },
        "verge_lakatos_report_only": {
            "rational_root_trials_matching_divisor_search": legacy_agree,
            "divisor_search_on_large_coefficient_polynomial": legacy_roots(big_poly),
            "divisor_search_on_x_minus_1000000000": legacy_roots([-cutoff, 1]),
            "divisor_search_on_x_minus_1000000001": legacy_roots([-(cutoff + 1), 1]),
            "certificate_cases_where_divisor_search_returns_all_rational_roots": sorted(
                name
                for name, case in cert["univariate"]["rational_root_cases"].items()
                if legacy_roots(case["polynomial"]) == case["rational_roots"]
            ),
        },
        "simplest_rational_intervals_checked": simplest_checked,
        "simplest_rational_midpoint_controls_rejected": midpoint_rejected,
    }


# ---------------------------------------------------------------------------------------
# 2. One-parameter pencils
# ---------------------------------------------------------------------------------------


def proportional(u: list, v: list) -> bool:
    u, v = [Fraction(x) for x in u], [Fraction(x) for x in v]
    return all(u[i] * v[j] == u[j] * v[i] for i in range(len(u)) for j in range(len(u)))


def test_one_parameter(cert: dict) -> dict:
    F = Fraction
    one = cert["one_parameter"]
    legacy = legacy_call("build_suite_a")
    suite_a = {}
    suite_a_vs_legacy = {}
    for name, (A, C, expected) in L.suite_a_pencils().items():
        res = one["suite_a"][name]
        require(res == {**L.solve_pencil(A, C), "expected_alpha_star": frac_str(expected)}, name)
        require(res["status"] == "EXACT" and res["alpha_star"] == frac_str(expected), name)
        suite_a[name] = res["alpha_star"]
        # comparison with verge.lakatos.build_suite_a: reported, not gated
        try:
            fam = legacy["families"][name]
            suite_a_vs_legacy[name] = {
                "same_matrices": L.to_jsonable(A) == fam["A"] and L.to_jsonable(C) == fam["C"],
                "same_threshold": frac_str(expected) == fam["expected_alpha_star"],
                "kernel_vector_proportional_to_canonical_ray": proportional(
                    res["kernel_vector"], fam["canonical_minimal_ray"]
                ),
            }
        except Exception as exc:  # reported, not gated
            suite_a_vs_legacy[name] = f"raised {type(exc).__name__}"
    require(suite_a == {"Q_Schur": "9/2", "Q_WCS": "247/210", "Q_MM": "7/3"}, "Suite A thresholds")

    # golden ratio: lo < (1 + sqrt 5)/2 < hi  <=>  (2 lo - 1)^2 < 5 < (2 hi - 1)^2 with 2 lo > 1
    golden = []
    for run in one["irrational"]["golden_ratio"]["runs"]:
        lo, hi = F(run["lo"]), F(run["hi"])
        require(2 * lo > 1 and (2 * lo - 1) ** 2 < 5 < (2 * hi - 1) ** 2, "golden ratio bracket")
        require(hi - lo <= F(run["width_requested"]), "golden ratio width")
        golden.append([run["width_requested"], run["lo"], run["hi"], run["lo_bits"], run["hi_bits"]])
    # control: the same inequality rejects a bracket that excludes the golden ratio
    lo, hi = F(13, 8), F(5, 3)
    require(not ((2 * lo - 1) ** 2 < 5 < (2 * hi - 1) ** 2), "golden ratio control not rejected")

    # degree 3: largest root of x^3 - x^2 - 2x + 1 (adjacency matrix with one loop)
    cubic = [1, -2, -1, 1]
    cubic_rows = []
    bound = L.cauchy_root_bound(cubic)
    for run in one["irrational"]["heptagon_cubic"]["runs"]:
        lo, hi = F(run["lo"]), F(run["hi"])
        require(run["algebraic"]["polynomial"] == ["1", "-2", "-1", "1"], "cubic polynomial")
        require(L.poly_eval(cubic, lo) < 0 < L.poly_eval(cubic, hi), "cubic sign change")
        require(L.count_real_roots_between(cubic, hi, bound) == 0, "cubic root above hi")
        require(L.rational_roots_exact(cubic) == [], "cubic must have no rational root")
        cubic_rows.append([run["width_requested"], run["lo"], run["hi"], run["lo_bits"], run["hi_bits"]])

    for name, entry in one["irrational"].items():
        widths = [run["width_requested"] for run in entry["runs"]]
        require(widths == [frac_str(w) for w in L.ENCLOSURE_WIDTHS], f"{name}: widths")
        require(all(run["status"] == "ENCLOSURE" for run in entry["runs"]), f"{name}: status")

    # determinant polynomials with coefficients far above 10^9
    large = {}
    for name, (A, C, expected) in L.large_coefficient_pencils().items():
        res = one["large_coefficients"][name]
        require(res["status"] == "EXACT" and res["alpha_star"] == frac_str(expected), name)
        det_poly = L.pencil_det_poly(A, C)
        require(L.poly_eval(det_poly, expected) == 0, f"{name}: threshold is not a root")
        require(expected in L.rational_roots_exact(det_poly), f"{name}: root not found")
        old = legacy_call("run_lakatos_loop", A, C, Fraction(0), "multimode_rref", max_steps=12)
        large[name] = {
            "alpha_star": res["alpha_star"],
            "verge_lakatos_report_only": {
                "divisor_search_returns": legacy_roots(det_poly),
                "run_lakatos_loop_multimode_rref_converged": (
                    old.get("converged") if isinstance(old, dict) else old
                ),
            },
        }

    degenerate = {
        name: res["status"] + (":" + res["kind"] if "kind" in res else "")
        for name, res in sorted(one["degenerate"].items())
    }
    require(degenerate["A_not_psd"] == "OUT_OF_SCOPE_A_NOT_PSD", "A not PSD must be refused")
    require(degenerate["rational_with_common_kernel"] == "EXACT", "common kernel case")
    require(one["degenerate"]["rational_with_common_kernel"]["alpha_star"] == "5/6", "5/6")
    return {
        "suite_a_exact_thresholds": suite_a,
        "suite_a_compared_with_verge_lakatos_report_only": suite_a_vs_legacy,
        "golden_ratio_width_lo_hi_lobits_hibits": golden,
        "cubic_width_lo_hi_lobits_hibits": cubic_rows,
        "irrational_families": sorted(one["irrational"]),
        "large_coefficient_pencils": large,
        "degenerate_statuses": degenerate,
        "rational_with_common_kernel_alpha_star": one["degenerate"]["rational_with_common_kernel"][
            "alpha_star"
        ],
    }


# ---------------------------------------------------------------------------------------
# 3. Exact LP against brute-force vertex enumeration
# ---------------------------------------------------------------------------------------


def solve_square(rows: list, rhs: list):
    n = len(rows)
    aug = [[Fraction(x) for x in row] + [Fraction(r)] for row, r in zip(rows, rhs)]
    for c in range(n):
        piv = next((r for r in range(c, n) if aug[r][c] != 0), None)
        if piv is None:
            return None
        aug[c], aug[piv] = aug[piv], aug[c]
        inv = 1 / aug[c][c]
        aug[c] = [v * inv for v in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [v - fac * w for v, w in zip(aug[r], aug[c])]
    return [aug[r][n] for r in range(n)]


def brute_force_lp(cost: list, rows: list, rhs: list, lower: list, upper: list):
    """Minimum of cost.x over the vertices of {rows.x >= rhs, lower <= x <= upper} (bounded
    box, so the minimum over a nonempty feasible set is attained at a vertex); None if empty."""
    n = len(cost)
    cons = [(list(row), r) for row, r in zip(rows, rhs)]
    for j in range(n):
        unit = [1 if i == j else 0 for i in range(n)]
        cons.append((unit, lower[j]))
        cons.append(([-x for x in unit], -upper[j]))
    best = None
    for subset in combinations(range(len(cons)), n):
        x = solve_square([cons[i][0] for i in subset], [cons[i][1] for i in subset])
        if x is None:
            continue
        if all(sum(Fraction(a) * xi for a, xi in zip(row, x)) >= r for row, r in cons):
            value = sum(Fraction(c) * xi for c, xi in zip(cost, x))
            best = value if best is None or value < best else best
    return best


def lp_matches(lp: dict, reference) -> bool:
    if reference is None:
        return lp["status"] == "INFEASIBLE"
    return lp["status"] == "OPTIMAL" and lp["value"] == reference


def test_exact_lp() -> dict:
    F = Fraction
    lp = L.exact_lp([1, 1], [[1, 2], [3, 1]], [4, 6], [0, 0], [None, None])
    require(lp["status"] == "OPTIMAL" and lp["value"] == F(14, 5), "textbook LP value")
    require(lp["x"] == [F(8, 5), F(6, 5)], "textbook LP vertex")
    lp = L.exact_lp([1], [[1], [-1]], [2, -1], [0], [None])
    require(lp["status"] == "INFEASIBLE" and lp["gain"] > 0, "x >= 2 and x <= 1 must be infeasible")

    g = Lcg(99)
    optimal = infeasible = 0
    trials = 60
    for _ in range(trials):
        n = g.between(2, 3)
        m = g.between(1, 5)
        cost = [g.between(0, 5) for _ in range(n)]
        rows = [[g.between(-4, 4) for _ in range(n)] for _ in range(m)]
        rhs = [g.between(-6, 12) for _ in range(m)]
        lower, upper = [0] * n, [8] * n
        lp = L.exact_lp(cost, rows, rhs, lower, upper)
        reference = brute_force_lp(cost, rows, rhs, lower, upper)
        require(lp_matches(lp, reference), "exact LP disagrees with vertex enumeration")
        if reference is None:
            infeasible += 1
        else:
            optimal += 1
            # control: a shifted reference value must be rejected by the comparator
            require(not lp_matches(lp, reference + 1), "LP comparator accepted a wrong value")
    require(optimal > 0 and infeasible > 0, "LP trials must contain both outcomes")
    return {"lp_trials": trials, "lp_optimal": optimal, "lp_infeasible": infeasible}


# ---------------------------------------------------------------------------------------
# 4. Multi-parameter problems
# ---------------------------------------------------------------------------------------


def bit_gate(summary: dict) -> bool:
    return (
        max(summary["max_point_bits"]) <= POINT_BITS_BOUND
        and max(summary["max_cut_entry_bits"]) <= CUT_ENTRY_BITS_BOUND
    )


def test_multi_parameter(cert: dict) -> dict:
    F = Fraction
    multi = cert["multi_parameter"]
    families = sorted(k for k in multi if k.startswith(("planted", "holdout", "ablation")))
    table = {}
    exact_total = enclosure_total = not_converged_total = 0
    for fam in families:
        table[fam] = {}
        for kname in ("K1", "K2", "K3"):
            s = multi[fam][kname]["summary"]
            table[fam][kname] = {
                "status_counts": s["status_counts"],
                "rounds": s["rounds"],
                "max_point_bits": max(s["max_point_bits"]),
                "max_cut_entry_bits": max(s["max_cut_entry_bits"]),
            }
            if fam != "ablation_no_rounding":
                exact_total += s["status_counts"].get("EXACT_PRIMAL_DUAL", 0)
                enclosure_total += s["status_counts"].get("ENCLOSURE", 0)
                not_converged_total += s["status_counts"].get("NOT_CONVERGED", 0)
            for run in multi[fam][kname]["instances"]:
                if run["status"] == "EXACT_PRIMAL_DUAL":
                    require(run["alpha_star"] == run["planted"]["alpha0"], "planted optimum missed")
                if run["status"] == "NOT_CONVERGED":
                    require(len(run["stats"]["caps_fired"]) >= 1, "NOT_CONVERGED without a named cap")
                if run["status"] == "ENCLOSURE":
                    a0 = F(run["planted"]["alpha0"])
                    require(F(run["lo"]) <= a0 <= F(run["hi"]), "enclosure misses the planted optimum")

    # bit-size gate: controlled runs pass, the ablation without witness rounding fails
    gate = {}
    for fam in families:
        gate[fam] = all(bit_gate(multi[fam][k]["summary"]) for k in ("K1", "K2", "K3"))
    for fam in families:
        require(gate[fam] == (fam != "ablation_no_rounding"), f"bit-size gate on {fam}")
    for kname in ("K1", "K2", "K3"):
        s = multi["ablation_no_rounding"][kname]["summary"]
        require(s["status_counts"] == {"NOT_CONVERGED": s["instances"]}, "ablation must not converge")
        require(all("max_bits" in caps for caps in s["caps_fired"]), "ablation: max_bits not named")

    # one instance per K re-solved here and compared with the committed run
    for K in (1, 2, 3):
        inst = L.planted_instance(1, K)
        res = L.solve_lmi(inst["A"], inst["C"], inst["N"])
        stored = multi["planted_small"][f"K{K}"]["instances"][0]
        require(stored["seed"] == 1, "seed order")
        for key in ("status", "alpha_star", "lower", "upper", "stats", "bits"):
            require(res[key] == stored[key], f"K={K}: re-solve differs in {key}")

    caps = {k: [v["status"], v["stats"]["caps_fired"]] for k, v in sorted(multi["caps"].items())}
    require(caps["max_bits_30"] == ["NOT_CONVERGED", ["max_bits"]], "max_bits cap")
    require(caps["max_rounds_3"] == ["NOT_CONVERGED", ["max_rounds"]], "max_rounds cap")
    require(caps["lam_box_1"] == ["ENCLOSURE_WITHIN_BOX", ["lam_box", "face_rounds"]], "lam_box cap")
    require(caps["default_caps"] == ["EXACT_PRIMAL_DUAL", []], "default caps")
    # the box-conditional bound really is weaker: it lies above the planted optimum
    boxed = multi["caps"]["lam_box_1"]
    require(F(boxed["conditional_lower"]["value"]) > F(boxed["planted"]["alpha0"]), "box bound")
    require("lower" not in boxed or F(boxed["lower"]["value"]) <= F(boxed["planted"]["alpha0"]), "lb")

    singles = {
        name: [multi[name]["status"], multi[name]["stats"]["caps_fired"]]
        for name in (
            "infeasible",
            "infeasible_within_box",
            "unbounded",
            "A_not_psd",
            "optimum_not_attained",
            "optimum_below_alpha_box",
        )
    }
    require(singles["infeasible"] == ["INFEASIBLE", []], "infeasible instance")
    require(singles["infeasible_within_box"] == ["INFEASIBLE_WITHIN_BOX", ["lam_box"]], "box-infeasible")
    require(singles["unbounded"][0] == "UNBOUNDED_BELOW", "unbounded instance")
    require(singles["A_not_psd"] == ["OUT_OF_SCOPE_A_NOT_PSD", []], "A not PSD")
    # inf alpha = 0 is not attained, and alpha* = -5000 lies below alpha_box: both end with a
    # box-conditional optimum that names the box
    require(singles["optimum_not_attained"] == ["OPTIMAL_WITHIN_BOX", ["lam_box"]], "not attained")
    require(singles["optimum_below_alpha_box"] == ["OPTIMAL_WITHIN_BOX", ["alpha_box"]], "alpha box")
    # the box-infeasible instance is feasible outside the box: G(0, 100) = 0 is PSD
    wide = L.solve_lmi(
        [[1, 0], [0, 0]], [[0, 0], [0, -100]], [[[0, 0], [0, 1]]], {"lam_box": Fraction(128)}
    )
    require(wide["status"] == "EXACT_PRIMAL_DUAL" and wide["alpha_star"] == "0", "wider box")
    def tally(names: list[str], status: str) -> list[int]:
        """[instances with this status, instances] over the named families and all K."""
        hit = total = 0
        for fam in names:
            for kname in ("K1", "K2", "K3"):
                s = multi[fam][kname]["summary"]
                hit += s["status_counts"].get(status, 0)
                total += s["instances"]
        return [hit, total]

    aggregates = {
        "small_generator_exact": tally(["planted_small", "holdout_small"], "EXACT_PRIMAL_DUAL"),
        "wide_development_exact": tally(["planted_wide"], "EXACT_PRIMAL_DUAL"),
        "wide_development_enclosure": tally(["planted_wide"], "ENCLOSURE"),
        "wide_holdout_exact": tally(["holdout_wide"], "EXACT_PRIMAL_DUAL"),
        "wide_holdout_enclosure": tally(["holdout_wide"], "ENCLOSURE"),
        "wide_all_enclosure": tally(["planted_wide", "holdout_wide"], "ENCLOSURE"),
        "tight_not_converged": tally(["planted_wide_tight"], "NOT_CONVERGED"),
        "ablation_not_converged": tally(["ablation_no_rounding"], "NOT_CONVERGED"),
    }
    require(aggregates["small_generator_exact"] == [42, 42], "small generator: exact count")
    # the four small-generator instances (among seeds 1-301) that end ENCLOSURE at width 1/1000;
    # each bracket contains the planted optimum, and at width 1/10^6 each ends exact
    listed = {}
    for name in ("small_generator_enclosures", "small_generator_enclosures_tight"):
        runs = multi[name]["instances"]
        listed[name] = [[r["seed"], r["K"], r["status"]] for r in runs]
        pairs = [(r["seed"], r["K"]) for r in runs]
        require(pairs == L.SMALL_GENERATOR_ENCLOSURE_INSTANCES, f"{name}: instances")
        for r in runs:
            a0 = F(r["planted"]["alpha0"])
            if r["status"] == "ENCLOSURE":
                require(F(r["lo"]) <= a0 <= F(r["hi"]), f"{name}: bracket misses the optimum")
            else:
                require(r["status"] == "EXACT_PRIMAL_DUAL" and F(r["alpha_star"]) == a0, name)
    require(
        all(st == "ENCLOSURE" for _, _, st in listed["small_generator_enclosures"])
        and all(st == "EXACT_PRIMAL_DUAL" for _, _, st in listed["small_generator_enclosures_tight"]),
        "small generator: listed enclosure instances",
    )
    return {
        "families": table,
        "aggregates_hit_of_total": aggregates,
        "small_generator_listed_instances_seed_K_status": listed,
        "non_ablation_totals": {
            "EXACT_PRIMAL_DUAL": exact_total,
            "ENCLOSURE": enclosure_total,
            "NOT_CONVERGED": not_converged_total,
        },
        "bit_gate_bounds": {"point_bits": POINT_BITS_BOUND, "cut_entry_bits": CUT_ENTRY_BITS_BOUND},
        "bit_gate_passed": gate,
        "caps": caps,
        "single_instances": singles,
    }


# ---------------------------------------------------------------------------------------
# 5. Binary forms
# ---------------------------------------------------------------------------------------


def test_binary_forms(cert: dict) -> dict:
    F = Fraction
    forms = cert["binary_forms"]
    q = forms["quartic_x4_y4_x2y2"]
    require(q["lmi"]["status"] == "EXACT_PRIMAL_DUAL" and q["lmi"]["alpha_star"] == "-2", "quartic")
    require(q["lmi"]["upper"]["lam"] == ["-1"], "quartic Gram parameter")
    require(q["p_star"] == ["1", "0", "-2", "0", "1"], "quartic p_star must be (x^2 - y^2)^2")
    require(poly_product([[1, 0, -1], [1, 0, -1]]) == [F(x) for x in q["p_star"]], "(x^2-y^2)^2")
    zeros = sorted(tuple(z["point"]) for z in q["rational_real_zeros"])
    require(zeros == [("1", "-1"), ("1", "1")], "quartic zeros")
    require(q["sharp_for_nonnegativity"] is True, "quartic sharpness")

    rows = {}
    for name, (a, c, expected) in L.binary_form_cases().items():
        res = forms[name]
        status = res["lmi"]["status"]
        row = {"status": status}
        if expected is not None:
            require(status == "EXACT_PRIMAL_DUAL", f"{name}: expected an exact result")
            require(res["lmi"]["alpha_star"] == frac_str(expected), f"{name}: threshold")
            require(len(res["rational_real_zeros"]) >= 1, f"{name}: no rational zero reported")
            for zero in res["rational_real_zeros"]:
                x0, y0 = F(zero["point"][0]), F(zero["point"][1])
                p_at = L.form_eval([expected * F(ai) + F(ci) for ai, ci in zip(a, c)], x0, y0)
                a_at = L.form_eval(a, x0, y0)
                require(p_at == 0 and a_at > 0, f"{name}: zero or a-value")
                # below the threshold the form is negative at this point
                below = expected - F(1, 10**6)
                value = L.form_eval([below * F(ai) + F(ci) for ai, ci in zip(a, c)], x0, y0)
                require(value < 0, f"{name}: form not negative below the threshold")
            row["alpha_star"] = res["lmi"]["alpha_star"]
            row["zeros"] = [z["point"] for z in res["rational_real_zeros"]]
        elif status == "ENCLOSURE":
            row["lo"], row["hi"] = res["lmi"]["lo"], res["lmi"]["hi"]
            row["threshold_identification"] = res["threshold_identification"]
            if res["threshold_identification"] == "DISCRIMINANT_ROOT":
                require(res["threshold_polynomial"]["threshold_irrational"] is True, f"{name}: irr")
            else:
                require("threshold_polynomial" not in res, f"{name}: unidentified threshold")
        rows[name] = row
    # (1 + sqrt 2)/2 from the factorisation (x^2+y^2) * (alpha*(x^2+y^2) - x^2 - x*y)
    # and the same threshold for (x^2+y^2)^2 * (alpha*(x^2+y^2) - x^2 - x*y), whose discriminant
    # is identically zero, so that the threshold is enclosed but not identified
    for name in ("quartic_sqrt2", "sextic_double_circle_factor"):
        lo, hi = F(forms[name]["lmi"]["lo"]), F(forms[name]["lmi"]["hi"])
        require(2 * lo > 1 and (2 * lo - 1) ** 2 < 2 < (2 * hi - 1) ** 2, f"{name} bracket")
    identification = {
        name: res["threshold_identification"]
        for name, res in sorted(forms.items())
        if "threshold_identification" in res
    }
    require(
        identification["quartic_x4_y4_enclosure"] == "NOT_ATTEMPTED_A_NOT_CIRCLE_POWER"
        and identification["sextic_double_circle_factor"] == "DISCRIMINANT_IDENTICALLY_ZERO",
        "threshold identification",
    )
    require(rows["quartic_infeasible"]["status"] == "INFEASIBLE", "infeasible quartic")
    exact = sorted(n for n, r in rows.items() if r["status"] == "EXACT_PRIMAL_DUAL")
    enclosure = sorted(n for n, r in rows.items() if r["status"] == "ENCLOSURE")
    require(len(exact) == 8 and len(enclosure) == 5, "binary form status counts")
    # dual witnesses that are point evaluations z(x0, y0): present for five forms, absent for
    # three. The zeros themselves come from the rational-root search on p*, not from these.
    point_evaluations = {
        name: res["dual_witness_point_evaluations"]
        for name, res in sorted(forms.items())
        if "dual_witness_point_evaluations" in res
    }
    require(
        point_evaluations
        == {
            "quartic_p_star_zero": [["1", "0"]],
            "quartic_planted_zero_2_1": [["2", "1"]],
            "quartic_x4_y4_cross": [["1", "-1"]],
            "quartic_x4_y4_x2y2": [],
            "sextic_circle_x2y2": [],
            "sextic_planted_one_zero": [["3", "1"]],
            "sextic_planted_two_zeros": [],
            "sextic_x6_y6_x3y3": [["1", "1"]],
        },
        "dual witness point evaluations",
    )
    # p* identically zero (c = -2a): every point is a zero; one point with a > 0 is exhibited
    zero_form = forms["quartic_p_star_zero"]
    require(zero_form["p_star_identically_zero"] is True, "p_star = 0 not flagged")
    require(zero_form["sharp_for_nonnegativity"] is True, "p_star = 0: not sharp")
    return {
        "forms": rows,
        "exact": len(exact),
        "enclosure": len(enclosure),
        "enclosure_threshold_identification": identification,
        "dual_witness_point_evaluations": point_evaluations,
        "quartic_x4_y4_x2y2_gram_parameter": q["lmi"]["upper"]["lam"][0],
    }


# ---------------------------------------------------------------------------------------
# 6. Independent checker, negative controls, regeneration, hygiene
# ---------------------------------------------------------------------------------------

REQUIRED_CONTROLS = {
    "sos_entry_perturbed": "SOS_RESIDUAL",
    "dual_weight_negative": "DUAL_WEIGHT_NONPOSITIVE",
    "witness_with_nonnegative_value": "WITNESS_NOT_NEGATIVE",
    "enclosure_lo_not_below_hi": "ENCLOSURE_ORDER",
    "upper_bound_below_true_threshold": "SOS_RESIDUAL",
}


def test_checker(checker, cert: dict, text: str) -> dict:
    summary = checker.check_certificate(cert)
    rejected = checker.run_negative_controls(cert)
    for name, code in REQUIRED_CONTROLS.items():
        require(rejected.get(name) == code, f"negative control {name}: got {rejected.get(name)}")
    require(len(rejected) == len(checker.negative_controls(cert)), "a negative control was skipped")

    # the control harness itself must fail on a mutation that changes nothing
    harness_failed = False
    try:
        checker.run_negative_controls(cert, [("no_change", "SOS_RESIDUAL", lambda c: None)])
    except checker.VerificationError as exc:
        harness_failed = str(exc).startswith("CONTROL_NOT_REJECTED")
    require(harness_failed, "control harness accepted an unchanged certificate as rejected")
    # ... and on a rejection for the wrong reason
    wrong_reason = False
    try:
        name, _, mutate = checker.negative_controls(cert)[0]
        checker.run_negative_controls(cert, [(name, "ENCLOSURE_ORDER", mutate)])
    except checker.VerificationError as exc:
        wrong_reason = str(exc).startswith("CONTROL_WRONG_REASON")
    require(wrong_reason, "control harness ignored the rejection reason")

    float_rejected = False
    try:
        json.loads('{"alpha_star": 1.5}', parse_float=checker.reject_float)
    except checker.VerificationError:
        float_rejected = True
    require(float_rejected, "checker loader accepted a float token")

    # the report-only bisection baseline isolates the threshold also for a wide request: the
    # golden ratio pencil at width 10 (the checker requires one root in the baseline interval)
    wide = L.solve_pencil([[1, 0], [0, 1]], [[0, -1], [-1, -1]], 10)
    require(wide["status"] == "ENCLOSURE", "golden ratio pencil at width 10")
    require(checker.check_pencil(wide, "golden_ratio_width_10") == "ENCLOSURE", "width 10")

    # a width far below 10^-420, where a recursive simplest_rational_between ran out of stack
    tiny = L.solve_pencil([[1, 0], [0, 1]], [[0, -1], [-1, -1]], Fraction(1, 10**800))
    require(tiny["status"] == "ENCLOSURE", "golden ratio pencil at width 10^-800")
    require(checker.check_pencil(tiny, "golden_ratio_width_10e-800") == "ENCLOSURE", "10^-800")

    regenerated = L.certificate_text(L.build_certificate()) + "\n"
    require(regenerated == text, "committed certificate.json differs from the regenerated one")
    require(L.certificate_text(json.loads(text)) + "\n" == text, "certificate text round trip")
    return {
        "checker_verdict": "PASS",
        "negative_controls_rejected": len(rejected),
        "required_controls": {k: rejected[k] for k in sorted(REQUIRED_CONTROLS)},
        "control_harness_self_checks": 2,
        "certificate_regeneration": "BYTE_IDENTICAL",
        "golden_ratio_width_10_to_minus_800_lo_hi_bits": [tiny["lo_bits"], tiny["hi_bits"]],
        "golden_ratio_width_10": {
            "lo": wide["lo"],
            "hi": wide["hi"],
            "bisection_baseline": [wide["bisection_baseline"]["lo"], wide["bisection_baseline"]["hi"]],
        },
        "certificate_bytes": len(text.encode("utf-8")),
        "enclosure_runs_checked": summary["one_parameter"]["enclosure_runs_checked"],
    }


def hygiene_findings(src: str) -> list[str]:
    found = []
    host_path = "/" + "home" + "/" + "[a-zA-Z0-9_.-]+"
    if re.search(host_path, src) is not None:
        found.append("host_path")
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Assert):
            found.append("bare_assert")
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            found.append("float_literal")
        if isinstance(node, ast.Name) and node.id == "float":
            found.append("float_name")
        if isinstance(node, ast.Attribute) and node.attr == "sqrt":
            found.append("sqrt_call")
    return found


def test_hygiene() -> dict:
    files = [
        REPO_ROOT / "verge" / "lmi_lakatos.py",
        REPO_ROOT / "tests" / "test_lmi_lakatos.py",
        RESULT_DIR / "verify.py",
        RESULT_DIR / "gate_sweep.py",
    ]
    for path in files:
        found = hygiene_findings(path.read_text(encoding="utf-8"))
        require(found == [], f"{path.name}: {found}")
    host = "/" + "home" + "/" + "someone"
    planted = f"import math\nx = 1.5\nassert x\ny = float(2)\nz = math.sqrt(2)\np = '{host}/x'\n"
    expected = ["bare_assert", "float_literal", "float_name", "host_path", "sqrt_call"]
    require(sorted(hygiene_findings(planted)) == expected, "hygiene scan missed a planted violation")
    return {"python_files_scanned": len(files), "planted_violations_caught": len(expected)}


def main() -> int:
    checker = load_checker()
    text = (RESULT_DIR / "certificate.json").read_text(encoding="utf-8")
    cert = json.loads(text, parse_float=checker.reject_float)
    out = {
        "suite": "M13_x_M4_polynomial_and_conic_Lakatos_lifting",
        "univariate": test_univariate_tools(checker, cert),
        "one_parameter": test_one_parameter(cert),
        "exact_lp": test_exact_lp(),
        "multi_parameter": test_multi_parameter(cert),
        "binary_forms": test_binary_forms(cert),
        "checker": test_checker(checker, cert, text),
        "hygiene": test_hygiene(),
        "verdict": "PASS",
    }
    print(json.dumps(out, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
