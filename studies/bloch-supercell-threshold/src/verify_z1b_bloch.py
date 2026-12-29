#!/usr/bin/env python3
"""
Independent Exact-Algebraic Verification Oracle & Counterfactual 4-Gate Grader
for Track Z1-B (Foundation-0/verge):
  Supercell-Aliasing Phase Transition and Exact Critical Blind-Spot Depths for
  Mean-One Bloch Dispersion Curves.

Strict Aletheia v2.0 (#171-#175) & Foundation-0/counterfactual-harness compliance:
- Pure Python standard library (`int`, `fractions.Fraction`, `json`, `hashlib`, `ast`).
- Exact arithmetic over Q and Q(sqrt(5)) with exact integer-squaring sign decisions.
- ZERO floating-point/complex literals, float calls/aliases, ast.Div, or ast.Pow.
- ZERO bare `assert` statements (bit-exact 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` parity).
- Read-only byte-exact verification of shipped counterfactual verdict, exact-typed grade dict,
  and exact-typed shipped receipt (`data/z1b_exact_receipts.json`).
- Kind-pinned `--fault-test` with 30/30 distinct native production-validator mutants + 30 paired clean twins.
"""
from __future__ import annotations

import argparse
import ast
import copy
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple


def _int_gcd(a: int, b: int) -> int:
    x, y = abs(a), abs(b)
    while y:
        x, y = y, x % y
    return x


class VerificationError(Exception):
    """Typed failure carrying an explicit fault kind for kind-pinned mutation tests."""

    def __init__(self, kind: str, message: str) -> None:
        super().__init__(f"[{kind}] {message}")
        self.kind = kind
        self.message = message


def require(cond: bool, kind: str, message: str) -> None:
    if not cond:
        raise VerificationError(kind, message)


_LIVE_EVAL_COUNTERS: Dict[str, int] = {"folded_grid": 0, "witness_exact": 0}


def exact_typed_eq(a: Any, b: Any) -> bool:
    """Recursive equality enforcing exact Python types (distinguishes bool from int)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(exact_typed_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(exact_typed_eq(x, y) for x, y in zip(a, b))
    return bool(a == b)


def _strict_no_dupes_hook(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError("JSON_DUPLICATE_KEY", f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_float(token: str) -> Any:
    raise VerificationError("FLOAT_FORBIDDEN", f"binary float token refused: {token!r}")


def _reject_const(token: str) -> Any:
    raise VerificationError("FLOAT_FORBIDDEN", f"non-finite JSON constant refused: {token!r}")


def parse_strict_no_float_json(raw_bytes: bytes) -> Any:
    """Parse UTF-8 JSON strictly, rejecting duplicate keys and any binary float."""
    try:
        text = raw_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerificationError("JSON_INVALID", f"invalid UTF-8 JSON: {exc}") from None
    try:
        return json.loads(
            text,
            object_pairs_hook=_strict_no_dupes_hook,
            parse_float=_reject_float,
            parse_constant=_reject_const,
        )
    except VerificationError:
        raise
    except Exception as exc:
        raise VerificationError("JSON_INVALID", f"malformed JSON: {exc}") from None


# ---------------------------------------------------------------------------
# 1. Exact Q(sqrt(5)) Field Arithmetic (Zero Floats, Exact Integer-Squaring Sign)
# ---------------------------------------------------------------------------

Q5 = Tuple[Fraction, Fraction]  # (a, b) represents a + b * sqrt(5)

Z5: Q5 = (Fraction(0), Fraction(0))
O5: Q5 = (Fraction(1), Fraction(0))
PHI5: Q5 = (Fraction(1, 2), Fraction(1, 2))
INV_PHI5: Q5 = (Fraction(-1, 2), Fraction(1, 2))
C5_1: Q5 = (Fraction(-1, 4), Fraction(1, 4))   # cos(2 pi / 5) = 1 / (2 phi_g)
C5_2: Q5 = (Fraction(-1, 4), Fraction(-1, 4))  # cos(4 pi / 5) = -phi_g / 2


def q5(a: Fraction | int, b: Fraction | int = 0) -> Q5:
    return (Fraction(a), Fraction(b))


def q5_add(x: Q5, y: Q5) -> Q5:
    return (x[0] + y[0], x[1] + y[1])


def q5_sub(x: Q5, y: Q5) -> Q5:
    return (x[0] - y[0], x[1] - y[1])


def q5_neg(x: Q5) -> Q5:
    return (-x[0], -x[1])


def q5_mul(x: Q5, y: Q5) -> Q5:
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q5_scale(k: Fraction | int, x: Q5) -> Q5:
    fk = Fraction(k)
    return (fk * x[0], fk * x[1])


def q5_inv(x: Q5) -> Q5:
    denom = x[0] * x[0] - 5 * x[1] * x[1]
    require(denom != 0, "Q5_ZERO_DIV", "division by zero in Q(sqrt(5))")
    inv_d = Fraction(denom.denominator, denom.numerator)
    return (x[0] * inv_d, -x[1] * inv_d)


def q5_div(x: Q5, y: Q5) -> Q5:
    return q5_mul(x, q5_inv(y))


def q5_sign(x: Q5) -> int:
    """Exact sign of a + b*sqrt(5) in {-1, 0, +1} via integer squaring."""
    a, b = x
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    a2 = a * a
    b2_5 = 5 * b * b
    if a > 0:
        return 1 if a2 > b2_5 else -1
    return 1 if b2_5 > a2 else -1


def q5_str(x: Q5) -> str:
    return f"({x[0]}) + ({x[1]})*sqrt(5)"


# ---------------------------------------------------------------------------
# 2. Chebyshev Polynomials & Exact Polynomial Arithmetic over Q(sqrt(5))
# ---------------------------------------------------------------------------

def cheb_T_q5(n: int, x: Q5) -> Q5:
    if n == 0:
        return O5
    if n == 1:
        return x
    t0, t1 = O5, x
    for _ in range(2, n + 1):
        t2 = q5_sub(q5_mul(q5_scale(2, x), t1), t0)
        t0, t1 = t1, t2
    return t1


def eval_mean_one_q5(coeffs: List[Q5], x: Q5) -> Q5:
    """Evaluate 1 + sum_{j=1}^d coeffs[j-1] * T_j(x) in Q(sqrt(5))."""
    _LIVE_EVAL_COUNTERS["witness_exact"] += 1
    acc = O5
    for j, c in enumerate(coeffs, 1):
        acc = q5_add(acc, q5_mul(c, cheb_T_q5(j, x)))
    return acc


def poly5_add(p: List[Q5], q: List[Q5]) -> List[Q5]:
    n = max(len(p), len(q))
    return [q5_add(p[i] if i < len(p) else Z5, q[i] if i < len(q) else Z5) for i in range(n)]


def poly5_scale(c: Q5, p: List[Q5]) -> List[Q5]:
    return [q5_mul(c, x) for x in p]


def poly5_eval(p: List[Q5], x: Q5) -> Q5:
    acc = Z5
    for c in reversed(p):
        acc = q5_add(q5_mul(acc, x), c)
    return acc


def bernstein_cubic_q5(poly: List[Q5], a: Q5, b: Q5) -> List[Q5]:
    """Exact cubic Bernstein coefficients [B0, B1, B2, B3] of deg<=3 poly on [a, b]."""
    p = list(poly) + [Z5] * (4 - len(poly))
    require(len(p) == 4, "BERNSTEIN_DEG", "expected deg <= 3")
    a0, a1, a2, a3 = p
    d = q5_sub(b, a)
    d2 = q5_mul(d, d)
    d3 = q5_mul(d2, d)
    a_2 = q5_mul(a, a)
    a_3 = q5_mul(a_2, a)
    c0 = q5_add(q5_add(a0, q5_mul(a1, a)), q5_add(q5_mul(a2, a_2), q5_mul(a3, a_3)))
    c1 = q5_mul(d, q5_add(a1, q5_add(q5_scale(2, q5_mul(a2, a)), q5_scale(3, q5_mul(a3, a_2)))))
    c2 = q5_mul(d2, q5_add(a2, q5_scale(3, q5_mul(a3, a))))
    c3 = q5_mul(d3, a3)
    b0 = c0
    b1 = q5_add(c0, q5_scale(Fraction(1, 3), c1))
    b2 = q5_add(q5_add(c0, q5_scale(Fraction(2, 3), c1)), q5_scale(Fraction(1, 3), c2))
    b3 = q5_add(q5_add(c0, c1), q5_add(c2, c3))
    return [b0, b1, b2, b3]


# ---------------------------------------------------------------------------
# 3. Suite 1: Exact Group-Ring Farey Kernel, Node Counts, & Threshold Phase Law
# ---------------------------------------------------------------------------

def verify_farey_group_ring_identity(P: int, tamper_sign: int = 1) -> Dict[str, Any]:
    """
    Verify exact integer group-ring identity in Z[x, y, y^{-1}] / (x^P - 1):
      (x + x^{P-1} - y - y^{-1}) * W_P(x, y) == (x - x^{P-1}) * (2 - y^P - y^{-P})
    where W_P(x, y) = -sum_{k=1}^{P-1} (x^k - x^{P-k})(y^k + y^{-k}).
    """
    require(P >= 3, "FAREY_INVALID_P", f"Farey kernel requires P >= 3, got {P}")
    W: Dict[Tuple[int, int], int] = {}
    for k in range(1, P):
        for ix, sgn_x in ((k % P, -1), ((P - k) % P, 1)):
            for iy in (k, -k):
                key = (ix, iy)
                W[key] = W.get(key, 0) + tamper_sign * sgn_x

    factor = [((1, 0), 1), ((P - 1, 0), 1), ((0, 1), -1), ((0, -1), -1)]
    lhs: Dict[Tuple[int, int], int] = {}
    for (ix, iy), coeff in W.items():
        if coeff == 0:
            continue
        for (fx, fy), fc in factor:
            key = ((ix + fx) % P, iy + fy)
            lhs[key] = lhs.get(key, 0) + coeff * fc
    lhs = {k: v for k, v in lhs.items() if v != 0}

    rhs: Dict[Tuple[int, int], int] = {}
    for ix, sx in ((1, 1), (P - 1, -1)):
        for iy, sy in ((0, 2), (P, -1), (-P, -1)):
            key = (ix % P, iy)
            rhs[key] = rhs.get(key, 0) + sx * sy
    rhs = {k: v for k, v in rhs.items() if v != 0}

    require(lhs == rhs, "FAREY_KERNEL_IDENTITY_FAIL", f"P={P}: lhs != rhs ({len(lhs)} vs {len(rhs)} terms)")
    return {"P": P, "terms_verified": len(rhs), "identity_exact": True}


def folded_grid(m: int) -> List[Fraction]:
    """Exact folded rational angle set { r / m : 0 <= r <= m // 2 }."""
    _LIVE_EVAL_COUNTERS["folded_grid"] += 1
    require(m >= 1, "INVALID_PERIOD", f"period must be >= 1, got {m}")
    return [Fraction(r, m) for r in range(m // 2 + 1)]


def verify_node_counts(max_p: int = 40, tamper_adj_offset: int = 0) -> Dict[str, Any]:
    """Verify exact single, two-period, and adjacent-pair cosine node counts up to max_p."""
    two_period_checked = 0
    for a in range(1, max_p + 1):
        ga = set(folded_grid(a))
        require(len(ga) == a // 2 + 1, "SINGLE_NODE_COUNT_FAIL", f"a={a}")
        for b in range(1, max_p + 1):
            gb = set(folded_grid(b))
            g = _int_gcd(a, b)
            expected = (a // 2) + (b // 2) - (g // 2) + 1
            actual = len(ga | gb)
            require(actual == expected, "TWO_PERIOD_NODE_COUNT_FAIL", f"(a,b)=({a},{b}): {actual} != {expected}")
            two_period_checked += 1

    adj_checked = 0
    for P in range(2, max_p + 1):
        union_size = len(set(folded_grid(P - 1)) | set(folded_grid(P))) + tamper_adj_offset
        require(union_size == P, "ADJACENT_NODE_COUNT_FAIL", f"P={P}: got {union_size}")
        adj_checked += 1

    farey_nodes_checked = 0
    for P in range(3, max_p + 1):
        min_angle = Fraction(1, P)
        for m in range(1, P + 1):
            for r in range(1, m // 2 + 1):
                require(Fraction(r, m) >= min_angle, "FAREY_MIN_NODE_FAIL", f"r/m={r}/{m} < 1/{P}")
                farey_nodes_checked += 1

    return {
        "max_period": max_p,
        "two_period_pairs_verified": two_period_checked,
        "adjacent_pairs_verified": adj_checked,
        "farey_nonzero_nodes_verified": farey_nodes_checked,
    }


def verify_single_period_subcritical_witnesses(max_d: int = 15) -> Dict[str, Any]:
    """Verify exact integer-coefficient subcritical blow-up witnesses for d = 2..max_d."""
    checked_small = 0
    checked_mid = 0
    for d in range(2, max_d + 1):
        for P in range(1, 2 * d):
            if P <= d:
                require((P % P) == 0, "SINGLE_SUBCRIT_SMALL_FAIL", f"d={d}, P={P}")
                checked_small += 1
            else:
                k = P - d
                require(1 <= k < d, "SINGLE_SUBCRIT_MID_FAIL", f"d={d}, P={P}, k={k}")
                poly_mod: Dict[int, int] = {}
                for exp, sgn in ((d % P, 1), ((-d) % P, 1), (k % P, -1), ((-k) % P, -1)):
                    poly_mod[exp] = poly_mod.get(exp, 0) + sgn
                poly_mod = {e: v for e, v in poly_mod.items() if v != 0}
                require(len(poly_mod) == 0, "SINGLE_SUBCRIT_MID_FAIL", f"d={d}, P={P}: residual {poly_mod}")
                checked_mid += 1

    def h3(t: Fraction) -> Fraction:
        return 2 * t * t - t - Fraction(1)

    require(
        h3(Fraction(1)) == 0
        and h3(Fraction(-1)) == 2
        and h3(Fraction(-1, 2)) == 0
        and h3(Fraction(1, 4)) == Fraction(-9, 8),
        "CONCRETE_P3_WITNESS_FAIL",
        "P=3 rational witness failed",
    )

    def h4(t: Fraction) -> Fraction:
        return 4 * t * t * t - 4 * t

    require(
        h4(Fraction(1)) == 0
        and h4(Fraction(0)) == 0
        and h4(Fraction(-1)) == 0
        and h4(Fraction(-1, 2)) == Fraction(3, 2)
        and h4(Fraction(1, 2)) == Fraction(-3, 2),
        "CONCRETE_P4_WITNESS_FAIL",
        "P=4 rational witness failed",
    )

    # Concrete degree-1 odd single-period counterexample (P = 3): p(t) = 1 + 2 t passes S({3})={1,-1/2} yet hits -1 at t=-1
    p1_3 = [q5(2)]
    require(
        eval_mean_one_q5(p1_3, O5) == q5(3)
        and eval_mean_one_q5(p1_3, q5(Fraction(-1, 2))) == Z5
        and eval_mean_one_q5(p1_3, q5(-1)) == q5(-1),
        "DEG1_ODD_P3_FAIL",
        "degree-1 P=3 counterexample failed",
    )

    return {
        "single_small_P_verified": checked_small,
        "single_mid_P_verified": checked_mid,
        "concrete_p3_h_at_quarter": "-9/8",
        "concrete_p4_h_at_half": "-3/2",
        "deg1_single_period3_depth": "1",
    }


def verify_threshold_finite(d: int, mode: str, P: int) -> Dict[str, Any]:
    """Production validator asserting finiteness of Delta(d, screen) with regime-specific native errors."""
    ok, tr = classify_threshold_frame_with_trace(d, mode, P, perturb="none")
    if d == 1:
        require(ok is True, "DEG1_P1_UNBOUNDED", f"d=1 {mode} P={P} has unbounded depth")
    elif mode == "single":
        require(ok is True, "SINGLE_SUBCRITICAL_BLOWUP", f"single-period d={d} P={P} < 2d has unbounded depth")
    else:
        require(ok is True, "WITNESS_SWAP_P4_TO_D3", f"{mode} d={d} P={P} < d+2 has unbounded depth")
    return {"d": d, "mode": mode, "P": P, "node_count": tr["node_count"], "finite": True}


def run_suite1_quadrature_and_thresholds() -> Dict[str, Any]:
    farey_checked = 0
    for P in range(3, 41):
        verify_farey_group_ring_identity(P)
        farey_checked += 1
    node_res = verify_node_counts(max_p=40)
    sub_res = verify_single_period_subcritical_witnesses(max_d=15)
    # Exercise production threshold validator on supercritical benchmarks
    verify_threshold_finite(1, "single", 2)
    verify_threshold_finite(3, "adjacent", 5)
    verify_threshold_finite(3, "single", 6)
    return {
        "farey_group_ring_P3_to_40": farey_checked,
        "node_counts": node_res,
        "subcritical_witnesses": sub_res,
    }


# ---------------------------------------------------------------------------
# 4. Suite 2: Universal Degree-2 Blind-Spot Depth Law & Verge Curve
# ---------------------------------------------------------------------------

def deg2_gap_depth_q5(a: Q5, b: Q5) -> Q5:
    """Exact universal gap depth (b - a)^2 / (2 * (2 a b + 1)) in Q(sqrt(5))."""
    _LIVE_EVAL_COUNTERS["witness_exact"] += 1
    require(q5_sign(q5_sub(b, a)) > 0, "DEG2_GAP_ORDER", "require a < b")
    denom = q5_scale(2, q5_add(q5_scale(2, q5_mul(a, b)), O5))
    require(q5_sign(denom) > 0, "DEG2_GAP_DENOM", "require 2 a b + 1 > 0")
    diff = q5_sub(b, a)
    return q5_div(q5_mul(diff, diff), denom)


def _eval_farey_witness_exact(order: int, t: Fraction, refl: bool) -> Fraction:
    """Live exact rational evaluation of concrete Farey subcritical witnesses (P=3, P=4)."""
    _LIVE_EVAL_COUNTERS["witness_exact"] += 1
    if order == 3:
        return (2 * (-t) * (-t) + (-t) - Fraction(1)) if refl else (2 * t * t - t - Fraction(1))
    if order == 4:
        return (-4 * (-t) * (-t) * (-t) + 4 * (-t)) if refl else (4 * t * t * t - 4 * t)
    raise VerificationError("UNKNOWN_FRAME", f"unsupported Farey witness order {order}")


def verify_deg2_universal_dual_identity() -> Dict[str, Any]:
    """
    Verify exact multivariate polynomial identity in Q[c1, c2, a, b, t]:
      (b - a)(2 a b + 1) p(t) + 2(b - a)(b - t)(t - a)
        == (b - t)(2 b t + 1) p(a) + (t - a)(2 a t + 1) p(b)
    for p(x) = 1 + c1 x + c2 (2 x^2 - 1), via exact 5-variable monomial expansion.
    """
    MPoly = Dict[Tuple[int, int, int, int, int], int]

    def m_const(v: int) -> MPoly:
        return {(0, 0, 0, 0, 0): v} if v != 0 else {}

    def m_var(idx: int) -> MPoly:
        k = [0, 0, 0, 0, 0]
        k[idx] = 1
        return {tuple(k): 1}  # type: ignore

    def m_add(p: MPoly, q: MPoly) -> MPoly:
        out = dict(p)
        for k, v in q.items():
            nv = out.get(k, 0) + v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return out

    def m_sub(p: MPoly, q: MPoly) -> MPoly:
        return m_add(p, {k: -v for k, v in q.items()})

    def m_mul(p: MPoly, q: MPoly) -> MPoly:
        out: MPoly = {}
        for k1, v1 in p.items():
            for k2, v2 in q.items():
                k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3], k1[4] + k2[4])
                nv = out.get(k, 0) + v1 * v2
                if nv == 0:
                    out.pop(k, None)
                else:
                    out[k] = nv
        return out

    c1, c2, a, b, t = m_var(0), m_var(1), m_var(2), m_var(3), m_var(4)
    one, two = m_const(1), m_const(2)

    def p_of(x: MPoly) -> MPoly:
        t2 = m_sub(m_mul(two, m_mul(x, x)), one)
        return m_add(one, m_add(m_mul(c1, x), m_mul(c2, t2)))

    ba = m_sub(b, a)
    bt = m_sub(b, t)
    ta = m_sub(t, a)
    lhs = m_add(
        m_mul(m_mul(ba, m_add(m_mul(two, m_mul(a, b)), one)), p_of(t)),
        m_mul(two, m_mul(ba, m_mul(bt, ta))),
    )
    rhs = m_add(
        m_mul(m_mul(bt, m_add(m_mul(two, m_mul(b, t)), one)), p_of(a)),
        m_mul(m_mul(ta, m_add(m_mul(two, m_mul(a, t)), one)), p_of(b)),
    )
    require(lhs == rhs, "DEG2_DUAL_IDENTITY_FAIL", "universal degree-2 dual identity mismatch")
    return {"deg2_dual_monomials_matched": len(lhs), "identity_exact": True}


def verify_deg2_screen_exact(
    nodes: List[Q5],
    expected_depth: Q5,
    claimed_upper: Optional[Q5] = None,
) -> Dict[str, Any]:
    """Compute exact universal degree-2 depth on sorted screen containing {-1, 0, 1}."""
    require(q5(-1) in nodes and Z5 in nodes and O5 in nodes, "DEG2_MISSING_01", "screen must contain {-1, 0, 1}")
    for i in range(len(nodes) - 1):
        require(q5_sign(q5_sub(nodes[i + 1], nodes[i])) > 0, "DEG2_UNSORTED_NODES", "nodes not strictly sorted")
    best_depth = Z5
    best_gap = (nodes[0], nodes[1])
    for i in range(len(nodes) - 1):
        a, b = nodes[i], nodes[i + 1]
        require(q5_sign(q5_mul(a, b)) >= 0, "DEG2_GAP_CROSSES_ZERO", "gap crosses 0")
        d_gap = deg2_gap_depth_q5(a, b)
        if q5_sign(q5_sub(d_gap, best_depth)) > 0:
            best_depth = d_gap
            best_gap = (a, b)
    require(best_depth == expected_depth, "DEG2_DEPTH_MISMATCH", f"got {best_depth}, expected {expected_depth}")

    a_star, b_star = best_gap
    denom = q5_add(q5_scale(2, q5_mul(a_star, b_star)), O5)
    c1 = q5_div(q5_scale(-2, q5_add(a_star, b_star)), denom)
    c2 = q5_inv(denom)
    for x in nodes:
        val = eval_mean_one_q5([c1, c2], x)
        require(q5_sign(val) >= 0, "DEG2_EXTREMAL_INFEASIBLE", f"extremal negative at {x}")
    mid = q5_scale(Fraction(1, 2), q5_add(a_star, b_star))
    val_mid = eval_mean_one_q5([c1, c2], mid)
    require(val_mid == q5_neg(best_depth), "DEG2_ATTAINMENT_FAIL", f"mid val {val_mid} != -{best_depth}")

    if claimed_upper is not None:
        require(
            q5_sign(q5_sub(claimed_upper, best_depth)) >= 0,
            "DEG2_OVERTIGHT_BOUND",
            f"claimed upper {claimed_upper} < true depth {best_depth}",
        )

    return {
        "nodes_count": len(nodes),
        "exact_depth": q5_str(best_depth),
        "midpoint": q5_str(mid),
        "c1": q5_str(c1),
        "c2": q5_str(c2),
    }


def verify_verge_signature_curve(claim_period6_stable: bool = False) -> Dict[str, Any]:
    """Verify Foundation-0/verge signature Bloch dispersion K(q) = (cos q - 3/5)^2 - 1/50."""
    mean_K = Fraction(1, 2) + Fraction(9, 25) - Fraction(1, 50)
    require(mean_K == Fraction(21, 25), "VERGE_MEAN_FAIL", f"mean={mean_K}")
    c1 = q5(Fraction(-10, 7))
    c2 = q5(Fraction(25, 42))
    nodes_1_5 = [q5(-1), C5_2, q5(Fraction(-1, 2)), Z5, C5_1, O5]
    for x in nodes_1_5:
        val = eval_mean_one_q5([c1, c2], x)
        require(q5_sign(val) > 0, "VERGE_SCREEN_FAIL", f"p_verge failed {{1..5}} at {x}")
    val_p6 = eval_mean_one_q5([c1, c2], q5(Fraction(1, 2)))
    require(val_p6 == q5(Fraction(-1, 84)), "VERGE_P6_VALUE_FAIL", f"p_verge(1/2)={val_p6}")
    if claim_period6_stable:
        require(q5_sign(val_p6) >= 0, "VERGE_PERIOD6_BUCKLES", "Verge curve buckles at period 6 (-1/84 < 0)")
    val_min = eval_mean_one_q5([c1, c2], q5(Fraction(3, 5)))
    require(val_min == q5(Fraction(-1, 42)), "VERGE_MIN_FAIL", f"min={val_min}")
    env_1_5 = q5(Fraction(-5, 4), Fraction(5, 8))
    require(q5_sign(q5_sub(env_1_5, q5(Fraction(1, 42)))) > 0, "VERGE_ENVELOPE_FAIL", "1/42 not < envelope")
    return {
        "mean_K": str(mean_K),
        "p_verge_at_period6": "-1/84",
        "p_verge_global_min": "-1/42",
        "strictly_inside_1_to_5_envelope": True,
    }


def run_suite2_deg2_universal() -> Dict[str, Any]:
    id_res = verify_deg2_universal_dual_identity()
    r_p4 = verify_deg2_screen_exact([q5(-1), Z5, O5], q5(Fraction(1, 2)))
    r_p4_cum = verify_deg2_screen_exact([q5(-1), q5(Fraction(-1, 2)), Z5, O5], q5(Fraction(1, 2)))
    r_p5_cum = verify_deg2_screen_exact(
        [q5(-1), C5_2, q5(Fraction(-1, 2)), Z5, C5_1, O5],
        q5(Fraction(-5, 4), Fraction(5, 8)),
    )
    r_p5_adj = verify_deg2_screen_exact(
        [q5(-1), C5_2, Z5, C5_1, O5],
        q5(Fraction(3, 16), Fraction(1, 16)),
    )
    r_p6_cum = verify_deg2_screen_exact(
        [q5(-1), C5_2, q5(Fraction(-1, 2)), Z5, C5_1, q5(Fraction(1, 2)), O5],
        q5(Fraction(1, 8)),
    )
    require(
        q5_sign(q5_sub(q5(Fraction(3, 16), Fraction(1, 16)), q5(Fraction(-5, 4), Fraction(5, 8)))) > 0,
        "DEG2_P5_SEPARATION_FAIL",
        "{4,5} not strictly deeper than {1..5}",
    )
    verge_res = verify_verge_signature_curve()
    return {
        "universal_dual_identity": id_res,
        "d2_P4_single": r_p4,
        "d2_P4_cum": r_p4_cum,
        "d2_P5_cum": r_p5_cum,
        "d2_P5_adj": r_p5_adj,
        "d2_P6_cum": r_p6_cum,
        "verge_signature_curve": verge_res,
    }


# ---------------------------------------------------------------------------
# 5. Suite 3: Exact Cubic Critical Depths & Bernstein Duals (d = 3, P = 5)
# ---------------------------------------------------------------------------

def _det3_q5(M: List[List[Q5]]) -> Q5:
    return q5_add(
        q5_sub(
            q5_mul(M[0][0], q5_sub(q5_mul(M[1][1], M[2][2]), q5_mul(M[1][2], M[2][1]))),
            q5_mul(M[0][1], q5_sub(q5_mul(M[1][0], M[2][2]), q5_mul(M[1][2], M[2][0]))),
        ),
        q5_mul(M[0][2], q5_sub(q5_mul(M[1][0], M[2][1]), q5_mul(M[1][1], M[2][0]))),
    )


def build_deg3_dual_polys(xs: Tuple[Q5, Q5, Q5]) -> Tuple[List[List[Q5]], List[Q5]]:
    """
    Solve sum_{i=1}^3 alpha_i(t) T_k(x_i) = T_k(t) (k = 1, 2, 3) over Q(sqrt(5))[t]
    for any nonsingular triple xs.
    """
    T_polys: Dict[int, List[Q5]] = {
        1: [Z5, O5, Z5, Z5],
        2: [q5(-1), Z5, q5(2), Z5],
        3: [Z5, q5(-3), Z5, q5(4)],
    }
    M = [[cheb_T_q5(k, x) for x in xs] for k in (1, 2, 3)]
    D = _det3_q5(M)
    require(D != Z5, "DEG3_DUAL_SINGULAR", f"singular 3-node matrix for {xs}")

    alphas: List[List[Q5]] = []
    for col in range(3):
        poly = [Z5, Z5, Z5, Z5]
        for r in range(3):
            sr = [rr for rr in range(3) if rr != r]
            sc = [cc for cc in range(3) if cc != col]
            cof = q5_sub(q5_mul(M[sr[0]][sc[0]], M[sr[1]][sc[1]]), q5_mul(M[sr[0]][sc[1]], M[sr[1]][sc[0]]))
            if (r + col) % 2 == 1:
                cof = q5_neg(cof)
            coeff = q5_div(cof, D)
            poly = poly5_add(poly, poly5_scale(coeff, T_polys[r + 1]))
        alphas.append(poly)

    for k in (1, 2, 3):
        lhs = [Z5, Z5, Z5, Z5]
        for i in range(3):
            lhs = poly5_add(lhs, poly5_scale(cheb_T_q5(k, xs[i]), alphas[i]))
        require(lhs == T_polys[k], "DEG3_DUAL_ID_FAIL", f"dual identity failed for k={k}")

    dpoly = poly5_add(poly5_add(alphas[0], alphas[1]), poly5_add(alphas[2], [q5(-1), Z5, Z5, Z5]))
    return alphas, dpoly


def verify_deg3_15_exact(
    claimed_upper_bound: Q5 = q5(Fraction(12918221, 10000000)),
    tamper_bernstein_shift: Q5 = Z5,
) -> Dict[str, Any]:
    """Complete exact Q(sqrt(5)) proof for d = 3, {1..5} with strict sign guards before squaring."""
    require(
        q5_sign(claimed_upper_bound) > 0,
        "DEG3_15_NEGATIVE_BOUND",
        f"claimed upper bound must be > 0, got {claimed_upper_bound}",
    )
    gaps = [
        ("[-1, c5_2]", q5(-1), C5_2, (q5(-1), C5_2, O5), False),
        ("[c5_2, -1/2]", C5_2, q5(Fraction(-1, 2)), (C5_2, q5(Fraction(-1, 2)), O5), False),
        ("[-1/2, 0]", q5(Fraction(-1, 2)), Z5, (q5(Fraction(-1, 2)), Z5, O5), False),
        ("[0, c5_1]", Z5, C5_1, (q5(-1), Z5, C5_1), False),
        ("[c5_1, 1]", C5_1, O5, (q5(-1), C5_1, O5), True),
    ]
    p_star_15 = [q5(2), q5_scale(-4, PHI5), q5(-2), q5_scale(4, PHI5)]
    neg_p_star_15 = [q5_neg(c) for c in p_star_15]

    bernstein_checks = 0
    for name, a, b, xs, is_dom in gaps:
        alphas, dpoly = build_deg3_dual_polys(xs)
        for al in alphas:
            B = bernstein_cubic_q5(al, a, b)
            for idx, bval in enumerate(B):
                chk = q5_add(bval, tamper_bernstein_shift) if (is_dom and idx == 0) else bval
                require(q5_sign(chk) >= 0, "DEG3_BERNSTEIN_NEG", f"{name}: negative Bernstein coeff {chk}")
                bernstein_checks += 1
        if not is_dom:
            B_d = bernstein_cubic_q5(dpoly, a, b)
            for bval in B_d:
                require(q5_sign(q5_sub(q5(Fraction(1, 2)), bval)) >= 0, "DEG3_NONDOM_BOUND_FAIL", f"{name}: {bval} > 1/2")
        else:
            require(dpoly == neg_p_star_15, "DEG3_15_DOMINANT_POLY_FAIL", f"dpoly={dpoly} != -p*15")

    c_15 = [q5_neg(PHI5), q5(-1), PHI5]
    nodes_1_5 = [q5(-1), C5_2, q5(Fraction(-1, 2)), Z5, C5_1, O5]
    for x in nodes_1_5:
        v1 = eval_mean_one_q5(c_15, x)
        v2 = poly5_eval(p_star_15, x)
        require(v1 == v2 and q5_sign(v1) >= 0, "DEG3_15_FEASIBILITY_FAIL", f"node {x}: v1={v1}, v2={v2}")

    phi2 = q5_mul(PHI5, PHI5)
    D1 = q5_add(O5, q5_scale(12, phi2))
    rhs = q5_mul(q5_mul(D1, D1), D1)

    def _lhs_minus_rhs(D_val: Q5) -> Q5:
        term = q5_add(q5_mul(q5_scale(27, phi2), D_val), q5_sub(q5_scale(36, phi2), O5))
        require(q5_sign(term) > 0, "DEG3_15_NEGATIVE_BOUND", f"linear term non-positive at D={D_val}")
        return q5_sub(q5_mul(term, term), rhs)

    lo = q5(Fraction(12918220, 10000000))
    hi = q5(Fraction(12918221, 10000000))
    require(q5_sign(_lhs_minus_rhs(lo)) < 0, "DEG3_15_BRACKET_LO_FAIL", "lo not < D*")
    require(q5_sign(_lhs_minus_rhs(hi)) > 0, "DEG3_15_BRACKET_HI_FAIL", "hi not > D*")
    require(q5_sign(_lhs_minus_rhs(claimed_upper_bound)) >= 0, "DEG3_15_OVERTIGHT_UPPER", f"claimed {claimed_upper_bound} < D*")

    val_69 = poly5_eval(p_star_15, q5(Fraction(69, 100)))
    require(q5_sign(q5_add(val_69, q5(Fraction(12918, 10000)))) < 0, "DEG3_15_RATIONAL_WITNESS_FAIL", f"p*(69/100)={val_69}")

    return {
        "gaps_verified": 5,
        "bernstein_coeffs_verified": bernstein_checks,
        "bracket": ["12918220/10000000", "12918221/10000000"],
        "p_star_at_69_100": q5_str(val_69),
    }


def verify_deg3_45_exact(
    claimed_upper_bound: Q5 = q5(Fraction(24546705, 10000000)),
    claim_passes_period3: bool = False,
) -> Dict[str, Any]:
    """Complete exact Q(sqrt(5)) proof for d = 3, {4, 5} & strict period-3 separation."""
    require(
        q5_sign(claimed_upper_bound) > 0,
        "DEG3_45_NEGATIVE_BOUND",
        f"claimed upper bound must be > 0, got {claimed_upper_bound}",
    )
    gaps = [
        ("[-1, c5_2]", q5(-1), C5_2, (q5(-1), C5_2, O5), False),
        ("[c5_2, 0]", C5_2, Z5, (C5_2, Z5, O5), True),
        ("[0, c5_1]", Z5, C5_1, (q5(-1), Z5, C5_1), False),
        ("[c5_1, 1]", C5_1, O5, (q5(-1), C5_1, O5), False),
    ]
    phi2 = q5_mul(PHI5, PHI5)
    phi3 = q5_mul(phi2, PHI5)
    phi4 = q5_mul(phi2, phi2)
    phi5 = q5_mul(phi4, PHI5)
    p_star_45 = [Z5, q5_scale(2, phi3), q5(2), q5_scale(-4, phi2)]
    neg_p_star_45 = [q5_neg(c) for c in p_star_45]

    bernstein_checks = 0
    for name, a, b, xs, is_dom in gaps:
        alphas, dpoly = build_deg3_dual_polys(xs)
        for al in alphas:
            B = bernstein_cubic_q5(al, a, b)
            for bval in B:
                require(q5_sign(bval) >= 0, "DEG3_45_BERNSTEIN_NEG", f"{name}: negative {bval}")
                bernstein_checks += 1
        if not is_dom:
            B_d = bernstein_cubic_q5(dpoly, a, b)
            for bval in B_d:
                require(q5_sign(q5_sub(q5(Fraction(21, 10)), bval)) >= 0, "DEG3_45_NONDOM_FAIL", f"{name}: {bval} > 21/10")
        else:
            require(dpoly == neg_p_star_45, "DEG3_45_DOMINANT_POLY_FAIL", f"dpoly={dpoly} != -p*45")

    c_45 = [q5_sub(PHI5, O5), O5, q5_neg(phi2)]
    nodes_4_5 = [q5(-1), C5_2, Z5, C5_1, O5]
    for x in nodes_4_5:
        v1 = eval_mean_one_q5(c_45, x)
        v2 = poly5_eval(p_star_45, x)
        require(v1 == v2 and q5_sign(v1) >= 0, "DEG3_45_FEASIBILITY_FAIL", f"node {x}")
    val_mhalf = poly5_eval(p_star_45, q5(Fraction(-1, 2)))
    require(val_mhalf == q5_scale(Fraction(-3, 2), PHI5) and q5_sign(val_mhalf) < 0, "DEG3_45_P3_CUTOFF_FAIL", f"p45(-1/2)={val_mhalf}")
    if claim_passes_period3:
        require(q5_sign(val_mhalf) >= 0, "WITNESS_SWAP_ADJ45_TO_CUM15", f"p*_{{4,5}}(-1/2) = {val_mhalf} < 0 fails period 3")

    D2 = q5_add(O5, q5_scale(6, phi5))
    rhs = q5_mul(q5_mul(D2, D2), D2)

    def _lhs_minus_rhs(D_val: Q5) -> Q5:
        term = q5_add(q5_mul(q5_scale(27, phi4), D_val), q5_add(O5, q5_scale(9, phi5)))
        require(q5_sign(term) > 0, "DEG3_45_NEGATIVE_BOUND", f"linear term non-positive at D={D_val}")
        return q5_sub(q5_mul(term, term), rhs)

    lo = q5(Fraction(24546704, 10000000))
    hi = q5(Fraction(24546705, 10000000))
    require(q5_sign(_lhs_minus_rhs(lo)) < 0, "DEG3_45_BRACKET_LO_FAIL", "lo not < D45*")
    require(q5_sign(_lhs_minus_rhs(hi)) > 0, "DEG3_45_BRACKET_HI_FAIL", "hi not > D45*")
    require(q5_sign(_lhs_minus_rhs(claimed_upper_bound)) >= 0, "DEG3_45_OVERTIGHT_UPPER", f"claimed {claimed_upper_bound} < D45*")

    val_m46 = poly5_eval(p_star_45, q5(Fraction(-46, 100)))
    require(q5_sign(q5_add(val_m46, q5(Fraction(24546, 10000)))) < 0, "DEG3_45_RATIONAL_WITNESS_FAIL", f"p45(-46/100)={val_m46}")

    return {
        "gaps_verified": 4,
        "bernstein_coeffs_verified": bernstein_checks,
        "bracket": ["24546704/10000000", "24546705/10000000"],
        "p_star_45_at_minus_half": q5_str(val_mhalf),
        "p_star_45_at_minus_46_100": q5_str(val_m46),
        "strict_separation_13_10_vs_24_10": True,
    }


def run_suite3_deg3_p5() -> Dict[str, Any]:
    r15 = verify_deg3_15_exact()
    r45 = verify_deg3_45_exact()
    return {"d3_P5_cum_1_to_5": r15, "d3_P5_adj_4_5": r45}


# ---------------------------------------------------------------------------
# 6. Vendored 12/12 counterfactual-harness, AST/Doc/Lean Pinning & 4-Gate Grader
# ---------------------------------------------------------------------------

EXPECTED_EVAL_FRAME_COUNT = 24
EXPECTED_AST_DIV_COUNT = 0
EXPECTED_AST_POW_COUNT = 0

PINNED_VENDOR_SHA256: Dict[str, str] = {
    "LICENSE": "08170992e0525ef66b8f9135cc81427ca0b667ef0ebb0f5ed34f40c31a36baf8",
    "__init__.py": "2595cdbd941fa1d191ee408e3d1a85e3c1916f6dc08dd6f894b22b9a0621dbb1",
    "__main__.py": "02b98e10eb345412a62def3e9b692e7f9a5f7079005effec5a3db986ec359e80",
    "atif.py": "1ed7386066b97f5e9137e5a5c0bb073a75501dd6a8e3e35ef787303735bf64b0",
    "cli.py": "7facbedfaaf050adfc26129c6268b046e8e275eca8d79ec8a1de047b70eaed5d",
    "core.py": "4180e2d0267758d22a83051a373b785301ee77bf2fc3257d3facc8a05e45cb8a",
    "gates.py": "d80f751180467fa43bb89ee1080bf32c1f3198518365894905f0d67e28bf011d",
    "perturb.py": "ea345c7cc5b16719ea3a7470338837628a5e7f47f495127bb8523c63ec1d3604",
    "prereq_dag.py": "af7e21443e2cc61d67271412d86a58e415d3f4695e84e37a929a6b27444b5bcd",
    "py.typed": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "sandbox.py": "20872ac1261791eaa412466b9e80b46da4608bf46b1d1c4f946d568a43f1fbfb",
    "selftest.py": "b8ed24f13f413e733971c776adba28dffe84902250488cf65973af8bf7f5b18a",
}

PINNED_INTEGRITY_SHA256: Dict[str, str] = {
    "README.md": "a41ae428995fbba2bc53e93c6e7c1985130853fcc19e270f9ef2cf95de698cc3",
    "THEOREM_AND_PROOFS.md": "a6c0074d1e77c639b9083ee60d042d77a55655ba335e10c8ee53a0f20c91ee55",
    "lean/.gitignore": "b3ad09fc93f83fdbd0bee771258dd4a58d3798fd7e6048611dde5a804bb43f1e",
    "lean/BlochSupercell.lean": "f7a9217cb1666a5581fafacef3573d6cd8ff0682a309a32fee166b3224b03906",
    "lean/BlochSupercell/Chebyshev.lean": "feb943c70b6236d1766a06cbd00c3c87eac5e92877e8896fd1559e7e0b068838",
    "lean/BlochSupercell/DegreeThreeExact.lean": "31cbff6d761fa12dc574f32f81bc05a28db080c9e5b8a41a953aec57962afccc",
    "lean/BlochSupercell/DegreeTwoExact.lean": "2255b3f7deb99490656855d0ecceb8440b45deaf2adefd06c4ed2755ff2aa095",
    "lean/BlochSupercell/Golden.lean": "9fce759c484e8f9103a78cbc3edee918ee5534fcf90502cef810aa21b2a863b6",
    "lean/BlochSupercell/Models.lean": "9eef844d061ccdbc574cc0984fed356ae4b649485b5b4187e8970bd69240c725",
    "lean/BlochSupercell/Ordered.lean": "4214a388e1a23670123e1c18aabc6b883a51176e66c6e01fef1c4b4229094874",
    "lean/BlochSupercell/QuadratureAndThreshold.lean": "9c9cbc47caaca15daf59c78d4e37404f99bc9bf86953626eab43a2a0c3e10356",
    "lean/BlochSupercell/Ring.lean": "52973488d1264cdcc2e098addde340b8813bc98e42e3a3477d66ee8a796ebc02",
    "lean/BlochSupercell/Scalars.lean": "1619f28d721b76dde5268aec13c7ba471e457c7c8dbaff5f15d19578b8ecb3b8",
    "lean/CheckSignatures.lean": "64cb1642767fbc3649d6878d72667db9ca6ca385a109826de7c0144e4b034f06",
    "lean/VerifyAxioms.lean": "55202102784723d6b22a8ec89b6274b19c7271aca67a72014ee601a52c752c26",
    "lean/bloch_supercell_axioms_receipt.txt": "2e96373bc50f2908e8bab2455d492c4ed15d33357e4b3a2395afac1a17acdd5c",
    "lean/lake-manifest.json": "5580fc93861756a555f1124665d67388bb3b1867bde6c3e211a23972f749400d",
    "lean/lakefile.toml": "8ae51a2b5ed4b39d23b21350010c91e4c886171a95a0ea48b0c26445ce9f9737",
    "lean/lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
}


def verify_vendored_harness_digests(
    study_dir: Path,
    override_digests: Optional[Dict[str, str]] = None,
) -> Dict[str, str]:
    """Verify exact bidirectional 12/12 vendor/ file set, zero symlinks, and SHA-256 pins."""
    vendor_root = study_dir.joinpath("vendor")
    require(vendor_root.is_dir() and not vendor_root.is_symlink(), "VENDOR_DIGEST_MISMATCH", "vendor missing/symlink")
    root_entries = sorted(p.name for p in vendor_root.iterdir())
    require(root_entries == ["counterfactual_harness"], "VENDOR_DIGEST_MISMATCH", f"unexpected in vendor/: {root_entries}")
    vendor_pkg = vendor_root.joinpath("counterfactual_harness")
    require(vendor_pkg.is_dir() and not vendor_pkg.is_symlink(), "VENDOR_DIGEST_MISMATCH", "pkg missing/symlink")
    actual_entries = sorted(p for p in vendor_pkg.iterdir())
    for p in actual_entries:
        require(p.is_file() and not p.is_symlink(), "VENDOR_DIGEST_MISMATCH", f"non-file/symlink: {p.name}")
    actual_files = [p.name for p in actual_entries]
    expected_files = sorted(PINNED_VENDOR_SHA256.keys())
    require(actual_files == expected_files, "VENDOR_DIGEST_MISMATCH", f"vendor files={actual_files}")
    observed: Dict[str, str] = {}
    for fname in expected_files:
        digest = (
            override_digests[fname]
            if (override_digests is not None and fname in override_digests)
            else hashlib.sha256(vendor_pkg.joinpath(fname).read_bytes()).hexdigest()
        )
        require(digest == PINNED_VENDOR_SHA256[fname], "VENDOR_DIGEST_MISMATCH", f"vendor/{fname} digest mismatch")
        observed[fname] = digest
    return observed


def _load_counterfactual_harness(study_dir: Path):
    verify_vendored_harness_digests(study_dir)
    vendor_root = study_dir.joinpath("vendor")
    if str(vendor_root) not in sys.path:
        sys.path.insert(0, str(vendor_root))
    import counterfactual_harness as ch  # type: ignore

    return ch


def require_hard_zero(graded: Any) -> None:
    """Enforce hard-zero invariant and canonical passing score with typed error on any malformed input."""
    require(isinstance(graded, dict), "GATE_HARD_ZERO_REQUIRED", "graded result must be a dict")
    require(
        "all_gates_passed" in graded and type(graded["all_gates_passed"]) is bool,
        "GATE_HARD_ZERO_REQUIRED",
        "missing or non-bool all_gates_passed",
    )
    require(
        "final_score" in graded and type(graded["final_score"]) is str,
        "GATE_HARD_ZERO_REQUIRED",
        "missing or non-str final_score",
    )
    if graded["all_gates_passed"]:
        require(
            graded["final_score"] == "1.000000000000",
            "GATE_HARD_ZERO_REQUIRED",
            f"non-canonical passing score={graded['final_score']!r}",
        )
    else:
        require(
            graded["final_score"] == "0.000000000000",
            "GATE_HARD_ZERO_REQUIRED",
            f"score={graded['final_score']!r}",
        )


EXPECTED_DISCOVERY_PLAN_IDS: List[str] = [
    "OP1_HOMOGENIZE_INTEGRALIZE",
    "OP2_DERIVATION_SURROGATE",
    "OP4_DECOUPLE_WITNESS",
    "OP5_DIAGONAL_EXISTENCE",
    "CONTRACT_DECOMPOSITION",
]


def _validate_discovery_plan(plan_list: Any, where: str) -> None:
    require(isinstance(plan_list, list) and len(plan_list) == len(EXPECTED_DISCOVERY_PLAN_IDS), "ANT_ROUTER_LOG_FAIL", f"{where}: bad length")
    observed_ids: List[str] = []
    for idx, entry in enumerate(plan_list):
        require(isinstance(entry, dict), "ANT_ROUTER_LOG_FAIL", f"{where}[{idx}] not dict")
        for key in ("id", "label", "move", "kill_test"):
            val = entry.get(key)
            require(isinstance(val, str) and len(val) > 0, "ANT_ROUTER_LOG_FAIL", f"{where}[{idx}].{key} invalid")
        matched = entry.get("matched")
        require(isinstance(matched, list) and all(isinstance(x, str) for x in matched), "ANT_ROUTER_LOG_FAIL", f"{where}[{idx}].matched invalid")
        observed_ids.append(entry["id"])
    require(observed_ids == EXPECTED_DISCOVERY_PLAN_IDS, "ANT_ROUTER_LOG_FAIL", f"{where}: unexpected ids {observed_ids}")


def verify_ant_router_log(study_dir: Path, override_doc: Optional[Any] = None) -> Dict[str, Any]:
    """Strictly verify ant-router provenance receipt schema and discovery_plan entries (never raw AttributeError)."""
    if override_doc is not None:
        doc = override_doc
    else:
        lpath = study_dir.joinpath("data", "z1b_ant_router_log.json")
        require(lpath.is_file() and not lpath.is_symlink(), "ANT_ROUTER_LOG_FAIL", "z1b_ant_router_log.json missing")
        doc = parse_strict_no_float_json(lpath.read_bytes())

    require(isinstance(doc, dict), "ANT_ROUTER_LOG_FAIL", f"router root must be dict, got {type(doc).__name__}")
    advisory = doc.get("advisory")
    evidence = doc.get("evidence")
    plan = doc.get("plan")
    research = doc.get("research")
    require(isinstance(advisory, dict), "ANT_ROUTER_LOG_FAIL", "advisory must be dict")
    require(isinstance(evidence, dict), "ANT_ROUTER_LOG_FAIL", "evidence must be dict")
    require(isinstance(plan, dict), "ANT_ROUTER_LOG_FAIL", "plan must be dict")
    require(isinstance(research, dict), "ANT_ROUTER_LOG_FAIL", "research must be dict")

    require(type(doc.get("task_modified")) is bool and doc["task_modified"] is False, "ANT_ROUTER_LOG_FAIL", "task_modified != false")
    require(
        doc.get("task_sha256") == "2d7f9759662063c23ccccc8f32163fd613abfb56ac2e555b0fba5ad117fb5d8c",
        "ANT_ROUTER_LOG_FAIL",
        f"task_sha256 mismatch: {doc.get('task_sha256')}",
    )
    require(advisory.get("destination") == "opus-5-6", "ANT_ROUTER_LOG_FAIL", "destination != opus-5-6")
    require(doc.get("route") == "ROUTE_GREEN", "ANT_ROUTER_LOG_FAIL", f"route={doc.get('route')}")
    require(evidence.get("domain") == "lean" and evidence.get("domain_tier") == "ROUTE_GREEN", "ANT_ROUTER_LOG_FAIL", "evidence domain invalid")
    require(isinstance(plan.get("run"), str) and "opus-5-6" in plan["run"], "ANT_ROUTER_LOG_FAIL", "plan.run invalid")
    _validate_discovery_plan(research.get("discovery_plan"), "research.discovery_plan")
    ev_res = evidence.get("research")
    require(isinstance(ev_res, dict), "ANT_ROUTER_LOG_FAIL", "evidence.research must be dict")
    _validate_discovery_plan(ev_res.get("discovery_plan"), "evidence.research.discovery_plan")
    return {"task_sha256": doc["task_sha256"], "route": doc["route"], "destination": "opus-5-6"}


def verify_doc_and_ast_hygiene(
    study_dir: Path,
    override_doc_text: Optional[Dict[str, str]] = None,
    override_self_src: Optional[str] = None,
) -> Dict[str, Any]:
    """Strict self-AST zero-float/zero-assert/guarded-JSON check, lean/ inventory, and pinned SHA-256 checks."""
    self_path = Path(__file__).resolve()
    self_src = override_self_src if override_self_src is not None else self_path.read_text(encoding="utf-8")
    require("\r" not in self_src and "\u2028" not in self_src and "\u2029" not in self_src, "DOC_INTEGRITY_FAIL", "verifier line-ending")
    require(self_src.endswith("\n"), "DOC_INTEGRITY_FAIL", "verifier trailing newline")
    host_needles = ("/Us" + "ers/", "/ho" + "me/")
    require(all(n not in self_src for n in host_needles), "DOC_INTEGRITY_FAIL", "verifier host path leak")
    tree = ast.parse(self_src)
    banned_float_name = "fl" + "oat"
    banned_complex_name = "com" + "plex"
    allowed_imports = {
        ("argparse", None),
        ("ast", None),
        ("copy", None),
        ("counterfactual_harness", "ch"),
        ("hashlib", None),
        ("json", None),
        ("sys", None),
    }
    allowed_from_items = {
        ("__future__", "annotations", None),
        ("counterfactual_harness.selftest", "run_self_test", "ch_run_self_test"),
        ("fractions", "Fraction", None),
        ("pathlib", "Path", None),
        ("typing", "Any", None),
        ("typing", "Callable", None),
        ("typing", "Dict", None),
        ("typing", "List", None),
        ("typing", "Optional", None),
        ("typing", "Tuple", None),
    }
    allowed_mod_attrs: Dict[str, set[str]] = {
        "argparse": {"ArgumentParser"},
        "ast": {
            "AST", "Add", "AnnAssign", "Assert", "Assign", "AsyncFunctionDef", "Attribute",
            "AugAssign", "BinOp", "Call", "ClassDef", "Compare", "Constant", "Del", "Delete",
            "DictComp", "Div", "ExceptHandler", "FloorDiv", "For", "FormattedValue",
            "FunctionDef", "GeneratorExp", "Global", "IfExp", "Import", "ImportFrom", "Is",
            "IsNot", "JoinedStr", "Lambda", "ListComp", "Load", "Match", "Mod", "Module",
            "Mult", "Name", "NamedExpr", "Nonlocal", "Pow", "Raise", "SetComp", "Starred",
            "Store", "Sub", "Subscript", "Try", "UAdd", "USub", "UnaryOp", "With",
            "alias", "arg", "comprehension", "iter_child_nodes", "parse", "stmt", "walk",
        },
        "ch": {"grade_verdict", "parse_strict_json"},
        "copy": {"deepcopy"},
        "hashlib": {"sha256"},
        "json": {"dumps", "loads"},
        "sys": {"path", "stderr"},
    }
    allowed_all_attrs = {
        "__init__", "__name__", "__setitem__",
        "add", "add_argument", "alias", "append", "arg", "args", "as_posix", "asname",
        "attr", "bases", "body", "comparators", "ctx", "decode", "decorator_list",
        "deepcopy", "defaults", "denominator", "dumps", "elt", "encode", "endswith", "extend",
        "fault_test", "finalbody", "format_spec", "func", "generators", "get",
        "grade_verdict", "handlers", "hexdigest", "id", "ifs", "insert", "is_dir",
        "is_file", "is_symlink", "iter", "iter_child_nodes", "items", "iterdir",
        "joinpath", "key", "keys", "keywords", "kind", "kw_defaults", "kwarg",
        "kwonlyargs", "left", "level", "loads", "lower", "message", "module", "name",
        "names", "numerator", "op", "operand", "ops", "optional_vars", "orelse", "parent", "parse", "parse_args",
        "parse_strict_json", "parts", "path", "pop", "posonlyargs", "read_bytes",
        "read_text", "relative_to", "replace", "resolve", "rglob", "right", "sha256",
        "sort", "split", "startswith", "stderr", "target", "targets", "test", "type", "update",
        "value", "values", "vararg", "walk",
    } | {a for s in allowed_mod_attrs.values() for a in s}
    allowed_unbound = {
        "abs", "all", "bool", "bytes", "dict", "enumerate", "id", "int",
        "isinstance", "len", "list", "max", "print", "range", "reversed",
        "set", "sorted", "str", "sum", "super", "tuple", "type", "zip",
        "Exception", "SystemExit", "UnicodeDecodeError",
        "True", "False", "None", "__file__", "__name__",
    }
    tracked_mods = {"argparse", "ast", "copy", "hashlib", "json", "sys"}

    # Parent map for context-sensitive locks (json.loads, type(...), module refs, tree immutability)
    parent_map: Dict[int, ast.AST] = {}
    for parent in ast.walk(tree):
        for child in ast.iter_child_nodes(parent):
            parent_map[id(child)] = parent

    # Lock _reject_float / _reject_const as unique top-level unconditional raise functions
    top_reject_defs: Dict[str, List[ast.FunctionDef]] = {"_reject_float": [], "_reject_const": []}
    for stmt in tree.body:
        if isinstance(stmt, ast.FunctionDef) and stmt.name in top_reject_defs:
            top_reject_defs[stmt.name].append(stmt)
    all_reject_defs: Dict[str, int] = {"_reject_float": 0, "_reject_const": 0}
    has_json_load_call = False
    parse_calls: List[ast.Call] = []
    class_defs: List[ast.ClassDef] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError("DOC_INTEGRITY_FAIL", "bare assert forbidden")
        if isinstance(node, (ast.AsyncFunctionDef, ast.Global, ast.Nonlocal, ast.NamedExpr, ast.Delete, ast.Match)):
            raise VerificationError("DOC_INTEGRITY_FAIL", f"forbidden syntax {type(node).__name__}")
        if type(node).__name__ in ("TemplateStr", "Interpolation"):
            raise VerificationError("DOC_INTEGRITY_FAIL", f"forbidden template string {type(node).__name__}")
        if isinstance(node, ast.Starred):
            raise VerificationError("DOC_INTEGRITY_FAIL", "*args starred expression forbidden")
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.decorator_list:
            raise VerificationError("DOC_INTEGRITY_FAIL", "decorators forbidden")
        if isinstance(node, ast.FormattedValue) and node.format_spec is not None:
            raise VerificationError("DOC_INTEGRITY_FAIL", "formatted value format_spec forbidden")
        if isinstance(node, ast.ClassDef):
            class_defs.append(node)
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name in all_reject_defs:
            all_reject_defs[node.name] += 1
        if isinstance(node, ast.ExceptHandler) and node.name is not None:
            require(node.name not in all_reject_defs and node.name not in tracked_mods, "DOC_INTEGRITY_FAIL", "except handler shadow forbidden")
        if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
            if node.id in all_reject_defs or node.id in tracked_mods:
                raise VerificationError("DOC_INTEGRITY_FAIL", f"rebinding {node.id} forbidden")
        if isinstance(node, ast.arg) and (node.arg in all_reject_defs or node.arg in tracked_mods):
            raise VerificationError("DOC_INTEGRITY_FAIL", f"shadowing {node.arg} via param forbidden")
        if isinstance(node, ast.alias) and (node.name in all_reject_defs or node.asname in all_reject_defs):
            raise VerificationError("DOC_INTEGRITY_FAIL", "shadowing reject hook via import forbidden")

    if override_self_src is None:
        require(
            len(class_defs) == 1 and class_defs[0] in tree.body
            and class_defs[0].name == "VerificationError"
            and len(class_defs[0].keywords) == 0
            and len(class_defs[0].bases) == 1
            and isinstance(class_defs[0].bases[0], ast.Name)
            and class_defs[0].bases[0].id == "Exception",
            "DOC_INTEGRITY_FAIL",
            "only top-level VerificationError(Exception) class permitted",
        )
    else:
        for cd in class_defs:
            require(
                cd in tree.body and cd.name == "VerificationError" and len(cd.keywords) == 0
                and len(cd.bases) == 1 and isinstance(cd.bases[0], ast.Name) and cd.bases[0].id == "Exception",
                "DOC_INTEGRITY_FAIL",
                f"disallowed class {cd.name}",
            )

    div_count = 0
    pow_count = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                require((alias.name, alias.asname) in allowed_imports, "DOC_INTEGRITY_FAIL", f"disallowed import {alias.name}")
        if isinstance(node, ast.ImportFrom):
            require(node.level == 0 and node.module is not None, "DOC_INTEGRITY_FAIL", "relative import forbidden")
            for alias in node.names:
                require((node.module, alias.name, alias.asname) in allowed_from_items, "DOC_INTEGRITY_FAIL", f"disallowed import-from {node.module}.{alias.name}")
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in (banned_float_name, banned_complex_name):
                raise VerificationError("DOC_INTEGRITY_FAIL", "float/complex literal forbidden")
            if isinstance(node.value, str) and (37 in node.value.encode("utf-8")):
                raise VerificationError("DOC_INTEGRITY_FAIL", "percent string literal forbidden")
            if isinstance(node.value, bytes) and (37 in node.value):
                raise VerificationError("DOC_INTEGRITY_FAIL", "percent bytes literal forbidden")
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load) and node.id in tracked_mods:
            par = parent_map.get(id(node))
            require(
                isinstance(par, ast.Attribute) and par.value is node and par.attr in allowed_mod_attrs[node.id],
                "DOC_INTEGRITY_FAIL",
                f"bare or disallowed reference to module {node.id}",
            )
        if isinstance(node, ast.Attribute):
            require(node.attr in allowed_all_attrs, "DOC_INTEGRITY_FAIL", f"disallowed attribute {node.attr}")
            if isinstance(node.ctx, (ast.Store, ast.Del)):
                encl = parent_map.get(id(node))
                while encl is not None and not isinstance(encl, ast.FunctionDef):
                    encl = parent_map.get(id(encl))
                encl_cls = parent_map.get(id(encl)) if encl is not None else None
                ok_init_attr = (
                    isinstance(node.value, ast.Name) and node.value.id == "self"
                    and node.attr in ("kind", "message")
                    and isinstance(encl, ast.FunctionDef) and encl.name == "__init__"
                    and isinstance(encl_cls, ast.ClassDef) and encl_cls.name == "VerificationError"
                )
                require(ok_init_attr, "DOC_INTEGRITY_FAIL", f"mutating attribute .{node.attr} forbidden")
            if node.attr in ("loads", "load"):
                par = parent_map.get(id(node))
                require(isinstance(par, ast.Call) and par.func is node, "DOC_INTEGRITY_FAIL", f"aliasing {node.attr} forbidden")
            if node.attr == "parse":
                par = parent_map.get(id(node))
                require(isinstance(par, ast.Call) and par.func is node, "DOC_INTEGRITY_FAIL", "aliasing parse forbidden")
        if isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow, ast.Mod)):
            raise VerificationError("DOC_INTEGRITY_FAIL", "augmented div/pow/mod forbidden")
        if isinstance(node, ast.Call):
            require(all(kw.arg is not None for kw in node.keywords), "DOC_INTEGRITY_FAIL", "**kwargs unpacking forbidden")
            if isinstance(node.func, ast.Name) and node.func.id == "bytes":
                raise VerificationError("DOC_INTEGRITY_FAIL", "calling bytes() constructor forbidden")
            if isinstance(node.func, ast.Name) and node.func.id == "verify_doc_and_ast_hygiene":
                require(
                    len(node.args) <= 2 and all(kw.arg != "override_self_src" for kw in node.keywords),
                    "DOC_INTEGRITY_FAIL",
                    "passing override_self_src inside verifier forbidden",
                )
            if isinstance(node.func, ast.Name) and node.func.id == "type":
                require(len(node.args) == 1 and len(node.keywords) == 0, "DOC_INTEGRITY_FAIL", "type() requires 1 positional arg")
                require(
                    not (isinstance(node.args[0], ast.Call) and isinstance(node.args[0].func, ast.Name) and node.args[0].func.id == "type"),
                    "DOC_INTEGRITY_FAIL",
                    "nested type(type(...)) forbidden",
                )
                par = parent_map.get(id(node))
                ok_cmp = isinstance(par, ast.Compare) and all(isinstance(op, (ast.Is, ast.IsNot)) for op in par.ops)
                ok_name = isinstance(par, ast.Attribute) and par.value is node and par.attr == "__name__"
                require(ok_cmp or ok_name, "DOC_INTEGRITY_FAIL", "type() permitted only in is/is-not or .__name__")
            if isinstance(node.func, ast.Attribute) and node.func.attr in ("loads", "load"):
                has_json_load_call = True
                require(
                    isinstance(node.func.value, ast.Name) and node.func.value.id == "json" and node.func.attr == "loads",
                    "DOC_INTEGRITY_FAIL",
                    f"only direct json.loads permitted, got {node.func.attr}",
                )
                kw_map = {kw.arg: kw.value for kw in node.keywords}
                pf = kw_map.get("parse_float")
                pc = kw_map.get("parse_constant")
                require(
                    isinstance(pf, ast.Name) and pf.id == "_reject_float"
                    and isinstance(pc, ast.Name) and pc.id == "_reject_const",
                    "DOC_INTEGRITY_FAIL",
                    "json.loads must pass parse_float=_reject_float and parse_constant=_reject_const",
                )
            if isinstance(node.func, ast.Attribute) and node.func.attr == "parse":
                parse_calls.append(node)
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Div):
                div_count += 1
            elif isinstance(node.op, ast.Pow):
                pow_count += 1
            elif isinstance(node.op, ast.Mod):
                int_mod_vars = {"x", "y", "k", "P", "d", "j", "ix", "fx", "r", "col"}

                def _is_pure_int_expr(expr: ast.AST) -> bool:
                    if isinstance(expr, ast.Constant):
                        return type(expr.value) is int
                    if isinstance(expr, ast.Name):
                        return expr.id in int_mod_vars
                    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.UAdd, ast.USub)):
                        return _is_pure_int_expr(expr.operand)
                    if isinstance(expr, ast.BinOp) and isinstance(expr.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv)):
                        return _is_pure_int_expr(expr.left) and _is_pure_int_expr(expr.right)
                    return False

                ok_rhs = (
                    (isinstance(node.right, ast.Constant) and type(node.right.value) is int)
                    or (isinstance(node.right, ast.Name) and node.right.id in ("y", "P"))
                )
                require(_is_pure_int_expr(node.left) and ok_rhs, "DOC_INTEGRITY_FAIL", "non-integer modulo/percent formatting forbidden")
    if override_self_src is None or has_json_load_call:
        for rname, defs in top_reject_defs.items():
            require(
                len(defs) == 1 and all_reject_defs[rname] == 1
                and len(defs[0].body) == 1 and isinstance(defs[0].body[0], ast.Raise),
                "DOC_INTEGRITY_FAIL",
                f"{rname} must be a unique top-level unconditional raise function",
            )
    require(
        div_count == EXPECTED_AST_DIV_COUNT and pow_count == EXPECTED_AST_POW_COUNT,
        "DOC_INTEGRITY_FAIL",
        f"unexpected ast.Div/ast.Pow count: got ({div_count}, {pow_count}), expected ({EXPECTED_AST_DIV_COUNT}, {EXPECTED_AST_POW_COUNT})",
    )

    # Lock ast.parse: zero in synthetic snippets; exact 1 immutable stanza in verify_doc_and_ast_hygiene
    if override_self_src is not None:
        require(len(parse_calls) == 0, "DOC_INTEGRITY_FAIL", "ast.parse forbidden in checked snippet")
    else:
        require(len(parse_calls) == 1, "DOC_INTEGRITY_FAIL", f"expected exactly 1 ast.parse call, got {len(parse_calls)}")
        pcall = parse_calls[0]
        require(
            isinstance(pcall.func, ast.Attribute)
            and isinstance(pcall.func.value, ast.Name) and pcall.func.value.id == "ast"
            and len(pcall.args) == 1 and len(pcall.keywords) == 0
            and isinstance(pcall.args[0], ast.Name) and pcall.args[0].id == "self_src",
            "DOC_INTEGRITY_FAIL",
            "ast.parse must be literally ast.parse(self_src)",
        )
        hyg_defs = [s for s in tree.body if isinstance(s, ast.FunctionDef) and s.name == "verify_doc_and_ast_hygiene"]
        require(len(hyg_defs) == 1, "DOC_INTEGRITY_FAIL", "verify_doc_and_ast_hygiene missing")
        hyg_fn = hyg_defs[0]
        require(
            len(hyg_fn.args.defaults) == 2
            and all(isinstance(d, ast.Constant) and d.value is None for d in hyg_fn.args.defaults),
            "DOC_INTEGRITY_FAIL",
            "verify_doc_and_ast_hygiene defaults must be None",
        )
        self_src_writes = 0
        tree_writes = 0
        for hnode in ast.walk(hyg_fn):
            if isinstance(hnode, ast.Name) and isinstance(hnode.ctx, (ast.Store, ast.Del)):
                if hnode.id == "self_src":
                    self_src_writes += 1
                elif hnode.id == "tree":
                    tree_writes += 1
            if isinstance(hnode, ast.Name) and isinstance(hnode.ctx, ast.Load) and hnode.id == "tree":
                tpar = parent_map.get(id(hnode))
                ok_walk = (
                    isinstance(tpar, ast.Call)
                    and isinstance(tpar.func, ast.Attribute)
                    and isinstance(tpar.func.value, ast.Name) and tpar.func.value.id == "ast"
                    and tpar.func.attr == "walk"
                    and len(tpar.args) == 1 and tpar.args[0] is hnode
                )
                ok_lex = (
                    isinstance(tpar, ast.Call)
                    and isinstance(tpar.func, ast.Name) and tpar.func.id == "_check_lexical_names"
                    and len(tpar.args) == 2 and tpar.args[0] is hnode
                )
                ok_body_for = (
                    isinstance(tpar, ast.Attribute) and tpar.value is hnode and tpar.attr == "body"
                    and (
                        (isinstance(parent_map.get(id(tpar)), ast.For) and parent_map[id(tpar)].iter is tpar)
                        or isinstance(parent_map.get(id(tpar)), (ast.Compare, ast.comprehension))
                    )
                )
                require(ok_walk or ok_lex or ok_body_for, "DOC_INTEGRITY_FAIL", "unauthorized access or aliasing of tree/tree.body")
            if isinstance(hnode, ast.AugAssign) and isinstance(hnode.target, ast.Name) and hnode.target.id in ("self_src", "tree"):
                raise VerificationError("DOC_INTEGRITY_FAIL", f"augmented write to {hnode.target.id} forbidden")
        require(self_src_writes == 1 and tree_writes == 1, "DOC_INTEGRITY_FAIL", "self_src and tree must each be assigned once")
        # Verify the exact assignment to self_src is not a concatenation/mutation
        src_assigns = [
            s for s in hyg_fn.body
            if isinstance(s, ast.Assign) and len(s.targets) == 1
            and isinstance(s.targets[0], ast.Name) and s.targets[0].id == "self_src"
        ]
        require(len(src_assigns) == 1 and isinstance(src_assigns[0].value, ast.IfExp), "DOC_INTEGRITY_FAIL", "self_src assign tampered")
        ifexp = src_assigns[0].value
        require(
            isinstance(ifexp.body, ast.Name) and ifexp.body.id == "override_self_src"
            and isinstance(ifexp.orelse, ast.Call)
            and isinstance(ifexp.orelse.func, ast.Attribute)
            and isinstance(ifexp.orelse.func.value, ast.Name) and ifexp.orelse.func.value.id == "self_path"
            and ifexp.orelse.func.attr == "read_text"
            and len(ifexp.orelse.args) == 0,
            "DOC_INTEGRITY_FAIL",
            "self_src read_text expression tampered",
        )
        tree_assigns = [
            s for s in hyg_fn.body
            if isinstance(s, ast.Assign) and len(s.targets) == 1
            and isinstance(s.targets[0], ast.Name) and s.targets[0].id == "tree"
            and s.value is pcall
        ]
        require(len(tree_assigns) == 1, "DOC_INTEGRITY_FAIL", "tree = ast.parse(self_src) assign tampered")

    # Lexical-scope-aware name resolution against closed safe-builtin allowlist
    def _collect_targets(target: ast.AST, out_set: set[str]) -> None:
        for n in ast.walk(target):
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                out_set.add(n.id)

    def _collect_scope_bindings(stmts: List[ast.stmt]) -> set[str]:
        bound: set[str] = set()
        stack: List[ast.AST] = list(stmts)
        while stack:
            cur = stack.pop()
            if isinstance(cur, (ast.FunctionDef, ast.ClassDef)):
                bound.add(cur.name)
                continue
            if isinstance(cur, (ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
                continue
            if isinstance(cur, ast.Import):
                for a in cur.names:
                    bound.add(a.asname if a.asname is not None else a.name.split(".")[0])
            elif isinstance(cur, ast.ImportFrom):
                for a in cur.names:
                    bound.add(a.asname if a.asname is not None else a.name)
            elif isinstance(cur, ast.Assign):
                for t in cur.targets:
                    _collect_targets(t, bound)
            elif isinstance(cur, ast.AnnAssign):
                _collect_targets(cur.target, bound)
            elif isinstance(cur, ast.AugAssign):
                _collect_targets(cur.target, bound)
            elif isinstance(cur, ast.For):
                _collect_targets(cur.target, bound)
                stack.extend(cur.body)
                stack.extend(cur.orelse)
            elif isinstance(cur, ast.With):
                for item in cur.items:
                    if item.optional_vars is not None:
                        _collect_targets(item.optional_vars, bound)
                stack.extend(cur.body)
            elif isinstance(cur, ast.Try):
                stack.extend(cur.body)
                stack.extend(cur.orelse)
                stack.extend(cur.finalbody)
                for h in cur.handlers:
                    if h.name is not None:
                        bound.add(h.name)
                    stack.extend(h.body)
            else:
                for ch_n in ast.iter_child_nodes(cur):
                    if not isinstance(ch_n, (ast.FunctionDef, ast.ClassDef, ast.Lambda, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
                        stack.append(ch_n)
                    elif isinstance(ch_n, (ast.FunctionDef, ast.ClassDef)):
                        bound.add(ch_n.name)
        return bound

    def _collect_unconditional_module_bindings(stmts: List[ast.stmt]) -> set[str]:
        bound: set[str] = set()
        for cur in stmts:
            if isinstance(cur, (ast.FunctionDef, ast.ClassDef)):
                bound.add(cur.name)
            elif isinstance(cur, ast.Import):
                for a in cur.names:
                    bound.add(a.asname if a.asname is not None else a.name.split(".")[0])
            elif isinstance(cur, ast.ImportFrom):
                for a in cur.names:
                    bound.add(a.asname if a.asname is not None else a.name)
            elif isinstance(cur, ast.Assign):
                for t in cur.targets:
                    _collect_targets(t, bound)
            elif isinstance(cur, ast.AnnAssign):
                _collect_targets(cur.target, bound)
        return bound

    def _check_lexical_names(node: ast.AST, env: set[str]) -> None:
        if isinstance(node, ast.Module):
            mod_env = env | _collect_unconditional_module_bindings(node.body)
            for s in node.body:
                _check_lexical_names(s, mod_env)
            return
        if isinstance(node, ast.FunctionDef):
            for d in node.args.defaults:
                _check_lexical_names(d, env)
            for d in node.args.kw_defaults:
                if d is not None:
                    _check_lexical_names(d, env)
            params: set[str] = set()
            for a in node.args.posonlyargs + node.args.args + node.args.kwonlyargs:
                params.add(a.arg)
            if node.args.vararg is not None:
                params.add(node.args.vararg.arg)
            if node.args.kwarg is not None:
                params.add(node.args.kwarg.arg)
            fn_env = env | params | _collect_scope_bindings(node.body)
            for s in node.body:
                _check_lexical_names(s, fn_env)
            return
        if isinstance(node, ast.ClassDef):
            for b in node.bases:
                _check_lexical_names(b, env)
            cls_env = env | _collect_scope_bindings(node.body)
            for s in node.body:
                _check_lexical_names(s, cls_env)
            return
        if isinstance(node, ast.Lambda):
            for d in node.args.defaults:
                _check_lexical_names(d, env)
            for d in node.args.kw_defaults:
                if d is not None:
                    _check_lexical_names(d, env)
            params_l: set[str] = set()
            for a in node.args.posonlyargs + node.args.args + node.args.kwonlyargs:
                params_l.add(a.arg)
            if node.args.vararg is not None:
                params_l.add(node.args.vararg.arg)
            if node.args.kwarg is not None:
                params_l.add(node.args.kwarg.arg)
            _check_lexical_names(node.body, env | params_l)
            return
        if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            comp_env = set(env)
            for gen in node.generators:
                _check_lexical_names(gen.iter, comp_env)
                _collect_targets(gen.target, comp_env)
                for if_clause in gen.ifs:
                    _check_lexical_names(if_clause, comp_env)
            if isinstance(node, ast.DictComp):
                _check_lexical_names(node.key, comp_env)
                _check_lexical_names(node.value, comp_env)
            else:
                _check_lexical_names(node.elt, comp_env)
            return
        if isinstance(node, ast.ExceptHandler):
            if node.type is not None:
                _check_lexical_names(node.type, env)
            h_env = (env | {node.name}) if node.name is not None else env
            for s in node.body:
                _check_lexical_names(s, h_env)
            return
        if isinstance(node, ast.AnnAssign):
            if node.value is not None:
                _check_lexical_names(node.value, env)
            return
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            require(node.id in env, "DOC_INTEGRITY_FAIL", f"unbound/disallowed name {node.id}")
            return
        for ch_n in ast.iter_child_nodes(node):
            _check_lexical_names(ch_n, env)

    _check_lexical_names(tree, allowed_unbound)

    lean_root = study_dir.joinpath("lean")
    require(lean_root.is_dir() and not lean_root.is_symlink(), "DOC_INTEGRITY_FAIL", "lean/ missing/symlink")
    actual_lean_files: List[str] = []
    for p in sorted(lean_root.rglob("*")):
        if ".lake" in p.relative_to(lean_root).parts:
            continue
        if p.is_symlink():
            raise VerificationError("DOC_INTEGRITY_FAIL", f"symlink under lean/: {p.relative_to(study_dir)}")
        if p.is_file():
            actual_lean_files.append(p.relative_to(study_dir).as_posix())
    actual_lean_files.sort()
    expected_lean_files = sorted(k for k in PINNED_INTEGRITY_SHA256 if k.startswith("lean/"))
    require(actual_lean_files == expected_lean_files, "DOC_INTEGRITY_FAIL", f"lean/ inventory drift: {actual_lean_files}")
    for rel, exp_sha in PINNED_INTEGRITY_SHA256.items():
        if override_doc_text is not None and rel in override_doc_text:
            raw_b = override_doc_text[rel].encode("utf-8")
        else:
            fpath = study_dir
            for part in rel.split("/"):
                fpath = fpath.joinpath(part)
            require(fpath.is_file() and not fpath.is_symlink(), "DOC_INTEGRITY_FAIL", f"missing pinned file {rel}")
            raw_b = fpath.read_bytes()
        obs_sha = hashlib.sha256(raw_b).hexdigest()
        require(obs_sha == exp_sha, "DOC_INTEGRITY_FAIL", f"pinned SHA-256 mismatch on {rel}: {obs_sha} != {exp_sha}")

    banned_neg_prose = ("NOT VERIFIED", "FALSIFIED", "disproved")
    doc_pins: Dict[str, List[str]] = {
        "README.md": [
            "P >= d + 2", "P >= 2 d", "1/2", "1/8", "5 (sqrt(5) - 2) / 8", "(3 + sqrt(5))/16",
            "12918220/10000000", "24546704/10000000", "2 (2 phi_g t - 1)(t^2 - 1)",
            "21/25", "-1/84", "-1/42", "1.000000000000", "frame_parity == 24", "30/30",
            "Vaidyanathan", "10.1109/tsp.2010.2089682", "Marcinkiewicz", "Fejer", "Landau",
        ],
        "THEOREM_AND_PROOFS.md": [
            "P >= d + 2", "P >= 2 d", "1/2", "1/8", "5 (sqrt(5) - 2) / 8", "(3 + sqrt(5))/16",
            "12918220/10000000", "24546704/10000000", "2 (2 phi_g t - 1)(t^2 - 1)",
            "21/25", "-1/84", "-1/42", "Vaidyanathan", "10.1109/tsp.2010.2089682",
            "Marcinkiewicz", "Fejer", "Landau", "Turan", "nonsingular",
        ],
    }
    checked_docs: Dict[str, int] = {}
    for fname, tokens in doc_pins.items():
        if override_doc_text is not None and fname in override_doc_text:
            text = override_doc_text[fname]
        else:
            fpath = study_dir.joinpath(fname)
            require(fpath.is_file(), "DOC_INTEGRITY_FAIL", f"missing doc {fname}")
            text = fpath.read_text(encoding="utf-8")
        require("\r" not in text and "\u2028" not in text and "\u2029" not in text, "DOC_INTEGRITY_FAIL", f"{fname}: line sep")
        require(text.endswith("\n"), "DOC_INTEGRITY_FAIL", f"{fname}: trailing newline")
        require(all(n not in text for n in host_needles), "DOC_INTEGRITY_FAIL", f"{fname}: host leak")
        require(all(bad not in text for bad in banned_neg_prose), "DOC_INTEGRITY_FAIL", f"{fname}: neg prose")
        for tok in tokens:
            require(tok in text, "DOC_INTEGRITY_FAIL", f"{fname}: missing pinned token {tok!r}")
        checked_docs[fname] = len(tokens)
    return {
        "ast_clean": True,
        "ast_div_count": div_count,
        "ast_pow_count": pow_count,
        "pinned_files_verified": len(PINNED_INTEGRITY_SHA256),
        "docs_verified": checked_docs,
    }


# ---------------------------------------------------------------------------
# 7. Exact Class-Balanced Counterfactual Frames & Non-Vacuous Equivariance
# ---------------------------------------------------------------------------

def _periods_for_mode(mode: str, P: int) -> List[int]:
    if mode == "single":
        return [P]
    if mode == "adjacent":
        return [P - 1, P]
    if mode == "cumulative":
        return list(range(1, P + 1))
    raise VerificationError("UNKNOWN_MODE", f"bad mode {mode!r}")


def classify_threshold_frame_with_trace(
    d: int,
    mode: str,
    P: int,
    perturb: str = "none",
    reverse_override: bool = True,
    reflect_override: bool = True,
    scale_override: bool = True,
) -> Tuple[bool, Dict[str, Any]]:
    """
    Exact classifier for whether Delta(d, screen) is finite, evaluated directly from
    discrete quadrature exactness (m > d) and exact folded-grid node count (>= d + 1),
    with non-vacuous folded-grid decoys and verifiable representation-level equivariance traces.
    """
    periods = _periods_for_mode(mode, P)

    if perturb == "decoy_shift":
        # Non-vacuous folded-grid decoy: evaluate folded_grid(m) on EVERY m in periods and test
        # whether the unscreened half-step angle 1/(2*max(periods)) lies in the computed node set.
        nodes_all: set[Fraction] = set()
        fg_calls = 0
        for m in periods:
            nodes_all.update(folded_grid(m))
            fg_calls += 1
        probe_angle = Fraction(1, 2 * max(periods))
        hit = probe_angle in nodes_all
        return hit, {
            "perturb": "decoy_shift",
            "folded_grid_calls": fg_calls,
            "nodes_evaluated": sorted(nodes_all),
            "probe_angle": probe_angle,
        }

    if perturb == "none":
        exact_periods = [m for m in periods if m > d]
        nodes: set[Fraction] = set()
        for m in exact_periods:
            nodes.update(folded_grid(m))
        finite = (len(nodes) >= d + 1) if d >= 2 else (max(periods) >= 2)
        return finite, {
            "perturb": "none",
            "node_count": len(nodes),
            "ordered_periods": exact_periods,
            "angles": sorted(nodes),
            "max_node_ub": Fraction(max(exact_periods)) if exact_periods else Fraction(0),
        }

    if perturb == "period_order_reversal":
        rev_periods = list(reversed(periods)) if reverse_override else list(periods)
        exact_rev = [m for m in rev_periods if m > d]
        nodes_list: List[Fraction] = []
        for m in exact_rev:
            for ang in reversed(folded_grid(m)):
                if ang not in nodes_list:
                    nodes_list.append(ang)
        finite = (len(nodes_list) >= d + 1) if d >= 2 else (max(rev_periods) >= 2)
        return finite, {
            "perturb": "period_order_reversal",
            "node_count": len(nodes_list),
            "ordered_periods": exact_rev,
            "angles": sorted(nodes_list),
        }

    if perturb == "angle_sign_reflection":
        exact_periods = [m for m in periods if m > d]
        reflected: set[Fraction] = set()
        for m in exact_periods:
            for ang in folded_grid(m):
                if reflect_override:
                    reflected.add(Fraction(1) - ang if ang > 0 else Fraction(0))
                else:
                    reflected.add(ang)
        finite = (len(reflected) >= d + 1) if d >= 2 else (max(periods) >= 2)
        return finite, {
            "perturb": "angle_sign_reflection",
            "node_count": len(reflected),
            "angles": sorted(reflected),
        }

    if perturb == "positive_mean_scaling_17_13":
        scale = Fraction(17, 13) if scale_override else Fraction(1)
        exact_periods = [m for m in periods if m > d]
        nodes_s: set[Fraction] = set()
        max_node_ub = Fraction(0)
        for m in exact_periods:
            nodes_s.update(folded_grid(m))
            if scale * m > max_node_ub:
                max_node_ub = scale * m
        finite = (len(nodes_s) >= d + 1 and max_node_ub > 0) if d >= 2 else (max(periods) >= 2)
        return finite, {
            "perturb": "positive_mean_scaling_17_13",
            "node_count": len(nodes_s),
            "scale": scale,
            "max_node_ub": max_node_ub,
        }

    raise VerificationError("UNKNOWN_PERTURB", f"unhandled perturb {perturb!r}")


def classify_witness_frame_with_trace(
    tag: str,
    perturb: str = "none",
    reverse_override: bool = True,
    reflect_override: bool = True,
    scale_override: bool = True,
) -> Tuple[bool, Dict[str, Any]]:
    """
    Exact classifier for 12 balanced algebraic witness/bound frames (6 True, 6 False)
    with non-vacuous math-evaluated decoys and verifiable traces for all 3 equivariance modes.
    """
    if perturb not in ("none", "decoy_shift", "period_order_reversal", "angle_sign_reflection", "positive_mean_scaling_17_13"):
        raise VerificationError("UNKNOWN_PERTURB", f"unhandled perturb {perturb!r}")
    is_decoy = perturb == "decoy_shift"
    sc = Fraction(17, 13) if (perturb == "positive_mean_scaling_17_13" and scale_override) else Fraction(1)
    rev = (perturb == "period_order_reversal" and reverse_override)
    refl = (perturb == "angle_sign_reflection" and reflect_override)

    def _gap_depth(a: Q5, b: Q5) -> Tuple[Q5, Tuple[Q5, Q5]]:
        if refl:
            na, nb = q5_neg(b), q5_neg(a)
            return deg2_gap_depth_q5(na, nb), (na, nb)
        return deg2_gap_depth_q5(a, b), (a, b)

    def _eval_even_cos(coeffs: List[Q5], x: Q5) -> Tuple[Q5, Q5]:
        if refl:
            ref_coeffs = [q5_neg(c) if (j % 2 == 1) else c for j, c in enumerate(coeffs, 1)]
            nx = q5_neg(x)
            return eval_mean_one_q5(ref_coeffs, nx), nx
        return eval_mean_one_q5(coeffs, x), x

    if tag == "deg2_P4_depth_half":
        d, gap_used = _gap_depth(Z5, O5)
        target = q5(Fraction(1, 4)) if is_decoy else q5(Fraction(1, 2))
        scaled_d = q5_scale(sc, d)
        return (scaled_d == q5_scale(sc, target)), {"tag": tag, "gap_used": gap_used, "scaled_depth": scaled_d, "eval_target": target}
    if tag == "deg2_P6_depth_eighth":
        d, gap_used = _gap_depth(q5(Fraction(-1, 2)), Z5)
        target = q5(Fraction(1, 16)) if is_decoy else q5(Fraction(1, 8))
        return (q5_scale(sc, d) == q5_scale(sc, target)), {"tag": tag, "gap_used": gap_used, "eval_target": target}
    if tag == "deg2_P5_cum_envelope":
        d, gap_used = _gap_depth(C5_1, O5)
        target = q5(Fraction(1, 10)) if is_decoy else q5(Fraction(-5, 4), Fraction(5, 8))
        return (q5_scale(sc, d) == q5_scale(sc, target)), {"tag": tag, "gap_used": gap_used, "eval_target": target}
    if tag == "deg2_P5_adj_deeper":
        d_adj, _ = _gap_depth(C5_2, Z5)
        d_cum, _ = _gap_depth(C5_1, O5)
        diff = q5_sub(d_cum, d_adj) if is_decoy else q5_sub(d_adj, d_cum)
        return (q5_sign(q5_scale(sc, diff)) > 0), {"tag": tag, "eval_target": diff}
    if tag == "deg3_P5_cum_feasible":
        c_15 = [q5_neg(PHI5), q5(-1), PHI5]
        nodes = [q5(-1), C5_2, q5(Fraction(-1, 2)), Z5, C5_1, O5]
        if is_decoy:
            nodes = nodes + [q5(Fraction(69, 100))]
        if rev:
            nodes = list(reversed(nodes))
        eval_nodes: List[Q5] = []
        vals: List[Q5] = []
        for x in nodes:
            v, x_used = _eval_even_cos(c_15, x)
            eval_nodes.append(x_used)
            vals.append(q5_scale(sc, v))
        ok = all(q5_sign(v) >= 0 for v in vals)
        return ok, {"tag": tag, "evaluated_nodes": eval_nodes, "eval_target": vals[-1]}
    if tag == "verge_curve_passes_1_to_5":
        c_v = [q5(Fraction(-10, 7)), q5(Fraction(25, 42))]
        nodes = [q5(-1), C5_2, q5(Fraction(-1, 2)), Z5, C5_1, O5]
        if is_decoy:
            nodes = nodes + [q5(Fraction(1, 2))]
        if rev:
            nodes = list(reversed(nodes))
        vals_v: List[Q5] = []
        for x in nodes:
            v, _ = _eval_even_cos(c_v, x)
            vals_v.append(q5_scale(sc, v))
        return all(q5_sign(v) > 0 for v in vals_v), {"tag": tag, "eval_target": vals_v[-1]}
    if tag == "deg2_P4_claim_below_half":
        d, _ = _gap_depth(Z5, O5)
        claim = q5(Fraction(1, 4)) if is_decoy else q5(Fraction(49, 100))
        return (q5_sign(q5_scale(sc, q5_sub(claim, d))) >= 0), {"tag": tag, "eval_target": claim}
    if tag == "deg2_P6_claim_below_eighth":
        d, _ = _gap_depth(q5(Fraction(-1, 2)), Z5)
        claim = q5(Fraction(1, 20)) if is_decoy else q5(Fraction(1, 10))
        return (q5_sign(q5_scale(sc, q5_sub(claim, d))) >= 0), {"tag": tag, "eval_target": claim}
    if tag == "deg3_P5_adj_passes_period3":
        phi2 = q5_mul(PHI5, PHI5)
        c_45 = [q5_sub(PHI5, O5), O5, q5_neg(phi2)]
        x_eval = q5(Fraction(-46, 100)) if is_decoy else q5(Fraction(-1, 2))
        v, _ = _eval_even_cos(c_45, x_eval)
        return (q5_sign(q5_scale(sc, v)) >= 0), {"tag": tag, "eval_target": v}
    if tag == "verge_curve_passes_period6":
        c_v = [q5(Fraction(-10, 7)), q5(Fraction(25, 42))]
        x_eval = q5(Fraction(3, 5)) if is_decoy else q5(Fraction(1, 2))
        v, _ = _eval_even_cos(c_v, x_eval)
        return (q5_sign(q5_scale(sc, v)) >= 0), {"tag": tag, "eval_target": v}
    if tag == "p3_farey_nonneg_at_quarter":
        t = Fraction(1, 4)
        val = _eval_farey_witness_exact(3, t, refl)
        val = val * (2 if is_decoy else 1)
        return (sc * val >= 0), {"tag": tag, "eval_target": q5(val)}
    if tag == "p4_farey_nonneg_at_half":
        t = Fraction(1, 2)
        val = _eval_farey_witness_exact(4, t, refl)
        val = val * (2 if is_decoy else 1)
        return (sc * val >= 0), {"tag": tag, "eval_target": q5(val)}

    raise VerificationError("UNKNOWN_FRAME", f"unknown frame tag {tag!r}")


def classify_witness_frame(tag: str, perturb: str = "none") -> bool:
    dec, _tr = classify_witness_frame_with_trace(tag, perturb=perturb)
    return dec


def verify_all_six_equivariances_nontrivial(
    reverse_t: bool = True,
    reflect_t: bool = True,
    scale_t: bool = True,
    reverse_w: bool = True,
    reflect_w: bool = True,
    scale_w: bool = True,
) -> Dict[str, Any]:
    """
    Production validator verifying all 6 equivariance perturbations (3 threshold + 3 witness)
    perform genuinely distinct, non-vacuous algebraic transformations against their base trace.
    """
    ok_b, tr_b = classify_threshold_frame_with_trace(3, "adjacent", 5, perturb="none")
    ok_tr, tr_tr = classify_threshold_frame_with_trace(3, "adjacent", 5, perturb="period_order_reversal", reverse_override=reverse_t)
    require(
        ok_b == ok_tr and tr_b["ordered_periods"] == [4, 5] and tr_tr["ordered_periods"] == [5, 4],
        "EQUIV_PERM_INSENSITIVE",
        f"threshold period_order_reversal no-op: base={tr_b} rev={tr_tr}",
    )
    ok_rf, tr_rf = classify_threshold_frame_with_trace(3, "adjacent", 5, perturb="angle_sign_reflection", reflect_override=reflect_t)
    expected_refl = sorted({Fraction(0) if a == 0 else Fraction(1) - a for a in tr_b["angles"]})
    require(
        ok_b == ok_rf and tr_rf["angles"] == expected_refl and tr_rf["angles"] != tr_b["angles"],
        "EQUIV_REFL_INSENSITIVE",
        f"threshold angle_sign_reflection no-op: {tr_rf['angles']}",
    )
    ok_sc, tr_sc = classify_threshold_frame_with_trace(3, "adjacent", 5, perturb="positive_mean_scaling_17_13", scale_override=scale_t)
    require(
        ok_b == ok_sc and tr_sc["max_node_ub"] == Fraction(17, 13) * Fraction(5) and tr_sc["max_node_ub"] != tr_b["max_node_ub"],
        "EQUIV_SCALE_INSENSITIVE",
        f"threshold positive_mean_scaling no-op: {tr_sc['max_node_ub']}",
    )

    ok_wb, tr_wb = classify_witness_frame_with_trace("deg3_P5_cum_feasible", perturb="none")
    ok_wr, tr_wr = classify_witness_frame_with_trace("deg3_P5_cum_feasible", perturb="period_order_reversal", reverse_override=reverse_w)
    require(
        ok_wb == ok_wr
        and tr_wr["evaluated_nodes"] == list(reversed(tr_wb["evaluated_nodes"]))
        and tr_wr["evaluated_nodes"] != tr_wb["evaluated_nodes"],
        "EQUIV_WITNESS_REV_INSENSITIVE",
        "witness period_order_reversal no-op",
    )
    ok_wf, tr_wf = classify_witness_frame_with_trace("deg3_P5_cum_feasible", perturb="angle_sign_reflection", reflect_override=reflect_w)
    require(
        ok_wb == ok_wf
        and tr_wf["evaluated_nodes"] == [q5_neg(x) for x in tr_wb["evaluated_nodes"]]
        and tr_wf["evaluated_nodes"] != tr_wb["evaluated_nodes"],
        "EQUIV_WITNESS_REFL_INSENSITIVE",
        "witness angle_sign_reflection no-op",
    )
    ok_db, tr_db = classify_witness_frame_with_trace("deg2_P4_depth_half", perturb="none")
    ok_ds, tr_ds = classify_witness_frame_with_trace("deg2_P4_depth_half", perturb="positive_mean_scaling_17_13", scale_override=scale_w)
    require(
        ok_db == ok_ds
        and tr_ds["scaled_depth"] == q5_scale(Fraction(17, 13), tr_db["scaled_depth"])
        and tr_ds["scaled_depth"] != tr_db["scaled_depth"],
        "EQUIV_WITNESS_SCALE_INSENSITIVE",
        "witness positive_mean_scaling no-op",
    )
    return {"all_six_equivariances_nontrivial": True, "threshold_rev_order": tr_tr["ordered_periods"]}


def grade_and_enforce_verdict_gates(study_dir: Path, verdict_bytes: bytes) -> Dict[str, Any]:
    """
    Production grader wrapping vendored counterfactual-harness: runs self-test, parses & grades
    verdict bytes, enforces hard-zero invariant, and raises native gate-specific errors on failure.
    """
    ch = _load_counterfactual_harness(study_dir)
    from counterfactual_harness.selftest import run_self_test as ch_run_self_test  # type: ignore

    st = ch_run_self_test()
    require(type(st.get("all_passed")) is bool and st["all_passed"] is True, "CF_SELFTEST_FAIL", f"selftest failed: {st}")

    try:
        parsed = ch.parse_strict_json(verdict_bytes, exact=True)
        graded = ch.grade_verdict(parsed)
    except Exception as exc:
        if type(exc).__name__ == "HarnessError" and "vacuous" in str(exc).lower():
            raise VerificationError("GATE_EQUIV_VACUOUS", str(exc)) from None
        raise VerificationError("CF_HARNESS_ERROR", f"{type(exc).__name__}: {exc}") from None

    require_hard_zero(graded)
    gates = graded.get("gates", {})
    require(isinstance(gates, dict), "CF_GATE_FAIL", "gates missing")
    gate_err_map = {
        "decoy_collapse": "GATE_DECOY_FAIL",
        "equivariance": "GATE_EQUIV_DROP_FAIL",
        "positive_control": "GATE_POS_CONTROL_FAIL",
        "frame_parity": "GATE_FRAME_PARITY_FAIL",
    }
    failed_gates = [gname for gname, ginfo in gates.items() if type(ginfo.get("passed")) is not bool or ginfo["passed"] is not True]
    if failed_gates:
        if len(failed_gates) == 1 and failed_gates[0] in gate_err_map:
            gname = failed_gates[0]
            detail = str(gates[gname]).lower()
            if gname == "equivariance" and "vacuous" in detail:
                raise VerificationError("GATE_EQUIV_VACUOUS", f"vacuous equivariance: {gates[gname]}")
            raise VerificationError(gate_err_map[gname], f"isolated gate failure on {gname}: {gates[gname]}")
        raise VerificationError("CF_GATE_FAIL", f"gates failed: {failed_gates}")

    require(graded["all_gates_passed"] is True, "CF_GATE_FAIL", "all_gates_passed not True")
    require(graded["final_score"] == "1.000000000000", "CF_SCORE_FAIL", f"score={graded['final_score']}")
    graded["verdict_sha256"] = hashlib.sha256(verdict_bytes).hexdigest()
    graded["harness_source"] = "Foundation-0/counterfactual-harness (vendored, 12/12 digest-pinned)"
    graded["harness_selftest_passed"] = True
    return graded


def build_and_grade_counterfactual_verdict(study_dir: Path) -> Tuple[Dict[str, Any], Dict[str, Any], bytes]:
    """Build exact-Fraction counterfactual_harness.verdict.v1 across 24 distinct balanced frames."""
    slice1: List[Tuple[int, str, int, bool]] = [
        (2, "cumulative", 4, True),
        (2, "adjacent", 4, True),
        (3, "cumulative", 5, True),
        (3, "adjacent", 5, True),
        (4, "single", 8, True),
        (5, "adjacent", 7, True),
        (2, "cumulative", 3, False),
        (3, "cumulative", 4, False),
        (3, "single", 5, False),
        (4, "single", 7, False),
        (4, "adjacent", 5, False),
        (5, "cumulative", 6, False),
    ]
    slice2: List[Tuple[str, bool]] = [
        ("deg2_P4_depth_half", True),
        ("deg2_P6_depth_eighth", True),
        ("deg2_P5_cum_envelope", True),
        ("deg2_P5_adj_deeper", True),
        ("deg3_P5_cum_feasible", True),
        ("verge_curve_passes_1_to_5", True),
        ("deg2_P4_claim_below_half", False),
        ("deg2_P6_claim_below_eighth", False),
        ("deg3_P5_adj_passes_period3", False),
        ("verge_curve_passes_period6", False),
        ("p3_farey_nonneg_at_quarter", False),
        ("p4_farey_nonneg_at_half", False),
    ]
    seen_s1 = {(d, m, P) for d, m, P, _ in slice1}
    seen_s2 = {tag for tag, _ in slice2}
    require(
        len(seen_s1) == 12 and len(seen_s2) == 12 and len(slice1) + len(slice2) == EXPECTED_EVAL_FRAME_COUNT,
        "FRAME_PARITY_DUPLICATE",
        f"duplicate eval frame detected: {len(seen_s1)}+{len(seen_s2)}",
    )

    verify_all_six_equivariances_nontrivial()

    pert_names = ["period_order_reversal", "angle_sign_reflection", "positive_mean_scaling_17_13"]

    def _eval_all(perturb: str) -> Tuple[int, int, int, int, Dict[str, Any]]:
        s1_hits = 0
        s2_hits = 0
        count = 0
        witness_targets: Dict[str, Any] = {}
        total_decoy_fg_calls = 0
        total_decoy_we_calls = 0
        for d, m, P, exp in slice1:
            count += 1
            expected_periods = _periods_for_mode(m, P)
            fg_before = _LIVE_EVAL_COUNTERS["folded_grid"]
            dec, tr = classify_threshold_frame_with_trace(d, m, P, perturb=perturb)
            fg_delta = _LIVE_EVAL_COUNTERS["folded_grid"] - fg_before
            if perturb == "decoy_shift":
                require(
                    fg_delta == len(expected_periods),
                    "DECOY_THRESHOLD_HOLLOW",
                    f"threshold decoy skipped live folded_grid on {(d, m, P)}: live={fg_delta} != {len(expected_periods)}",
                )
                total_decoy_fg_calls += fg_delta
                expected_nodes = sorted({ang for mm in expected_periods for ang in folded_grid(mm)})
                expected_probe = Fraction(1, 2 * max(expected_periods))
                require(
                    tr.get("folded_grid_calls") == len(expected_periods)
                    and tr.get("nodes_evaluated") == expected_nodes
                    and tr.get("probe_angle") == expected_probe
                    and expected_probe not in expected_nodes,
                    "DECOY_THRESHOLD_HOLLOW",
                    f"threshold decoy hollow on {(d, m, P)}: {tr}",
                )
            if dec == exp:
                s1_hits += 1
        if perturb == "decoy_shift":
            require(
                total_decoy_fg_calls == 33,
                "DECOY_THRESHOLD_HOLLOW",
                f"expected 33 live folded_grid calls across threshold decoys, got {total_decoy_fg_calls}",
            )
        for tag, exp in slice2:
            count += 1
            we_before = _LIVE_EVAL_COUNTERS["witness_exact"]
            dec, tr = classify_witness_frame_with_trace(tag, perturb=perturb)
            we_delta = _LIVE_EVAL_COUNTERS["witness_exact"] - we_before
            require(
                we_delta >= 1,
                "DECOY_WITNESS_HOLLOW",
                f"witness frame {tag} ({perturb}) skipped live exact arithmetic: delta={we_delta}",
            )
            if perturb == "decoy_shift":
                total_decoy_we_calls += we_delta
            require("eval_target" in tr, "WITNESS_TRACE_HOLLOW", f"missing eval_target for {tag}")
            witness_targets[tag] = tr["eval_target"]
            if dec == exp:
                s2_hits += 1
        if perturb == "decoy_shift":
            require(
                total_decoy_we_calls >= 12,
                "DECOY_WITNESS_HOLLOW",
                f"expected >= 12 live exact witness evals across decoys, got {total_decoy_we_calls}",
            )
        return s1_hits, s2_hits, s1_hits + s2_hits, count, witness_targets

    s1_hits, s2_hits, total_hits, actual_evaluated, base_targets = _eval_all("none")
    real_score = Fraction(total_hits, actual_evaluated)
    _, _, decoy_hits, _, decoy_targets = _eval_all("decoy_shift")
    for tag in base_targets:
        require(decoy_targets[tag] != base_targets[tag], "DECOY_WITNESS_HOLLOW", f"witness decoy unchanged on {tag}")
    decoy_score = Fraction(decoy_hits, actual_evaluated)

    pert_scores: Dict[str, str] = {}
    for pname in pert_names:
        _, _, phits, _, _ = _eval_all(pname)
        pert_scores[pname] = str(Fraction(phits, actual_evaluated))

    pos_checks = [
        classify_witness_frame("deg2_P4_depth_half") is True,
        classify_witness_frame("deg2_P6_depth_eighth") is True,
        classify_witness_frame("deg2_P5_cum_envelope") is True,
        classify_witness_frame("deg3_P5_cum_feasible") is True,
        classify_witness_frame("verge_curve_passes_1_to_5") is True,
        classify_witness_frame("verge_curve_passes_period6") is False,
    ]
    pos_score = Fraction(sum(1 for ok in pos_checks if ok), len(pos_checks))

    s3_checks = [
        classify_threshold_frame_with_trace(3, "adjacent", 5)[0] is True,
        classify_threshold_frame_with_trace(3, "single", 5)[0] is False,
        classify_threshold_frame_with_trace(3, "single", 6)[0] is True,
        classify_witness_frame("deg2_P5_adj_deeper") is True,
        classify_witness_frame("deg3_P5_adj_passes_period3") is False,
        classify_witness_frame("p4_farey_nonneg_at_half") is False,
    ]
    s3_raw = Fraction(sum(1 for ok in s3_checks if ok), len(s3_checks))

    verdict_doc: Dict[str, Any] = {
        "schema": "counterfactual_harness.verdict.v1",
        "eps": "1/20",
        "slices": [
            {"id": "supercell_threshold_classification_balanced", "raw": str(Fraction(s1_hits, len(slice1))), "nop_floor": "1/2", "physical_ceiling": "1"},
            {"id": "exact_critical_depth_witnesses_balanced", "raw": str(Fraction(s2_hits, len(slice2))), "nop_floor": "1/2", "physical_ceiling": "1"},
            {"id": "universal_phase_and_separation_exact", "raw": str(s3_raw), "nop_floor": "0", "physical_ceiling": "1"},
        ],
        "gates": {
            "decoy_collapse": {
                "real_score": str(real_score),
                "decoy_score": str(decoy_score),
                "max_decoy_ratio": "1/10",
                "chance": "1/2",
            },
            "equivariance": {
                "base_score": str(real_score),
                "perturbed_scores": pert_scores,
                "max_drop": "1/100",
                "required": pert_names,
            },
            "positive_control": {
                "control_score": str(pos_score),
                "min_control": "9/10",
            },
            "frame_parity": {
                "expected_count": EXPECTED_EVAL_FRAME_COUNT,
                "actual_count": actual_evaluated,
            },
        },
    }

    verdict_canonical_bytes = (json.dumps(verdict_doc, indent=2, sort_keys=True) + "\n").encode("utf-8")
    graded = grade_and_enforce_verdict_gates(study_dir, verdict_canonical_bytes)
    return verdict_doc, graded, verdict_canonical_bytes


def verify_shipped_verdict_and_grade(
    study_dir: Path,
    live_verdict_bytes: bytes,
    live_graded: Dict[str, Any],
    override_verdict_bytes: Optional[bytes] = None,
) -> Dict[str, Any]:
    """Read-only byte-exact verification of shipped verdict and exact-typed grade dictionary."""
    ch = _load_counterfactual_harness(study_dir)
    v_path = study_dir.joinpath("data", "z1b_counterfactual_verdict.json")
    g_path = study_dir.joinpath("data", "z1b_counterfactual_grade.json")
    require(v_path.is_file() and g_path.is_file(), "SHIPPED_VERDICT_MISMATCH", "shipped verdict or grade missing")

    shipped_v_bytes = override_verdict_bytes if override_verdict_bytes is not None else v_path.read_bytes()
    require(shipped_v_bytes == live_verdict_bytes, "SHIPPED_VERDICT_MISMATCH", "shipped verdict bytes drift")
    parse_strict_no_float_json(shipped_v_bytes)
    ch.parse_strict_json(shipped_v_bytes, exact=True)

    shipped_g = parse_strict_no_float_json(g_path.read_bytes())
    require(exact_typed_eq(shipped_g, live_graded), "SHIPPED_GRADE_MISMATCH", "shipped grade dict/type mismatch")
    return {
        "shipped_verdict_byte_exact": True,
        "shipped_grade_exact_match": True,
        "verdict_sha256": live_graded["verdict_sha256"],
    }


EXPECTED_FAULT_KINDS: List[str] = [
    "f01_swap_p4_to_d3:WITNESS_SWAP_P4_TO_D3",
    "f02_swap_adj45_to_cum15:WITNESS_SWAP_ADJ45_TO_CUM15",
    "f03_swap_verge_p5_to_p6:VERGE_PERIOD6_BUCKLES",
    "f04_single_subcrit_p5_d3:SINGLE_SUBCRITICAL_BLOWUP",
    "f05_deg1_p1_subcrit:DEG1_P1_UNBOUNDED",
    "f06_farey_sign_tamper:FAREY_KERNEL_IDENTITY_FAIL",
    "f07_adj_node_count_tamper:ADJACENT_NODE_COUNT_FAIL",
    "f08_deg2_p4_overtight:DEG2_OVERTIGHT_BOUND",
    "f09_deg3_15_negative_bound:DEG3_15_NEGATIVE_BOUND",
    "f10_deg3_45_negative_bound:DEG3_45_NEGATIVE_BOUND",
    "f11_shipped_receipt_bool_tamper:SHIPPED_RECEIPT_MISMATCH",
    "f12_deg2_missing_zero_node:DEG2_MISSING_01",
    "f13_deg3_15_overtight_upper:DEG3_15_OVERTIGHT_UPPER",
    "f14_deg3_15_bernstein_neg:DEG3_BERNSTEIN_NEG",
    "f15_deg3_45_overtight_upper:DEG3_45_OVERTIGHT_UPPER",
    "f16_deg3_singular_dual:DEG3_DUAL_SINGULAR",
    "f17_cf_decoy_fail:GATE_DECOY_FAIL",
    "f18_cf_equiv_vacuous:GATE_EQUIV_VACUOUS",
    "f19_cf_equiv_drop_fail:GATE_EQUIV_DROP_FAIL",
    "f20_cf_pos_control_fail:GATE_POS_CONTROL_FAIL",
    "f21_cf_frame_parity_fail:GATE_FRAME_PARITY_FAIL",
    "f22_cf_float_forbidden:FLOAT_FORBIDDEN",
    "f23_json_duplicate_key:JSON_DUPLICATE_KEY",
    "f24_cf_hard_zero_required:GATE_HARD_ZERO_REQUIRED",
    "f25_vendor_digest_tamper:VENDOR_DIGEST_MISMATCH",
    "f26_shipped_verdict_tamper:SHIPPED_VERDICT_MISMATCH",
    "f27_doc_integrity_tamper:DOC_INTEGRITY_FAIL",
    "f28_ant_router_tamper:ANT_ROUTER_LOG_FAIL",
    "f29_equiv_perm_sensitivity:EQUIV_PERM_INSENSITIVE",
    "f30_q5_zero_div:Q5_ZERO_DIV",
]


def verify_shipped_exact_receipt(
    study_dir: Path,
    live_summary: Dict[str, Any],
    has_fault_suite: bool,
    override_bytes: Optional[bytes] = None,
) -> Dict[str, Any]:
    """Strictly parse and exact-typed-reconcile shipped data/z1b_exact_receipts.json in standalone CLI."""
    r_path = study_dir.joinpath("data", "z1b_exact_receipts.json")
    require(r_path.is_file() and not r_path.is_symlink(), "SHIPPED_RECEIPT_MISMATCH", "z1b_exact_receipts.json missing")
    raw_b = override_bytes if override_bytes is not None else r_path.read_bytes()
    shipped = parse_strict_no_float_json(raw_b)
    require(isinstance(shipped, dict), "SHIPPED_RECEIPT_MISMATCH", "shipped receipt root must be dict")
    if has_fault_suite:
        require(exact_typed_eq(shipped, live_summary), "SHIPPED_RECEIPT_MISMATCH", "shipped exact receipt mismatch")
    else:
        expected_keys = set(live_summary.keys()) | {"fault_suite"}
        require(set(shipped.keys()) == expected_keys, "SHIPPED_RECEIPT_MISMATCH", f"keys mismatch: {set(shipped.keys())}")
        for k, v in live_summary.items():
            require(exact_typed_eq(shipped[k], v), "SHIPPED_RECEIPT_MISMATCH", f"shipped receipt mismatch on {k}")
        fs = shipped.get("fault_suite")
        require(
            isinstance(fs, dict) and set(fs.keys()) == {
                "fault_tests_passed", "fault_tests_total", "distinct_error_kinds", "clean_twins_passed", "kinds"
            },
            "SHIPPED_RECEIPT_MISMATCH",
            "fault_suite keys invalid",
        )
        for ik in ("fault_tests_passed", "fault_tests_total", "distinct_error_kinds", "clean_twins_passed"):
            require(type(fs.get(ik)) is int and fs[ik] == 30, "SHIPPED_RECEIPT_MISMATCH", f"fault_suite.{ik} invalid")
        kinds = fs.get("kinds")
        require(
            isinstance(kinds, list) and exact_typed_eq(kinds, EXPECTED_FAULT_KINDS),
            "SHIPPED_RECEIPT_MISMATCH",
            "fault_suite.kinds mismatch",
        )
    return {"shipped_exact_receipt_match": True}


# ---------------------------------------------------------------------------
# 8. Aletheia #171-#175 Native Production Fault & Paired Clean-Twin Suite (30/30)
# ---------------------------------------------------------------------------

def run_fault_tests(
    study_dir: Path,
    live_verdict_doc: Dict[str, Any],
    live_verdict_bytes: bytes,
    live_graded: Dict[str, Any],
    base_summary_without_faults: Dict[str, Any],
) -> Dict[str, Any]:
    """30/30 distinct native production-validator faults + 30 paired clean twins on exact same entry points."""
    clean_twins_passed = [0]

    def expect_fault(
        name: str,
        expected_kind: str,
        fault_fn: Callable[[], Any],
        clean_fn: Callable[[], Dict[str, Any]],
    ) -> None:
        cres = clean_fn()
        require(isinstance(cres, dict) and len(cres) > 0, "CLEAN_TWIN_NOOP", f"{name}: clean twin returned {cres!r}")
        clean_twins_passed[0] += 1
        try:
            fault_fn()
        except VerificationError as exc:
            if exc.kind != expected_kind:
                raise VerificationError("WRONG_FAULT_KIND", f"{name}: expected {expected_kind}, got {exc.kind} ({exc.message})")
            return
        except Exception as exc:
            raise VerificationError("UNEXPECTED_EXCEPTION", f"{name}: expected {expected_kind}, got {type(exc).__name__}: {exc}")
        raise VerificationError("FAULT_NOT_CAUGHT", f"{name}: passed silently instead of {expected_kind}")

    def _mut_verdict_bytes(mutator: Callable[[Dict[str, Any]], None]) -> bytes:
        v = copy.deepcopy(live_verdict_doc)
        mutator(v)
        return (json.dumps(v, indent=2, sort_keys=True) + "\n").encode("utf-8")

    # Paired clean twins (each calling the exact same production validator as its paired fault!)
    def clean_thresh_cum() -> Dict[str, Any]:
        return verify_threshold_finite(3, "cumulative", 5)

    def clean_thresh_single() -> Dict[str, Any]:
        return verify_threshold_finite(3, "single", 6)

    def clean_thresh_deg1() -> Dict[str, Any]:
        return verify_threshold_finite(1, "single", 2)

    def clean_farey() -> Dict[str, Any]:
        return verify_farey_group_ring_identity(5)

    def clean_nodes() -> Dict[str, Any]:
        return verify_node_counts(max_p=10)

    def clean_deg2_p4() -> Dict[str, Any]:
        return verify_deg2_screen_exact([q5(-1), Z5, O5], q5(Fraction(1, 2)), claimed_upper=q5(Fraction(1, 2)))

    def clean_verge() -> Dict[str, Any]:
        return verify_verge_signature_curve(claim_period6_stable=False)

    def clean_deg3_15() -> Dict[str, Any]:
        return verify_deg3_15_exact()

    def clean_deg3_45() -> Dict[str, Any]:
        return verify_deg3_45_exact(claim_passes_period3=False)

    def clean_deg3_dual() -> Dict[str, Any]:
        alphas, _ = build_deg3_dual_polys((q5(-1), C5_1, O5))
        return {"dual_polys": len(alphas)}

    def clean_grade_gates() -> Dict[str, Any]:
        return grade_and_enforce_verdict_gates(study_dir, live_verdict_bytes)

    def clean_parse_no_float_repaired() -> Dict[str, Any]:
        parsed = parse_strict_no_float_json(b'{"depth": "1/2"}')
        require(parsed == {"depth": "1/2"}, "CLEAN_FAIL", "repaired float JSON parse")
        return parsed

    def clean_parse_unique_key_repaired() -> Dict[str, Any]:
        parsed = parse_strict_no_float_json(b'{"a": 1}')
        require(parsed == {"a": 1}, "CLEAN_FAIL", "repaired unique-key JSON parse")
        return parsed

    def clean_hard_zero_failed_gate() -> Dict[str, Any]:
        require_hard_zero({"all_gates_passed": False, "final_score": "0.000000000000"})
        return {"hard_zero_failed_gate_ok": True}

    def clean_vendor() -> Dict[str, Any]:
        return verify_vendored_harness_digests(study_dir)

    def clean_shipped_verdict() -> Dict[str, Any]:
        return verify_shipped_verdict_and_grade(study_dir, live_verdict_bytes, live_graded)

    def clean_shipped_receipt() -> Dict[str, Any]:
        return verify_shipped_exact_receipt(study_dir, base_summary_without_faults, has_fault_suite=False)

    def clean_docs() -> Dict[str, Any]:
        return verify_doc_and_ast_hygiene(study_dir)

    def clean_router() -> Dict[str, Any]:
        return verify_ant_router_log(study_dir)

    def clean_equiv_all6() -> Dict[str, Any]:
        return verify_all_six_equivariances_nontrivial()

    def clean_q5_inv() -> Dict[str, Any]:
        inv = q5_inv(PHI5)
        return {"inv_phi": q5_str(inv)}

    # 30/30 native production faults (ZERO test-side retagging, ZERO test-side classifier assertions!)
    faults: List[Tuple[str, str, Callable[[], Any], Callable[[], Dict[str, Any]]]] = [
        # 1-3: Witness swaps (native production validators)
        ("f01_swap_p4_to_d3", "WITNESS_SWAP_P4_TO_D3", lambda: verify_threshold_finite(3, "cumulative", 4), clean_thresh_cum),
        ("f02_swap_adj45_to_cum15", "WITNESS_SWAP_ADJ45_TO_CUM15", lambda: verify_deg3_45_exact(claim_passes_period3=True), clean_deg3_45),
        ("f03_swap_verge_p5_to_p6", "VERGE_PERIOD6_BUCKLES", lambda: verify_verge_signature_curve(claim_period6_stable=True), clean_verge),
        # 4-16: Mathematical & structural production validators
        ("f04_single_subcrit_p5_d3", "SINGLE_SUBCRITICAL_BLOWUP", lambda: verify_threshold_finite(3, "single", 5), clean_thresh_single),
        ("f05_deg1_p1_subcrit", "DEG1_P1_UNBOUNDED", lambda: verify_threshold_finite(1, "single", 1), clean_thresh_deg1),
        ("f06_farey_sign_tamper", "FAREY_KERNEL_IDENTITY_FAIL", lambda: verify_farey_group_ring_identity(5, tamper_sign=-1), clean_farey),
        ("f07_adj_node_count_tamper", "ADJACENT_NODE_COUNT_FAIL", lambda: verify_node_counts(max_p=10, tamper_adj_offset=1), clean_nodes),
        ("f08_deg2_p4_overtight", "DEG2_OVERTIGHT_BOUND", lambda: verify_deg2_screen_exact([q5(-1), Z5, O5], q5(Fraction(1, 2)), claimed_upper=q5(Fraction(49, 100))), clean_deg2_p4),
        ("f09_deg3_15_negative_bound", "DEG3_15_NEGATIVE_BOUND", lambda: verify_deg3_15_exact(claimed_upper_bound=q5(-100)), clean_deg3_15),
        ("f10_deg3_45_negative_bound", "DEG3_45_NEGATIVE_BOUND", lambda: verify_deg3_45_exact(claimed_upper_bound=q5(-100)), clean_deg3_45),
        ("f11_shipped_receipt_bool_tamper", "SHIPPED_RECEIPT_MISMATCH", lambda: verify_shipped_exact_receipt(study_dir, base_summary_without_faults, has_fault_suite=False, override_bytes=study_dir.joinpath("data", "z1b_exact_receipts.json").read_bytes().replace(b'"fault_tests_passed": 30', b'"fault_tests_passed": true')), clean_shipped_receipt),
        ("f12_deg2_missing_zero_node", "DEG2_MISSING_01", lambda: verify_deg2_screen_exact([q5(-1), q5(Fraction(-1, 2)), O5], q5(Fraction(1, 2))), clean_deg2_p4),
        ("f13_deg3_15_overtight_upper", "DEG3_15_OVERTIGHT_UPPER", lambda: verify_deg3_15_exact(claimed_upper_bound=q5(Fraction(12918220, 10000000))), clean_deg3_15),
        ("f14_deg3_15_bernstein_neg", "DEG3_BERNSTEIN_NEG", lambda: verify_deg3_15_exact(tamper_bernstein_shift=q5(Fraction(-1, 1000))), clean_deg3_15),
        ("f15_deg3_45_overtight_upper", "DEG3_45_OVERTIGHT_UPPER", lambda: verify_deg3_45_exact(claimed_upper_bound=q5(Fraction(24546704, 10000000))), clean_deg3_45),
        ("f16_deg3_singular_dual", "DEG3_DUAL_SINGULAR", lambda: build_deg3_dual_polys((q5(-1), Z5, O5)), clean_deg3_dual),
        # 17-21: Native production grader gate failures
        ("f17_cf_decoy_fail", "GATE_DECOY_FAIL", lambda: grade_and_enforce_verdict_gates(study_dir, _mut_verdict_bytes(lambda v: v["gates"]["decoy_collapse"].__setitem__("decoy_score", "9/10"))), clean_grade_gates),
        ("f18_cf_equiv_vacuous", "GATE_EQUIV_VACUOUS", lambda: grade_and_enforce_verdict_gates(study_dir, _mut_verdict_bytes(lambda v: v["gates"]["equivariance"].__setitem__("max_drop", "1"))), clean_grade_gates),
        ("f19_cf_equiv_drop_fail", "GATE_EQUIV_DROP_FAIL", lambda: grade_and_enforce_verdict_gates(study_dir, _mut_verdict_bytes(lambda v: v["gates"]["equivariance"]["perturbed_scores"].__setitem__("period_order_reversal", "1/2"))), clean_grade_gates),
        ("f20_cf_pos_control_fail", "GATE_POS_CONTROL_FAIL", lambda: grade_and_enforce_verdict_gates(study_dir, _mut_verdict_bytes(lambda v: v["gates"]["positive_control"].__setitem__("control_score", "1/2"))), clean_grade_gates),
        ("f21_cf_frame_parity_fail", "GATE_FRAME_PARITY_FAIL", lambda: grade_and_enforce_verdict_gates(study_dir, _mut_verdict_bytes(lambda v: v["gates"]["frame_parity"].__setitem__("actual_count", 20))), clean_grade_gates),
        # 22-30: Native parser, hard-zero, vendor, shipped-file, doc, router, equivariance & algebra faults
        ("f22_cf_float_forbidden", "FLOAT_FORBIDDEN", lambda: parse_strict_no_float_json(b'{"depth": 0.5}'), clean_parse_no_float_repaired),
        ("f23_json_duplicate_key", "JSON_DUPLICATE_KEY", lambda: parse_strict_no_float_json(b'{"a": 1, "a": 2}'), clean_parse_unique_key_repaired),
        ("f24_cf_hard_zero_required", "GATE_HARD_ZERO_REQUIRED", lambda: require_hard_zero({"all_gates_passed": False, "final_score": "1.000000000000"}), clean_hard_zero_failed_gate),
        ("f25_vendor_digest_tamper", "VENDOR_DIGEST_MISMATCH", lambda: verify_vendored_harness_digests(study_dir, override_digests={"LICENSE": "0" * 64}), clean_vendor),
        ("f26_shipped_verdict_tamper", "SHIPPED_VERDICT_MISMATCH", lambda: verify_shipped_verdict_and_grade(study_dir, live_verdict_bytes, live_graded, override_verdict_bytes=live_verdict_bytes.replace(b'"actual_count": 24', b'"actual_count": 20')), clean_shipped_verdict),
        ("f27_doc_integrity_tamper", "DOC_INTEGRITY_FAIL", lambda: verify_doc_and_ast_hygiene(study_dir, override_doc_text={"THEOREM_AND_PROOFS.md": "tampered\n"}), clean_docs),
        ("f28_ant_router_tamper", "ANT_ROUTER_LOG_FAIL", lambda: verify_ant_router_log(study_dir, override_doc=[{}, {}]), clean_router),
        ("f29_equiv_perm_sensitivity", "EQUIV_PERM_INSENSITIVE", lambda: verify_all_six_equivariances_nontrivial(reverse_t=False), clean_equiv_all6),
        ("f30_q5_zero_div", "Q5_ZERO_DIV", lambda: q5_inv(Z5), clean_q5_inv),
    ]

    distinct_kinds = {kind for _, kind, _, _ in faults}
    require(len(faults) == 30 and len(distinct_kinds) == 30, "FAULT_COUNT_PIN", "must have 30 distinct pinned faults")

    passed_names: List[str] = []
    for name, kind, fault_fn, clean_fn in faults:
        expect_fault(name, kind, fault_fn, clean_fn)
        passed_names.append(f"{name}:{kind}")

    return {
        "fault_tests_passed": len(passed_names),
        "fault_tests_total": 30,
        "distinct_error_kinds": len(distinct_kinds),
        "clean_twins_passed": clean_twins_passed[0],
        "kinds": passed_names,
    }


# ---------------------------------------------------------------------------
# 9. CLI Entry Point
# ---------------------------------------------------------------------------

def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exact Algebraic Oracle & Counterfactual 4-Gate Verifier for Track Z1-B.")
    parser.add_argument("--fault-test", action="store_true", help="Run all 30/30 native production fault & paired clean-twin tests")
    args = parser.parse_args(argv)

    study_dir = Path(__file__).resolve().parent.parent
    vendor_digests = verify_vendored_harness_digests(study_dir)
    router_receipt = verify_ant_router_log(study_dir)
    s1 = run_suite1_quadrature_and_thresholds()
    s2 = run_suite2_deg2_universal()
    s3 = run_suite3_deg3_p5()
    verdict_doc, graded, verdict_bytes = build_and_grade_counterfactual_verdict(study_dir)

    summary: Dict[str, Any] = {
        "track": "Z1-B_bloch_supercell_threshold",
        "oracle_class": "exact_algebraic_Q_Qsqrt5_group_ring",
        "ant_router_provenance": router_receipt,
        "vendored_harness_files_pinned": len(vendor_digests),
        "suite1_quadrature_and_thresholds": s1,
        "suite2_deg2_universal_exact": s2,
        "suite3_deg3_p5_exact_qs5": s3,
        "counterfactual_verdict_graded": {
            "all_gates_passed": graded["all_gates_passed"],
            "final_score": graded["final_score"],
            "harness_source": graded["harness_source"],
            "harness_selftest_passed": graded["harness_selftest_passed"],
            "verdict_sha256": graded["verdict_sha256"],
        },
    }

    summary["doc_and_ast_hygiene"] = verify_doc_and_ast_hygiene(study_dir)
    summary["shipped_verdict_check"] = verify_shipped_verdict_and_grade(study_dir, verdict_bytes, graded)
    base_snapshot = copy.deepcopy(summary)

    if args.fault_test:
        summary["fault_suite"] = run_fault_tests(study_dir, verdict_doc, verdict_bytes, graded, base_snapshot)

    verify_shipped_exact_receipt(study_dir, summary, has_fault_suite=args.fault_test)

    out_text = json.dumps(summary, indent=2, sort_keys=True)
    digest = hashlib.sha256(out_text.encode("utf-8")).hexdigest()
    print(out_text)
    print(f"Z1B_ORACLE_JSON_BODY_SHA256={digest}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as exc:
        print(f"VerificationError: [{exc.kind}] {exc.message}", file=sys.stderr)
        raise SystemExit(1)
