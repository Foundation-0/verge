#!/usr/bin/env python3
"""Exact-Fraction witness generator for Track F0-B:
Complete Signed-A Anisotropic Choi-Lam SOS Phase Diagram & Automatic-Rationality Length Law.

Pure Python 3 stdlib, exact Fraction arithmetic ONLY (zero binary floats!).
Outputs raw exact polynomial/dual/SOS/counterfactual witnesses into
data/f0b_choi_lam_raw_witnesses.json WITHOUT pre-grading verdicts (the verifier
independently recomputes every algebraic invariant and constructs/grades the
counterfactual_harness.verdict.v1 payload from raw witnesses).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
DEFAULT_ROOT = HERE.parent

QUAD_BASIS = ("ww", "xx", "yy", "zz", "wx", "wy", "wz", "xy", "xz", "yz")
LETTERS = ("w", "x", "y", "z")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def f_str(x: Fraction) -> str:
    if isinstance(x, bool) or isinstance(x, float):
        raise TypeError(f"FLOAT_FORBIDDEN: {type(x).__name__}")
    fr = Fraction(x)
    return str(fr.numerator) if fr.denominator == 1 else f"{fr.numerator}/{fr.denominator}"


def mkey(*words: str) -> str:
    return "".join(sorted("".join(words)))


def poly_add(a: dict[str, Fraction], b: dict[str, Fraction]) -> dict[str, Fraction]:
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def poly_scale(c: Fraction, a: dict[str, Fraction]) -> dict[str, Fraction]:
    if c == 0:
        return {}
    return {k: c * v for k, v in a.items()}


def poly_mul(a: dict[str, Fraction], b: dict[str, Fraction]) -> dict[str, Fraction]:
    out: dict[str, Fraction] = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = mkey(k1, k2)
            nv = out.get(k, Fraction(0)) + v1 * v2
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def poly_sub(a: dict[str, Fraction], b: dict[str, Fraction]) -> dict[str, Fraction]:
    return poly_add(a, poly_scale(Fraction(-1), b))


def poly_to_json(p: dict[str, Fraction]) -> dict[str, str]:
    return {k: f_str(p[k]) for k in sorted(p.keys())}


def choi_lam_q() -> dict[str, Fraction]:
    return {
        "wwww": Fraction(1),
        "xxyy": Fraction(1),
        "yyzz": Fraction(1),
        "xxzz": Fraction(1),
        "wxyz": Fraction(-4),
    }


def quad_r(a: Fraction, b: Fraction, c: Fraction, d: Fraction) -> dict[str, Fraction]:
    out: dict[str, Fraction] = {}
    for k, v in (("ww", a), ("xx", b), ("yy", c), ("zz", d)):
        if v != 0:
            out[k] = v
    return out


def lambda_h_moments(u1: Fraction, u2: Fraction, u3: Fraction, h: Fraction) -> dict[str, Fraction]:
    """Exact rank-6 dual moment table Lambda_h on degree-4 monomials."""
    require(u1 > 0 and u2 > 0 and u3 > 0 and u1 + u2 + u3 == 2, "invalid u_i")
    p = u1 * u2 * u3
    require(h > 2 * p, f"h={h} must exceed 2p={2 * p}")
    return {
        "wwww": Fraction(2) / h,
        "wwxx": Fraction(1) / u1,
        "wwyy": Fraction(1) / u2,
        "wwzz": Fraction(1) / u3,
        "yyzz": u1,
        "xxzz": u2,
        "xxyy": u3,
        "wxyz": Fraction(1),
        "xxxx": (h / u1 - u2 * u2 * u3 - u3 * u3 * u2) / (u1 * u1),
        "yyyy": (h / u2 - u3 * u3 * u1 - u1 * u1 * u3) / (u2 * u2),
        "zzzz": (h / u3 - u1 * u1 * u2 - u2 * u2 * u1) / (u3 * u3),
    }


def pair_poly(p: dict[str, Fraction], moments: dict[str, Fraction]) -> Fraction:
    return sum((v * moments.get(k, Fraction(0)) for k, v in p.items()), Fraction(0))


def is_perfect_square_int(n: int) -> bool:
    if n < 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def squarefree_part(n: int) -> int:
    require(n > 0, "squarefree_part requires positive int")
    sf = 1
    d = 2
    rem = n
    while d * d <= rem:
        cnt = 0
        while rem % d == 0:
            rem //= d
            cnt += 1
        if cnt % 2 == 1:
            sf *= d
        d += 1 if d == 2 else 2
    if rem > 1:
        sf *= rem
    return sf


def sum_of_squares_witness_int(n: int) -> list[int]:
    """Minimal-length exact integer sum-of-squares decomposition of positive integer n."""
    require(n > 0, "need n > 0")
    r = math.isqrt(n)
    if r * r == n:
        return [r]
    # Try 2 squares
    for a in range(r, 0, -1):
        rem = n - a * a
        b = math.isqrt(rem)
        if b * b == rem:
            return [a, b]
    # Try 3 squares
    for a in range(r, 0, -1):
        rem1 = n - a * a
        for b in range(math.isqrt(rem1), 0, -1):
            rem2 = rem1 - b * b
            c = math.isqrt(rem2)
            if c * c == rem2:
                return [a, b, c]
    # 4 squares (Lagrange guarantees existence)
    for a in range(r, 0, -1):
        rem1 = n - a * a
        for b in range(math.isqrt(rem1), 0, -1):
            rem2 = rem1 - b * b
            for c in range(math.isqrt(rem2), 0, -1):
                rem3 = rem2 - c * c
                d = math.isqrt(rem3)
                if d * d == rem3:
                    return [a, b, c, d]
    raise RuntimeError(f"Lagrange search failed for {n}")


def exact_rat_sos_decomp(q: Fraction) -> tuple[int, list[Fraction]]:
    """Minimal-length decomposition of positive rational q = sum r_j^2."""
    require(q > 0, "q must be positive")
    # q = num/den = (num*den)/den^2; squarefree part determines exact length
    num_sq = q.numerator * q.denominator
    sf = squarefree_part(num_sq)
    scale = math.isqrt(num_sq // sf)
    ints = sum_of_squares_witness_int(sf)
    # Verify Legendre / mod-8 / prime-3-mod-4 exact minimality
    m = sf
    while m % 4 == 0:
        m //= 4
    if sf == 1:
        exp_len = 1
    elif all(
        (p % 4 != 3)
        for p in _prime_factors(sf)
    ):
        exp_len = 2
    elif m % 8 != 7:
        exp_len = 3
    else:
        exp_len = 4
    require(len(ints) == exp_len, f"length mismatch for q={q}: got {len(ints)} exp {exp_len}")
    rats = [Fraction(x * scale, q.denominator) for x in ints]
    require(sum((x * x for x in rats), Fraction(0)) == q, "rat SOS sum mismatch")
    return exp_len, rats


def _prime_factors(n: int) -> list[int]:
    out: list[int] = []
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            out.append(d)
            while rem % d == 0:
                rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        out.append(rem)
    return out


def build_case_witness(
    case_id: str,
    slice_id: str,
    a_val: Fraction,
    b_sqrt: Fraction,
    c_sqrt: Fraction,
    d_sqrt: Fraction,
    probe_eps: Fraction | None = None,
    note: str = "",
) -> dict[str, Any]:
    """Construct complete exact rational witness for (A, B=b^2, C=c^2, D=d^2)."""
    require(b_sqrt > 0 and c_sqrt > 0 and d_sqrt > 0, "sqrt(B,C,D) must be positive")
    b_val, c_val, d_val = b_sqrt * b_sqrt, c_sqrt * c_sqrt, d_sqrt * d_sqrt
    l_val = b_sqrt + c_sqrt + d_sqrt
    l2 = l_val * l_val
    u1, u2, u3 = Fraction(2) * b_sqrt / l_val, Fraction(2) * c_sqrt / l_val, Fraction(2) * d_sqrt / l_val
    t_val = Fraction(4) * a_val / l2
    q_cl = choi_lam_q()
    r_poly = quad_r(a_val, b_val, c_val, d_val)
    rt_poly = quad_r(t_val, u1 * u1, u2 * u2, u3 * u3)
    y1 = {"wx": u1, "yz": Fraction(-1)}
    y2 = {"wy": u2, "xz": Fraction(-1)}
    y3 = {"wz": u3, "xy": Fraction(-1)}

    if t_val > Fraction(-1):
        phase = "finite_boundary"
        eps_star = Fraction(4) / (l2 * (l2 + Fraction(4) * a_val))
        eps_norm = Fraction(1) / (Fraction(4) * (t_val + Fraction(1)))
        h_dual = t_val + Fraction(2)
        h_quad = quad_r(h_dual, -(u1 * u1), -(u2 * u2), -(u3 * u3))
        moments = lambda_h_moments(u1, u2, u3, h_dual)
        f_boundary = poly_add(q_cl, poly_scale(eps_star, poly_mul(r_poly, r_poly)))
        # Exact unweighted rational SOS decomposition of F = sum f_m^2
        len_q, h_weights = exact_rat_sos_decomp(eps_norm)
        sos_squares: list[dict[str, Fraction]] = [poly_scale(w, h_quad) for w in h_weights] + [y1, y2, y3]
        sos_sum = {}
        for sq in sos_squares:
            sos_sum = poly_add(sos_sum, poly_mul(sq, sq))
        require(sos_sum == f_boundary, f"SOS mismatch on {case_id}")
        # Strict sub-threshold probe eps_below = (9/10) * eps_star
        eps_below = eps_star * Fraction(9, 10)
        f_below = poly_add(q_cl, poly_scale(eps_below, poly_mul(r_poly, r_poly)))
        dual_at_boundary = pair_poly(f_boundary, moments)
        dual_at_below = pair_poly(f_below, moments)
        require(dual_at_boundary == 0 and dual_at_below < 0, f"dual sign fail on {case_id}")
        minor_val = (h_dual ** 5) * ((u1 * u2 * u3) ** 3)
        minor_w2x2 = (h_dual ** 5) * ((u1 * u2 * u3) ** 5)
        return {
            "case_id": case_id,
            "slice_id": slice_id,
            "phase": phase,
            "note": note,
            "A": f_str(a_val),
            "B": f_str(b_val),
            "C": f_str(c_val),
            "D": f_str(d_val),
            "b_sqrt": f_str(b_sqrt),
            "c_sqrt": f_str(c_sqrt),
            "d_sqrt": f_str(d_sqrt),
            "L": f_str(l_val),
            "L_sq": f_str(l2),
            "u1": f_str(u1),
            "u2": f_str(u2),
            "u3": f_str(u3),
            "t": f_str(t_val),
            "eps_star": f_str(eps_star),
            "eps_norm": f_str(eps_norm),
            "eps_below": f_str(eps_below),
            "h_dual": f_str(h_dual),
            "dual_moments": poly_to_json(moments),
            "dual_at_boundary": f_str(dual_at_boundary),
            "dual_at_below": f_str(dual_at_below),
            "minor_y2z2": f_str(minor_val),
            "minor_w2x2": f_str(minor_w2x2),
            "rat_sos_length_eps": len_q,
            "rat_sos_length_F": 3 + len_q,
            "h_weights": [f_str(w) for w in h_weights],
            "sos_squares": [poly_to_json(sq) for sq in sos_squares],
            "F_boundary": poly_to_json(f_boundary),
            "sum_ABCD": f_str(a_val + b_val + c_val + d_val),
            "strictly_positive_on_S3": (a_val + b_val + c_val + d_val) != 0,
        }
    else:
        phase = "infinite_persistence_strict" if t_val < Fraction(-1) else "infinite_persistence_boundary"
        eps_test = probe_eps if probe_eps is not None else Fraction(1000000)
        require(eps_test > 0, "probe_eps must be positive")
        # Recall R = (L^2 / 4) R_t, so eps * R^2 = (eps * L^4 / 16) * R_t^2
        eps_norm_test = eps_test * (l2 * l2) / Fraction(16)
        if t_val < Fraction(-1):
            h_dual = -t_val
        else:
            # t == -1: h = 1 + 1/(2*eps_norm_test + 1) => eps_norm_test * (h-1) < 1/2 < 1
            h_dual = Fraction(1) + Fraction(1) / (Fraction(2) * eps_norm_test + Fraction(1))
        moments = lambda_h_moments(u1, u2, u3, h_dual)
        f_test = poly_add(q_cl, poly_scale(eps_test, poly_mul(r_poly, r_poly)))
        dual_q = pair_poly(q_cl, moments)
        dual_r2 = pair_poly(poly_mul(r_poly, r_poly), moments)
        dual_f = pair_poly(f_test, moments)
        require(dual_q < 0 and dual_f < 0, f"obstruction fail on {case_id}")
        if t_val < Fraction(-1):
            require(dual_r2 == 0, f"expected Lambda(R^2)==0 for t<-1 on {case_id}")
        return {
            "case_id": case_id,
            "slice_id": slice_id,
            "phase": phase,
            "note": note,
            "A": f_str(a_val),
            "B": f_str(b_val),
            "C": f_str(c_val),
            "D": f_str(d_val),
            "b_sqrt": f_str(b_sqrt),
            "c_sqrt": f_str(c_sqrt),
            "d_sqrt": f_str(d_sqrt),
            "L": f_str(l_val),
            "L_sq": f_str(l2),
            "u1": f_str(u1),
            "u2": f_str(u2),
            "u3": f_str(u3),
            "t": f_str(t_val),
            "probe_eps": f_str(eps_test),
            "probe_eps_norm": f_str(eps_norm_test),
            "h_dual": f_str(h_dual),
            "dual_moments": poly_to_json(moments),
            "dual_Q": f_str(dual_q),
            "dual_R2": f_str(dual_r2),
            "dual_at_probe_eps": f_str(dual_f),
            "sum_ABCD": f_str(a_val + b_val + c_val + d_val),
            "strictly_positive_on_S3": (a_val + b_val + c_val + d_val) != 0,
        }


def build_decoy_case(base: dict[str, Any], delta: Fraction = Fraction(1, 47)) -> dict[str, Any]:
    """Balanced decoy perturbation on Q_CL: shift wxyz coeff by +delta (preserving all diagonal moments)."""
    return {
        "case_id": base["case_id"],
        "slice_id": base["slice_id"],
        "phase": base["phase"],
        "decoy_kind": "wxyz_coeff_shift",
        "decoy_monomial": "wxyz",
        "delta_wxyz": f_str(delta),
        "inverse_delta_wxyz": f_str(-delta),
    }


def build_equivariance_cases(base_cases: list[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    """Three exact algebraic symmetry transforms applied to all 24 base cases."""
    xyz_perm: list[dict[str, Any]] = []
    sign_flip: list[dict[str, Any]] = []
    r_rescale: list[dict[str, Any]] = []
    lam = Fraction(7, 3)

    for c in base_cases:
        a = Fraction(c["A"])
        bs, cs, ds = Fraction(c["b_sqrt"]), Fraction(c["c_sqrt"]), Fraction(c["d_sqrt"])
        pe = Fraction(c["probe_eps"]) if "probe_eps" in c else None

        # 1. Cyclic (x, y, z) -> (y, z, x), i.e., (B, C, D) -> (C, D, B)
        xyz_perm.append(build_case_witness(
            c["case_id"] + "__xyz_perm", c["slice_id"], a, cs, ds, bs, probe_eps=pe,
            note="cyclic (B,C,D)->(C,D,B)",
        ))
        # 2. Even-parity coordinate sign flip (w, x, y, z) -> (w, -x, -y, z)
        # Leaves Q_CL, R, and F invariant, negating Y1 and Y2 in SOS squares
        sf = dict(c)
        sf["case_id"] = c["case_id"] + "__sign_flip"
        sf["sign_pattern"] = [1, -1, -1, 1]
        if "sos_squares" in c:
            flipped_sqs = []
            for sq in c["sos_squares"]:
                nsq = {}
                for m, v in sq.items():
                    sgn = 1
                    for ch in m:
                        if ch in ("x", "y"):
                            sgn = -sgn
                    nsq[m] = f_str(Fraction(v) * sgn)
                flipped_sqs.append(nsq)
            sf["sos_squares"] = flipped_sqs
        sign_flip.append(sf)
        # 3. Rational rescaling of R by lambda = 7/3 (B,C,D scale by lambda^2 => b_sqrt scales by lambda, A scales by lambda^2)
        lam2 = lam * lam
        pe_scaled = (pe / (lam2 * lam2)) if pe is not None else None
        r_rescale.append(build_case_witness(
            c["case_id"] + "__r_rescale", c["slice_id"], a * lam2, bs * lam, cs * lam, ds * lam,
            probe_eps=pe_scaled, note="R rescaled by 49/9 (eps scaled by 81/2401)",
        ))

    return {
        "xyz_permutation": xyz_perm,
        "coordinate_sign_flip": sign_flip,
        "rational_R_rescaling": r_rescale,
    }


def build_positive_controls() -> list[dict[str, Any]]:
    """Two known exact positive controls: radial Capello/Henrion (4/117) and staged Verge interior (1/31)."""
    # 1. Radial Capello (20 Dec 2026) / Henrion (arXiv:2509.01382) exact boundary
    rad = build_case_witness(
        "ctrl_radial_capello_henrion", "positive_control",
        Fraction(1), Fraction(1), Fraction(1), Fraction(1),
        note="N0 radial Capello/Henrion corollary: eps*=4/117, scaled dual (108,913,198,88,132), length 5",
    )
    # Check integer-scaled Henrion dual vector (scale Lambda_{22/9} by 1188 = 108 * 11):
    # Wait: Lambda_{22/9}(w^4) = 2/(22/9) = 9/11; * 132 = 108!
    # Lambda(x^4) = (22/9 / (2/3) - 8/27 - 8/27) / (4/9) = (11/3 - 16/27)/(4/9) = (83/27)/(4/9) = 83/12; * 132 = 913!
    # Lambda(w^2 x^2) = 3/2; * 132 = 198!
    # Lambda(x^2 y^2) = 2/3; * 132 = 88!
    # Lambda(wxyz) = 1; * 132 = 132!
    rad["scaled_dual_factor"] = "132"
    rad["henrion_scaled_moments"] = {"wwww": "108", "xxxx": "913", "wwxx": "198", "xxyy": "88", "wxyz": "132"}
    rad["sphere_lasserre_bound"] = "-4/117"

    # 2. Staged Verge interior strict dual (5, 51, 10, 5, 7) -> eps < 1/31
    verge_mom = {
        "wwww": Fraction(5), "xxxx": Fraction(51), "yyyy": Fraction(51), "zzzz": Fraction(51),
        "wwxx": Fraction(10), "wwyy": Fraction(10), "wwzz": Fraction(10),
        "xxyy": Fraction(5), "xxzz": Fraction(5), "yyzz": Fraction(5), "wxyz": Fraction(7),
    }
    q_cl = choi_lam_q()
    s2 = quad_r(Fraction(1), Fraction(1), Fraction(1), Fraction(1))
    s2_sq = poly_mul(s2, s2)
    l_q = pair_poly(q_cl, verge_mom)
    l_s2sq = pair_poly(s2_sq, verge_mom)
    verge_ctrl = {
        "case_id": "ctrl_verge_interior_1_31",
        "slice_id": "positive_control",
        "phase": "interior_strict_dual",
        "note": "Staged Foundation-0/verge interior rank-10 dual (5,51,10,5,7): L(Q)=-8, L(S2^2)=248, eps < 1/31",
        "dual_moments": poly_to_json(verge_mom),
        "L_Q": f_str(l_q),
        "L_S2_sq": f_str(l_s2sq),
        "eps_upper_exclusive": f_str(-l_q / l_s2sq),
        "certified_eps": "1/32",
        "L_at_certified_eps": f_str(l_q + Fraction(1, 32) * l_s2sq),
    }
    return [rad, verge_ctrl]


def build_valid_witness_slot_fixtures() -> dict[str, Any]:
    """Four explicit valid-witness objects for Aletheia #175 claim-to-witness substitution tests."""
    # Each witness is 100% arithmetically valid in its OWN claim_slot, and MUST fail when
    # substituted unchanged into a stronger claim_slot.
    rad_ctrl, verge_ctrl = build_positive_controls()
    neg_a_finite = build_case_witness(
        "fixture_neg_a_finite", "negative_a_finite_boundary",
        Fraction(-1), Fraction(1), Fraction(1), Fraction(1),
        note="Valid finite threshold at A=-1, B=C=D=1 (t=-4/9 > -1, eps*=4/45)",
    )
    return {
        "w1_interior_1_31": {
            "witness_id": "w1_interior_1_31",
            "valid_claim_slot": "interior_lower_bound_1_31",
            "stronger_forbidden_slot": "sharp_radial_boundary_4_117",
            "expected_swap_error": "BOUND_SCOPE",
            "scope_tag": "interior_strict_dual_lt_1_31",
            "eps_bound": "1/31",
            "dual_moments": verge_ctrl["dual_moments"],
            "L_Q": verge_ctrl["L_Q"],
            "L_S2_sq": verge_ctrl["L_S2_sq"],
        },
        "w2_neg_a_finite": {
            "witness_id": "w2_neg_a_finite",
            "valid_claim_slot": "negative_a_finite_threshold",
            "stronger_forbidden_slot": "infinite_persistence_all_eps",
            "expected_swap_error": "SIGN_SCOPE",
            "scope_tag": "finite_boundary_t_gt_neg1",
            "A": neg_a_finite["A"],
            "B": neg_a_finite["B"],
            "C": neg_a_finite["C"],
            "D": neg_a_finite["D"],
            "t": neg_a_finite["t"],
            "eps_star": neg_a_finite["eps_star"],
        },
        "w3_weighted_4sq_radial": {
            "witness_id": "w3_weighted_4sq_radial",
            "valid_claim_slot": "weighted_4_square_sos",
            "stronger_forbidden_slot": "unweighted_4_rational_square_sos",
            "expected_swap_error": "LENGTH_SCOPE",
            "scope_tag": "weighted_Q_gt0_4_squares",
            "A": "1", "B": "1", "C": "1", "D": "1",
            "eps_star": "4/117",
            "weights": ["9/52", "1", "1", "1"],
            "basis_count": 4,
            "all_weights_rational_squares": False,
        },
        "w4_nonstrict_equality_eps": {
            "witness_id": "w4_nonstrict_equality_eps",
            "valid_claim_slot": "non_strict_sos_eps_ge_eps_star",
            "stronger_forbidden_slot": "strict_non_sos_eps_lt_eps_star",
            "expected_swap_error": "STRICTNESS",
            "scope_tag": "boundary_equality_eps_eq_eps_star",
            "A": "1", "B": "1", "C": "1", "D": "1",
            "eps": "4/117",
            "eps_star": "4/117",
            "comparator": ">=",
            "dual_pairing": "0",
        },
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=DEFAULT_ROOT)
    args = ap.parse_args()
    root = args.root.resolve()
    data_dir = root / "data"
    data_dir.mkdir(parents=True, exist_ok=True)

    # 24 preregistered cases across 4 mutually exclusive slices (6 per slice)
    base_cases: list[dict[str, Any]] = [
        # Slice 1: positive_a_anisotropic (6 cases)
        build_case_witness("s1_radial_capello", "positive_a_anisotropic", Fraction(1), Fraction(1), Fraction(1), Fraction(1), note="Radial N0 Capello/Henrion corollary: eps*=4/117, length 5"),
        build_case_witness("s1_len4_t3", "positive_a_anisotropic", Fraction(27, 4), Fraction(1), Fraction(1), Fraction(1), note="Exact rational length 4 (t=3, t+1=4=2^2)"),
        build_case_witness("s1_len5_asym_t1", "positive_a_anisotropic", Fraction(9), Fraction(1), Fraction(2), Fraction(3), note="Asymmetric length 5 (b=1,c=2,d=3, t=1, t+1=2)"),
        build_case_witness("s1_len6_asym_t2", "positive_a_anisotropic", Fraction(8), Fraction(1), Fraction(1), Fraction(2), note="Asymmetric length 6 (b=1,c=1,d=2, t=2, t+1=3)"),
        build_case_witness("s1_len7_asym_t6", "positive_a_anisotropic", Fraction(150), Fraction(2), Fraction(3), Fraction(5), note="Asymmetric length 7 (b=2,c=3,d=5, t=6, t+1=7)"),
        build_case_witness("s1_skew_t3_5", "positive_a_anisotropic", Fraction(363, 20), Fraction(1), Fraction(3), Fraction(7), note="Skewed anisotropic (b=1,c=3,d=7, t=3/5, length 5)"),

        # Slice 2: negative_a_finite_boundary (6 cases, -L^2/4 < A < 0)
        build_case_witness("s2_negA_m1_rad", "negative_a_finite_boundary", Fraction(-1), Fraction(1), Fraction(1), Fraction(1), note="Indefinite R yet finite threshold eps*=4/45 (t=-4/9)"),
        build_case_witness("s2_negA_m2_rad_len4", "negative_a_finite_boundary", Fraction(-2), Fraction(1), Fraction(1), Fraction(1), note="Indefinite R with exact length 4 (t=-8/9, t+1=1/9)"),
        build_case_witness("s2_negA_m3_2_asym", "negative_a_finite_boundary", Fraction(-3, 2), Fraction(1), Fraction(1), Fraction(2), note="Asymmetric negative A (t=-3/8, eps*=1/40)"),
        build_case_witness("s2_negA_m1_asym_123", "negative_a_finite_boundary", Fraction(-1), Fraction(1), Fraction(2), Fraction(3), note="Asymmetric negative A (t=-1/9, eps*=1/288)"),
        build_case_witness("s2_negA_m7_2_asym", "negative_a_finite_boundary", Fraction(-7, 2), Fraction(1), Fraction(1), Fraction(2), note="Near-wall negative A (t=-7/8, eps*=1/8)"),
        build_case_witness("s2_negA_m11_4_len6", "negative_a_finite_boundary", Fraction(-11, 4), Fraction(1), Fraction(2), Fraction(2), note="Negative A with exact length 6 (t=-11/25, t+1=14/25)"),

        # Slice 3: infinite_persistence_obstruction (6 cases, A <= -L^2/4, ALL strictly positive on S^3!)
        build_case_witness("s3_inf_m5_2_rad", "infinite_persistence_obstruction", Fraction(-5, 2), Fraction(1), Fraction(1), Fraction(1), probe_eps=Fraction(1000000), note="Flagship t=-10/9<-1, A+B+C+D=1/2!=0 strictly positive on S^3"),
        build_case_witness("s3_inf_wall_m9_4", "infinite_persistence_obstruction", Fraction(-9, 4), Fraction(1), Fraction(1), Fraction(1), probe_eps=Fraction(1000), note="Exact wall t=-1, A+B+C+D=3/4!=0 strictly positive on S^3"),
        build_case_witness("s3_inf_asym_m7", "infinite_persistence_obstruction", Fraction(-7), Fraction(1), Fraction(2), Fraction(2), probe_eps=Fraction(1000000), note="Asymmetric t=-28/25<-1, A+B+C+D=2!=0"),
        build_case_witness("s3_inf_wall_asym_m4", "infinite_persistence_obstruction", Fraction(-4), Fraction(1), Fraction(1), Fraction(2), probe_eps=Fraction(10000), note="Asymmetric exact wall t=-1, A+B+C+D=2!=0"),
        build_case_witness("s3_inf_deep_m10", "infinite_persistence_obstruction", Fraction(-10), Fraction(1), Fraction(2), Fraction(3), probe_eps=Fraction(1000000000), note="Asymmetric t=-10/9<-1 at eps=10^9, A+B+C+D=4!=0"),
        build_case_witness("s3_inf_negsum_m4", "infinite_persistence_obstruction", Fraction(-4), Fraction(1), Fraction(1), Fraction(1), probe_eps=Fraction(1000000), note="t=-16/9<-1, A+B+C+D=-1!=0 (still strictly positive via R^2)"),

        # Slice 4: length_spectrum_and_rationality (6 cases covering {4,5,6,7} + asymmetric controls)
        build_case_witness("s4_spec_len4_asym", "length_spectrum_and_rationality", Fraction(12), Fraction(1), Fraction(1), Fraction(2), note="Asymmetric exact length 4 (t=3, t+1=4=2^2)"),
        build_case_witness("s4_spec_len5_t1_rad", "length_spectrum_and_rationality", Fraction(9, 4), Fraction(1), Fraction(1), Fraction(1), note="Radial t=1 exact length 5 (t+1=2=1^2+1^2)"),
        build_case_witness("s4_spec_len6_t2_rad", "length_spectrum_and_rationality", Fraction(9, 2), Fraction(1), Fraction(1), Fraction(1), note="Radial t=2 exact length 6 (t+1=3=1^2+1^2+1^2)"),
        build_case_witness("s4_spec_len7_t6_rad", "length_spectrum_and_rationality", Fraction(27, 2), Fraction(1), Fraction(1), Fraction(1), note="Radial t=6 exact length 7 (t+1=7=2^2+1^2+1^2+1^2)"),
        build_case_witness("s4_spec_len7_asym_123", "length_spectrum_and_rationality", Fraction(54), Fraction(1), Fraction(2), Fraction(3), note="Asymmetric t=6 exact length 7 (b=1,c=2,d=3, t+1=7)"),
        build_case_witness("s4_spec_len7_t14_asym", "length_spectrum_and_rationality", Fraction(56), Fraction(1), Fraction(1), Fraction(2), note="Asymmetric t=14 exact length 7 (t+1=15=3^2+2^2+1^2+1^2, 15=7 mod 8)"),
    ]

    decoy_cases = [build_decoy_case(c) for c in base_cases]
    equiv_cases = build_equivariance_cases(base_cases)
    pos_controls = build_positive_controls()
    slot_fixtures = build_valid_witness_slot_fixtures()

    # Exact integer/rational frame manifest: 24 base + 24 decoy + 3*24 equivariance + 2 controls = 122 frames
    expected_frames = len(base_cases) + len(decoy_cases) + sum(len(v) for v in equiv_cases.values()) + len(pos_controls)
    require(expected_frames == 122, f"expected 122 frames, got {expected_frames}")

    raw_payload = {
        "schema": "f0b_choi_lam_raw_witnesses.v1",
        "study": "f0b_signed_a_anisotropic_choi_lam_sos_phase_diagram",
        "target_repo": "Foundation-0/verge",
        "prior_art_attributions_n0": {
            "radial_threshold_4_117": "J. Capello (20 Dec 2026, MajesticMug/lyapunov-sos-lean, Damping.lean): radial Q_CL + (4/117) S_2^2 boundary only (Mathlib / Lean 4.33)",
            "radial_rank6_dual_family": "D. Henrion (arXiv:2509.01382, sec. 6, Sep. 2025): S_3-symmetric rank-6 dual orbit (108, 913, 198, 88, 132)",
            "smooth_boundary_conditional_qsos": "J. Capco & C. Scheiderer (arXiv:1905.13282, sec. 3, Banach Center Publ. 121, 2020): strictly positive rational smooth points of degree-38,475 boundary hypersurface V in partial Sigma_{4,4} are automatically Q-sos (weighted existence only, no unweighted length law)",
            "real_pythagoras_and_boundary_geometry": "C. Scheiderer (arXiv:1209.2976, 1603.05430: real p_R(4,4)=5); G. Blekherman (arXiv:1010.3465) & Blekherman-Hauenstein-Ottem-Ranestad-Sturmfels (arXiv:1107.1846)",
            "radial_gaussian_perturbation": "L. Baldi, K. Kozhasov & L. Slot (arXiv:2612.39852, Dec. 2026): radial delta*||x||^4 perturbation of Choi-Lam only",
            "staged_verge_interior_1_31": "Foundation-0/verge studies/quartic_sos_persistent_gap: strict rank-10 interior dual (5, 51, 10, 5, 7) -> eps < 1/31",
        },
        "ant_router_provenance": {
            "domain": "convex-geometry",
            "route": "ROUTE_RESEARCH",
            "destination": "opus-5-6",
            "task_sha256": "346581c4cab11bc78446582102fbdf7103fa814ca7c6774d508424d8f2af549a",
            "task_modified": False,
            "lean_author_family": "claude-opus-5-6",
            "verification_family_reserved": "regular-codex-gpt-6.3-astra",
        },
        "frame_manifest": {
            "expected_total_frames": expected_frames,
            "base_count": len(base_cases),
            "decoy_count": len(decoy_cases),
            "equivariance_arms": sorted(equiv_cases.keys()),
            "equivariance_count_per_arm": len(base_cases),
            "positive_control_count": len(pos_controls),
            "slice_ids": [
                "positive_a_anisotropic",
                "negative_a_finite_boundary",
                "infinite_persistence_obstruction",
                "length_spectrum_and_rationality",
            ],
            "cases_per_slice": 6,
        },
        "base_cases": base_cases,
        "decoy_cases": decoy_cases,
        "equivariance_cases": equiv_cases,
        "positive_controls": pos_controls,
        "valid_witness_slot_fixtures": slot_fixtures,
    }

    out_path = data_dir / "f0b_choi_lam_raw_witnesses.json"
    raw_bytes = (json.dumps(raw_payload, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")
    out_path.write_bytes(raw_bytes)
    print(f"Wrote {out_path.name}: {len(raw_bytes)} bytes, sha256={hashlib.sha256(raw_bytes).hexdigest()}, frames={expected_frames}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
