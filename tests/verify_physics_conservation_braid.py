#!/usr/bin/env python3
r"""
Exact Rational & Integer Certificate Verifier for `PhysicsConservationBraid`.

Verifies across exact `int` and `fractions.Fraction` arithmetic (zero floats,
zero bare asserts, zero true-division operators):
  1. Kepler-Coulomb Laplace-Runge-Lenz orthogonality `A . L = 0`, conic orbit
     identity `A . r + m k r = ||L||^2`, eccentricity-energy quadratic
     `||A||^2 = m^2 k^2 + 2 m E ||L||^2`, Pauli `so(4)` shell degeneracy
     `\sum_{l=0}^{n-1} (2l + 1) = n^2`, and exact `1/r^2` perturbation drift
     `||r^4 dA/dt||^2 = 4 beta^2 r^2 ||L||^2 > 0` while `dL/dt = 0`.
  2. Belanger hydraulic-jump conjugate-depth law `(2 h2 / h1 + 1)^2 = 1 + 8 Fr1^2`,
     cubic specific-energy dissipation `4 h1 h2 (E1 - E2) = (h2 - h1)^3`,
     subcritical inflow jump impossibility (`Fr1 <= 1 -> not (h2 > h1)`), and
     KdV Hirota 2-soliton ratio `0 < (k1 - k2)^2 / (k1 + k2)^2 < 1`.
  3. Wintner-Wielandt finite-dimensional canonical commutation trace obstruction
     `tr(A B - B A) = 0 != d = tr(I_d)` for `d in {2, 3, 4}` and truncated
     Fock bosonic boundary defect `-(d - 1)`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import sys


class VerificationError(RuntimeError):
    """Raised whenever a conservation or obstruction certificate check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def vec3_dot(u: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]) -> Fraction:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def vec3_cross(
    u: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def vec3_sub(
    u: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]
) -> tuple[Fraction, Fraction, Fraction]:
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def vec3_scale(s: Fraction, u: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (s * u[0], s * u[1], s * u[2])


def mat_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    d = len(a)
    return [
        [sum((a[i][k] * b[k][j] for k in range(d)), Fraction(0)) for j in range(d)]
        for i in range(d)
    ]


def mat_sub(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    d = len(a)
    return [[a[i][j] - b[i][j] for j in range(d)] for i in range(d)]


def mat_trace(a: list[list[Fraction]]) -> Fraction:
    return sum((a[i][i] for i in range(len(a))), Fraction(0))


def build_kepler_pauli_certificate() -> dict[str, object]:
    # Pythagorean spatial shells r^2 = x^2 + y^2 + z^2 so r is an exact rational!
    states = [
        {
            "label": "elliptic_bound_3_4_0",
            "m": Fraction(2),
            "k": Fraction(15),
            "beta": Fraction(3, 2),
            "r_scalar": Fraction(5),
            "r_vec": (Fraction(3), Fraction(4), Fraction(0)),
            "p_vec": (Fraction(-1), Fraction(2), Fraction(1)),
        },
        {
            "label": "parabolic_threshold_1_2_2",
            "m": Fraction(1),
            "k": Fraction(27),
            "beta": Fraction(-5, 4),
            "r_scalar": Fraction(3),
            "r_vec": (Fraction(1), Fraction(2), Fraction(2)),
            "p_vec": (Fraction(4), Fraction(-1), Fraction(1)),
        },
        {
            "label": "hyperbolic_scattering_2_3_6",
            "m": Fraction(3, 2),
            "k": Fraction(7),
            "beta": Fraction(1, 3),
            "r_scalar": Fraction(7),
            "r_vec": (Fraction(2), Fraction(3), Fraction(6)),
            "p_vec": (Fraction(3), Fraction(-2), Fraction(2)),
        },
    ]

    orbit_rows: list[dict[str, object]] = []
    for st in states:
        m = st["m"]
        k = st["k"]
        beta = st["beta"]
        r_s = st["r_scalar"]
        r_v = st["r_vec"]
        p_v = st["p_vec"]
        require(vec3_dot(r_v, r_v) == r_s * r_s, f"Shell mismatch on {st['label']}")

        ang_l = vec3_cross(r_v, p_v)
        l_norm_sq = vec3_dot(ang_l, ang_l)
        require(l_norm_sq > 0, "Expected non-radial orbit ||L||^2 > 0")
        require(vec3_dot(ang_l, r_v) == 0, "Expected L . r == 0")
        require(vec3_dot(ang_l, p_v) == 0, "Expected L . p == 0")

        # Exact LRL vector A = p x L - m k r / r_s
        inv_r = Fraction(r_s.denominator, r_s.numerator)
        a_vec = vec3_sub(vec3_cross(p_v, ang_l), vec3_scale(m * k * inv_r, r_v))
        a_dot_l = vec3_dot(a_vec, ang_l)
        require(a_dot_l == 0, "LRL orthogonality A . L == 0 violated")

        a_dot_r = vec3_dot(a_vec, r_v)
        require(a_dot_r + m * k * r_s == l_norm_sq, "Conic orbit identity violated")

        inv_2m = Fraction((2 * m).denominator, (2 * m).numerator)
        energy = vec3_dot(p_v, p_v) * inv_2m - k * inv_r
        a_norm_sq = vec3_dot(a_vec, a_vec)
        rhs_quad = m * m * k * k + 2 * m * energy * l_norm_sq
        require(a_norm_sq == rhs_quad, "LRL eccentricity-energy quadratic violated")

        if energy < 0:
            require(a_norm_sq < m * m * k * k, "Elliptic orbit must satisfy ||A||^2 < m^2 k^2")
            regime = "elliptic"
        elif energy == 0:
            require(a_norm_sq == m * m * k * k, "Parabolic orbit must satisfy ||A||^2 == m^2 k^2")
            regime = "parabolic"
        else:
            require(a_norm_sq > m * m * k * k, "Hyperbolic orbit must satisfy ||A||^2 > m^2 k^2")
            regime = "hyperbolic"

        # Perturbed central force F = -(k r_s + 2 beta) / r_s^4 * r_vec
        inv_m = Fraction(m.denominator, m.numerator)
        inv_r2 = inv_r * inv_r
        inv_r3 = inv_r2 * inv_r
        inv_r4 = inv_r2 * inv_r2
        r_dot = vec3_scale(inv_m, p_v)
        r_s_dot = vec3_dot(r_v, r_dot) * inv_r

        f_unpert = vec3_scale(-k * inv_r3, r_v)
        l_dot_unpert = vec3_sub(vec3_cross(r_dot, p_v), vec3_scale(Fraction(-1), vec3_cross(r_v, f_unpert)))
        require(l_dot_unpert == (Fraction(0), Fraction(0), Fraction(0)), "Unperturbed dL/dt != 0")

        unit_r_dot = vec3_scale(inv_r2, vec3_sub(vec3_scale(r_s, r_dot), vec3_scale(r_s_dot, r_v)))
        a_dot_unpert = vec3_sub(vec3_cross(f_unpert, ang_l), vec3_scale(m * k, unit_r_dot))
        require(a_dot_unpert == (Fraction(0), Fraction(0), Fraction(0)), "Unperturbed Kepler dA/dt != 0")

        f_pert = vec3_scale(-(k * r_s + 2 * beta) * inv_r4, r_v)
        l_dot_pert = vec3_sub(vec3_cross(r_dot, p_v), vec3_scale(Fraction(-1), vec3_cross(r_v, f_pert)))
        require(l_dot_pert == (Fraction(0), Fraction(0), Fraction(0)), "Perturbed central dL/dt != 0")

        a_dot_pert = vec3_sub(vec3_cross(f_pert, ang_l), vec3_scale(m * k, unit_r_dot))
        r4_a_dot = vec3_scale(r_s * r_s * r_s * r_s, a_dot_pert)
        expected_drift = vec3_scale(-2 * beta, vec3_cross(r_v, ang_l))
        require(r4_a_dot == expected_drift, "1/r^2 LRL drift vector formula mismatch")
        drift_norm_sq = vec3_dot(r4_a_dot, r4_a_dot)
        expected_drift_norm_sq = 4 * beta * beta * r_s * r_s * l_norm_sq
        require(drift_norm_sq == expected_drift_norm_sq and drift_norm_sq > 0, "1/r^2 LRL drift normSq mismatch")

        orbit_rows.append(
            {
                "label": st["label"],
                "regime": regime,
                "energy": frac_str(energy),
                "ang_mom_norm_sq": frac_str(l_norm_sq),
                "lrl_norm_sq": frac_str(a_norm_sq),
                "lrl_dot_l": frac_str(a_dot_l),
                "r4_lrl_drift_norm_sq": frac_str(drift_norm_sq),
            }
        )

    pauli_shells: list[dict[str, int]] = []
    for n in range(1, 9):
        orb_sum = sum(2 * ell + 1 for ell in range(n))
        require(orb_sum == n * n, f"Pauli shell sum mismatch at n={n}")
        two_j_plus_1 = n
        require(two_j_plus_1 * two_j_plus_1 == orb_sum, "so(4) = su(2)+su(2) Casimir dim mismatch")
        pauli_shells.append({"n": n, "orbital_degeneracy": orb_sum, "spinful_degeneracy": 2 * orb_sum})

    return {"orbits": orbit_rows, "pauli_shells": pauli_shells}


def build_belanger_hirota_certificate() -> dict[str, object]:
    jump_cases = [
        ("critical_stationary", Fraction(1), Fraction(1)),
        ("supercritical_ratio_2", Fraction(1), Fraction(2)),
        ("supercritical_ratio_3", Fraction(2), Fraction(6)),
        ("supercritical_ratio_5_halves", Fraction(2), Fraction(5)),
        ("rarefaction_unphysical", Fraction(3), Fraction(1)),
    ]
    jump_rows: list[dict[str, object]] = []
    for label, h1, h2 in jump_cases:
        inv_h1 = Fraction(h1.denominator, h1.numerator)
        inv_h2 = Fraction(h2.denominator, h2.numerator)
        ratio = h2 * inv_h1
        # Momentum relation Fr1^2 = (h2 / (2 h1^2)) * (h1 + h2) = ratio * (1 + ratio) / 2
        fr1_sq = Fraction(1, 2) * ratio * (1 + ratio)
        lhs_belanger = (2 * ratio + 1) * (2 * ratio + 1)
        rhs_belanger = 1 + 8 * fr1_sq
        require(lhs_belanger == rhs_belanger, f"Belanger identity failed on {label}")

        # Specific energy E_i = h_i + Gamma / (2 h_i^2) where Gamma = q^2 / g = h1 h2 (h1 + h2) / 2
        gamma = Fraction(1, 2) * h1 * h2 * (h1 + h2)
        e1 = h1 + Fraction(1, 2) * gamma * inv_h1 * inv_h1
        e2 = h2 + Fraction(1, 2) * gamma * inv_h2 * inv_h2
        delta_e = e1 - e2
        cleared_loss = 4 * h1 * h2 * delta_e
        cubic = (h2 - h1) * (h2 - h1) * (h2 - h1)
        require(cleared_loss == cubic, f"Belanger cubic energy loss failed on {label}")
        require((delta_e > 0) == (h2 > h1), f"Lax entropy sign equivalence failed on {label}")
        if fr1_sq <= 1:
            require(not (h2 > h1), f"Subcritical inflow jump impossibility violated on {label}")

        jump_rows.append(
            {
                "label": label,
                "depth_ratio": frac_str(ratio),
                "fr1_sq": frac_str(fr1_sq),
                "belanger_sq": frac_str(lhs_belanger),
                "delta_e": frac_str(delta_e),
                "cleared_cubic_loss": frac_str(cleared_loss),
                "admissible_expansion": bool(h2 >= h1),
            }
        )

    soliton_pairs = [
        (Fraction(1), Fraction(2)),
        (Fraction(2), Fraction(5)),
        (Fraction(3, 2), Fraction(7, 2)),
        (Fraction(4, 3), Fraction(9, 5)),
    ]
    hirota_rows: list[dict[str, str]] = []
    for k1, k2 in soliton_pairs:
        require(k1 > 0 and k2 > 0 and k1 != k2, "Invalid Hirota soliton pair")
        num = (k1 - k2) * (k1 - k2)
        den = (k1 + k2) * (k1 + k2)
        require(den - num == 4 * k1 * k2, "Hirota 4 k1 k2 gap identity failed")
        a12 = num * Fraction(den.denominator, den.numerator)
        require(Fraction(0) < a12 < Fraction(1), "Hirota phase factor outside (0, 1)")
        hirota_rows.append({"k1": frac_str(k1), "k2": frac_str(k2), "a12": frac_str(a12)})

    return {"hydraulic_jumps": jump_rows, "hirota_two_soliton": hirota_rows}


def build_wintner_wielandt_certificate() -> dict[str, object]:
    dims_rows: list[dict[str, object]] = []
    for d in (2, 3, 4):
        # Generic non-commuting rational test matrices + truncated Fock raising/lowering pair
        a_fock = [[Fraction(0)] * d for _ in range(d)]
        b_fock = [[Fraction(0)] * d for _ in range(d)]
        for i in range(d - 1):
            a_fock[i][i + 1] = Fraction(i + 1)
            b_fock[i + 1][i] = Fraction(1)
        comm_fock = mat_sub(mat_mul(a_fock, b_fock), mat_mul(b_fock, a_fock))
        tr_comm = mat_trace(comm_fock)
        require(tr_comm == 0, f"Trace of truncated Fock commutator nonzero in d={d}")
        for i in range(d - 1):
            require(comm_fock[i][i] == 1, f"Expected unit Fock diagonal at level {i} in d={d}")
        require(comm_fock[d - 1][d - 1] == -(d - 1), f"Expected boundary defect -(d-1) in d={d}")

        id_mat = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
        tr_id = mat_trace(id_mat)
        require(tr_id == d and tr_id > 0, f"Identity trace mismatch in d={d}")
        require(comm_fock != id_mat, f"Wintner-Wielandt CCR obstruction violated in d={d}")

        # Dense rational pair
        dense_a = [[Fraction((2 * i + 3 * j + 1), (i + j + 2)) for j in range(d)] for i in range(d)]
        dense_b = [[Fraction((i - 2 * j + 5), (2 * i + j + 1)) for j in range(d)] for i in range(d)]
        comm_dense = mat_sub(mat_mul(dense_a, dense_b), mat_mul(dense_b, dense_a))
        require(mat_trace(comm_dense) == 0, f"Dense rational commutator trace nonzero in d={d}")
        require(mat_trace(comm_dense) != tr_id, f"Dense rational CCR trace gap failed in d={d}")

        dims_rows.append(
            {
                "dimension": d,
                "trace_identity": frac_str(tr_id),
                "trace_fock_commutator": frac_str(tr_comm),
                "fock_diagonal": [frac_str(comm_fock[i][i]) for i in range(d)],
                "boundary_defect": frac_str(comm_fock[d - 1][d - 1]),
                "trace_dense_commutator": frac_str(mat_trace(comm_dense)),
            }
        )
    return {"dimensions": dims_rows}


def generate_certificate() -> dict[str, object]:
    payload: dict[str, object] = {
        "schema": "verge.physics_conservation_obstruction_braid.v1",
        "module": "PhysicsConservationBraid",
        "kepler_pauli": build_kepler_pauli_certificate(),
        "belanger_hirota": build_belanger_hirota_certificate(),
        "wintner_wielandt": build_wintner_wielandt_certificate(),
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["certificate_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify PhysicsConservationBraid exact certificates.")
    parser.add_argument("--check", action="store_true", help="Emit deterministic verified JSON certificate.")
    _ = parser.parse_args(argv)
    cert = generate_certificate()
    sys.stdout.write(json.dumps(cert, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
