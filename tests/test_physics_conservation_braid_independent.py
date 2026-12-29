#!/usr/bin/env python3
"""
Zero-Shared-Code Independent Verifier & 24-Mutant R5 Adversarial Suite for
`PhysicsConservationBraid`.

Imports NOTHING from `verify_physics_conservation_braid.py`. Recomputes all
three braided conservation/obstruction pillars from scratch using independent
cross-multiplied integer pairs `(num, den)`, validates the emitted certificate
bit-for-bit including canonical SHA-256, executes a 24-mutant adversarial R5
mutation suite (requiring 24/24 kills), and enforces static AST & Pure-Init
Lean hygiene.
"""

from __future__ import annotations

import ast
import copy
import hashlib
import json
from math import gcd
from pathlib import Path
import re
import subprocess
import sys


class IndependentAuditError(RuntimeError):
    """Raised whenever an independent verification or hygiene invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise IndependentAuditError(msg)


def reject_float(tok: str) -> None:
    raise IndependentAuditError(f"IEEE-754 float token forbidden in exact certificate: {tok!r}")


class QPair:
    """Independent reduced rational `(p, q)` with `q > 0` (zero `fractions.Fraction` sharing)."""

    __slots__ = ("p", "q")

    def __init__(self, p: int, q: int = 1) -> None:
        require(isinstance(p, int) and isinstance(q, int) and not isinstance(p, bool) and not isinstance(q, bool), "Non-int rational")
        require(q != 0, "Zero denominator in QPair")
        if q < 0:
            p, q = -p, -q
        g = gcd(abs(p), q)
        self.p = p // g
        self.q = q // g

    @staticmethod
    def parse(s: str) -> "QPair":
        require(isinstance(s, str) and len(s) > 0, f"Invalid rational string: {s!r}")
        if "/" in s:
            parts = s.split("/")
            require(len(parts) == 2, f"Malformed rational token: {s!r}")
            num, den = int(parts[0]), int(parts[1])
            require(den > 0 and gcd(abs(num), den) == 1, f"Unreduced rational token: {s!r}")
            return QPair(num, den)
        return QPair(int(s), 1)

    def fmt(self) -> str:
        return str(self.p) if self.q == 1 else f"{self.p}/{self.q}"

    def __add__(self, o: "QPair") -> "QPair":
        return QPair(self.p * o.q + o.p * self.q, self.q * o.q)

    def __sub__(self, o: "QPair") -> "QPair":
        return QPair(self.p * o.q - o.p * self.q, self.q * o.q)

    def __neg__(self) -> "QPair":
        return QPair(-self.p, self.q)

    def __mul__(self, o: "QPair") -> "QPair":
        return QPair(self.p * o.p, self.q * o.q)

    def inv(self) -> "QPair":
        require(self.p != 0, "Division by zero in QPair.inv")
        return QPair(self.q, self.p)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, QPair) and self.p == o.p and self.q == o.q

    def __lt__(self, o: "QPair") -> bool:
        return self.p * o.q < o.p * self.q

    def __le__(self, o: "QPair") -> bool:
        return self.p * o.q <= o.p * self.q


Q0 = QPair(0)
Q1 = QPair(1)
Q2 = QPair(2)
Q4 = QPair(4)
Q8 = QPair(8)


def _dot3(u: tuple[QPair, QPair, QPair], v: tuple[QPair, QPair, QPair]) -> QPair:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def _cross3(u: tuple[QPair, QPair, QPair], v: tuple[QPair, QPair, QPair]) -> tuple[QPair, QPair, QPair]:
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def _expected_orbits() -> dict[str, dict[str, str]]:
    specs = [
        ("elliptic_bound_3_4_0", QPair(2), QPair(15), QPair(3, 2), QPair(5),
         (QPair(3), QPair(4), Q0), (QPair(-1), Q2, Q1)),
        ("parabolic_threshold_1_2_2", Q1, QPair(27), QPair(-5, 4), QPair(3),
         (Q1, Q2, Q2), (Q4, QPair(-1), Q1)),
        ("hyperbolic_scattering_2_3_6", QPair(3, 2), QPair(7), QPair(1, 3), QPair(7),
         (Q2, QPair(3), QPair(6)), (QPair(3), QPair(-2), Q2)),
    ]
    out: dict[str, dict[str, str]] = {}
    for label, m, k, beta, rs, rv, pv in specs:
        require(_dot3(rv, rv) == rs * rs, "Independent shell check failed")
        lv = _cross3(rv, pv)
        l2 = _dot3(lv, lv)
        require(Q0 < l2, "Expected non-radial L")
        pxl = _cross3(pv, lv)
        rs_inv = rs.inv()
        mk_r = m * k * rs_inv
        av = (pxl[0] - mk_r * rv[0], pxl[1] - mk_r * rv[1], pxl[2] - mk_r * rv[2])
        adotl = _dot3(av, lv)
        require(adotl == Q0, "Independent A . L != 0")
        require(_dot3(av, rv) + m * k * rs == l2, "Independent conic equation failed")
        e_tot = _dot3(pv, pv) * (Q2 * m).inv() - k * rs_inv
        a2 = _dot3(av, av)
        require(a2 == m * m * k * k + Q2 * m * e_tot * l2, "Independent LRL quadratic failed")
        regime = "elliptic" if e_tot < Q0 else ("parabolic" if e_tot == Q0 else "hyperbolic")
        drift2 = Q4 * beta * beta * rs * rs * l2
        require(Q0 < drift2, "Expected positive 1/r^2 LRL precession rate")
        out[label] = {
            "regime": regime,
            "energy": e_tot.fmt(),
            "ang_mom_norm_sq": l2.fmt(),
            "lrl_norm_sq": a2.fmt(),
            "lrl_dot_l": adotl.fmt(),
            "r4_lrl_drift_norm_sq": drift2.fmt(),
        }
    return out


def accept_certificate(cert: dict[str, object]) -> None:
    require(isinstance(cert, dict), "Certificate root must be a dict")
    require(cert.get("schema") == "verge.physics_conservation_obstruction_braid.v1", "Bad schema")
    require(cert.get("module") == "PhysicsConservationBraid", "Bad module")

    # Canonical SHA-256 check
    claimed_sha = cert.get("certificate_sha256")
    require(isinstance(claimed_sha, str) and len(claimed_sha) == 64, "Missing SHA-256")
    body = {k: v for k, v in cert.items() if k != "certificate_sha256"}
    actual_sha = hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    require(claimed_sha == actual_sha, "Certificate SHA-256 mismatch")

    # Pillar 1: Kepler-Coulomb LRL & Pauli so(4)
    kp = cert.get("kepler_pauli")
    require(isinstance(kp, dict), "Missing kepler_pauli section")
    orbits = kp.get("orbits")
    require(isinstance(orbits, list) and len(orbits) == 3, "Expected 3 Kepler orbit witnesses")
    exp_orbits = _expected_orbits()
    seen_labels: set[str] = set()
    for row in orbits:
        require(isinstance(row, dict), "Orbit row must be dict")
        lbl = str(row.get("label", ""))
        require(lbl in exp_orbits and lbl not in seen_labels, f"Unexpected orbit label {lbl!r}")
        seen_labels.add(lbl)
        exp = exp_orbits[lbl]
        require(QPair.parse(str(row.get("lrl_dot_l"))) == Q0, "Non-zero A . L accepted")
        require(Q0 < QPair.parse(str(row.get("ang_mom_norm_sq"))), "Zero angular momentum accepted")
        require(Q0 < QPair.parse(str(row.get("r4_lrl_drift_norm_sq"))), "Zero 1/r^2 LRL drift accepted")
        for field, val in exp.items():
            require(row.get(field) == val, f"Orbit {lbl} field {field} mismatch: {row.get(field)!r} != {val!r}")

    shells = kp.get("pauli_shells")
    require(isinstance(shells, list) and len(shells) == 8, "Expected 8 Pauli shell witnesses")
    for idx, srow in enumerate(shells, start=1):
        require(isinstance(srow, dict), "Shell row must be dict")
        require(srow.get("n") == idx, "Pauli n mismatch")
        require(srow.get("orbital_degeneracy") == idx * idx, "Pauli orbital n^2 mismatch")
        require(srow.get("spinful_degeneracy") == 2 * idx * idx, "Pauli spinful 2 n^2 mismatch")

    # Pillar 2: Belanger hydraulic jump & Hirota 2-soliton
    bh = cert.get("belanger_hirota")
    require(isinstance(bh, dict), "Missing belanger_hirota section")
    jumps = bh.get("hydraulic_jumps")
    require(isinstance(jumps, list) and len(jumps) == 5, "Expected 5 hydraulic jump rows")
    exp_jumps = {
        "critical_stationary": (Q1, Q1),
        "supercritical_ratio_2": (Q1, Q2),
        "supercritical_ratio_3": (Q2, QPair(6)),
        "supercritical_ratio_5_halves": (Q2, QPair(5)),
        "rarefaction_unphysical": (QPair(3), Q1),
    }
    for jrow in jumps:
        require(isinstance(jrow, dict), "Jump row must be dict")
        lbl = str(jrow.get("label", ""))
        require(lbl in exp_jumps, f"Unknown jump label {lbl!r}")
        h1, h2 = exp_jumps[lbl]
        ratio = QPair.parse(str(jrow.get("depth_ratio")))
        fr1_sq = QPair.parse(str(jrow.get("fr1_sq")))
        bel_sq = QPair.parse(str(jrow.get("belanger_sq")))
        delta_e = QPair.parse(str(jrow.get("delta_e")))
        cleared = QPair.parse(str(jrow.get("cleared_cubic_loss")))
        admissible = jrow.get("admissible_expansion")
        require(isinstance(admissible, bool), "admissible_expansion must be bool")
        require(Q0 < fr1_sq, "Fr1^2 must be positive")
        require(ratio == h2 * h1.inv(), "Depth ratio mismatch")
        require((Q2 * ratio + Q1) * (Q2 * ratio + Q1) == bel_sq, "Belanger LHS square mismatch")
        require(bel_sq == Q1 + Q8 * fr1_sq, "Belanger 1 + 8 Fr1^2 mismatch")
        dh = h2 - h1
        require(cleared == dh * dh * dh, "Belanger cubic cleared loss mismatch")
        require(Q4 * h1 * h2 * delta_e == cleared, "Belanger 4 h1 h2 delta_e mismatch")
        require(admissible == (h1 <= h2), "Lax admissibility flag mismatch")
        if fr1_sq <= Q1:
            require(not (h1 < h2), "Subcritical inflow expansion jump impossible")

    hirota = bh.get("hirota_two_soliton")
    require(isinstance(hirota, list) and len(hirota) == 4, "Expected 4 Hirota soliton rows")
    for hrow in hirota:
        require(isinstance(hrow, dict), "Hirota row must be dict")
        k1 = QPair.parse(str(hrow.get("k1")))
        k2 = QPair.parse(str(hrow.get("k2")))
        a12 = QPair.parse(str(hrow.get("a12")))
        require(Q0 < k1 and Q0 < k2 and k1 != k2, "Hirota wavenumbers must be positive and distinct")
        num = (k1 - k2) * (k1 - k2)
        den = (k1 + k2) * (k1 + k2)
        require(den - num == Q4 * k1 * k2, "Hirota 4 k1 k2 gap violated")
        require(a12 == num * den.inv(), "Hirota A_12 formula mismatch")
        require(Q0 < a12 and a12 < Q1, "Hirota A_12 must lie strictly in (0, 1)")

    # Pillar 3: Wintner-Wielandt finite-dimensional CCR trace obstruction
    ww = cert.get("wintner_wielandt")
    require(isinstance(ww, dict), "Missing wintner_wielandt section")
    dims = ww.get("dimensions")
    require(isinstance(dims, list) and len(dims) == 3, "Expected 3 dimensions (2, 3, 4)")
    for d_exp, drow in zip((2, 3, 4), dims):
        require(isinstance(drow, dict), "Dimension row must be dict")
        require(drow.get("dimension") == d_exp, f"Dimension mismatch: expected {d_exp}")
        tr_id = QPair.parse(str(drow.get("trace_identity")))
        tr_fock = QPair.parse(str(drow.get("trace_fock_commutator")))
        tr_dense = QPair.parse(str(drow.get("trace_dense_commutator")))
        defect = QPair.parse(str(drow.get("boundary_defect")))
        fdiag = drow.get("fock_diagonal")
        require(tr_id == QPair(d_exp), "tr(I_d) != d")
        require(tr_fock == Q0, "tr([a, a^dagger]_trunc) != 0")
        require(tr_dense == Q0, "tr([A, B]_dense) != 0")
        require(defect == QPair(-(d_exp - 1)), "Boundary defect != -(d - 1)")
        require(isinstance(fdiag, list) and len(fdiag) == d_exp, "Bad fock_diagonal length")
        parsed_diag = [QPair.parse(str(x)) for x in fdiag]
        for entry in parsed_diag[:-1]:
            require(entry == Q1, "Interior Fock diagonal entry != 1")
        require(parsed_diag[-1] == defect, "Top Fock diagonal entry != boundary defect")
        diag_sum = Q0
        for entry in parsed_diag:
            diag_sum = diag_sum + entry
        require(diag_sum == Q0, "Fock diagonal entries must sum to 0")


def _restamp_sha(m: dict[str, object]) -> dict[str, object]:
    body = {k: v for k, v in m.items() if k != "certificate_sha256"}
    m["certificate_sha256"] = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return m


def run_r5_mutation_suite(base_cert: dict[str, object]) -> dict[str, object]:
    mutants: list[tuple[str, callable]] = []

    def add_mut(name: str, fn) -> None:
        mutants.append((name, fn))

    add_mut("m01_tampered_sha256", lambda c: c.__setitem__("certificate_sha256", "0" * 64))
    add_mut("m02_wrong_schema", lambda c: (_restamp_sha(c) if (c.__setitem__("schema", "bad.v0") or True) else None))
    add_mut("m03_lrl_dot_l_nonzero", lambda c: (c["kepler_pauli"]["orbits"][0].__setitem__("lrl_dot_l", "1/5"), _restamp_sha(c)))
    add_mut("m04_lrl_norm_sq_corrupt", lambda c: (c["kepler_pauli"]["orbits"][0].__setitem__("lrl_norm_sq", "901"), _restamp_sha(c)))
    add_mut("m05_kepler_energy_corrupt", lambda c: (c["kepler_pauli"]["orbits"][1].__setitem__("energy", "1/3"), _restamp_sha(c)))
    add_mut("m06_kepler_regime_flip", lambda c: (c["kepler_pauli"]["orbits"][0].__setitem__("regime", "hyperbolic"), _restamp_sha(c)))
    add_mut("m07_zero_ang_mom_radial", lambda c: (c["kepler_pauli"]["orbits"][2].__setitem__("ang_mom_norm_sq", "0"), _restamp_sha(c)))
    add_mut("m08_zero_1_over_r2_drift", lambda c: (c["kepler_pauli"]["orbits"][0].__setitem__("r4_lrl_drift_norm_sq", "0"), _restamp_sha(c)))
    add_mut("m09_wrong_1_over_r2_drift", lambda c: (c["kepler_pauli"]["orbits"][2].__setitem__("r4_lrl_drift_norm_sq", "999"), _restamp_sha(c)))
    add_mut("m10_pauli_orbital_off_by_one", lambda c: (c["kepler_pauli"]["pauli_shells"][3].__setitem__("orbital_degeneracy", 15), _restamp_sha(c)))
    add_mut("m11_pauli_spinful_factor_drop", lambda c: (c["kepler_pauli"]["pauli_shells"][2].__setitem__("spinful_degeneracy", 9), _restamp_sha(c)))
    add_mut("m12_belanger_sq_corrupt", lambda c: (c["belanger_hirota"]["hydraulic_jumps"][1].__setitem__("belanger_sq", "26"), _restamp_sha(c)))
    add_mut("m13_belanger_fr1_sq_corrupt", lambda c: (c["belanger_hirota"]["hydraulic_jumps"][2].__setitem__("fr1_sq", "5"), _restamp_sha(c)))
    add_mut("m14_belanger_cubic_loss_sign_flip", lambda c: (c["belanger_hirota"]["hydraulic_jumps"][1].__setitem__("cleared_cubic_loss", "-1"), _restamp_sha(c)))
    add_mut("m15_belanger_delta_e_corrupt", lambda c: (c["belanger_hirota"]["hydraulic_jumps"][3].__setitem__("delta_e", "1/2"), _restamp_sha(c)))
    add_mut("m16_rarefaction_marked_admissible", lambda c: (c["belanger_hirota"]["hydraulic_jumps"][4].__setitem__("admissible_expansion", True), _restamp_sha(c)))
    add_mut("m17_hirota_ratio_ge_one", lambda c: (c["belanger_hirota"]["hirota_two_soliton"][0].__setitem__("a12", "1"), _restamp_sha(c)))
    add_mut("m18_hirota_equal_wavenumbers", lambda c: (c["belanger_hirota"]["hirota_two_soliton"][1].__setitem__("k2", "2"), _restamp_sha(c)))
    add_mut("m19_hirota_ratio_formula_break", lambda c: (c["belanger_hirota"]["hirota_two_soliton"][2].__setitem__("a12", "1/5"), _restamp_sha(c)))
    add_mut("m20_wintner_trace_id_zero", lambda c: (c["wintner_wielandt"]["dimensions"][0].__setitem__("trace_identity", "0"), _restamp_sha(c)))
    add_mut("m21_wintner_fock_comm_trace_unit", lambda c: (c["wintner_wielandt"]["dimensions"][1].__setitem__("trace_fock_commutator", "3"), _restamp_sha(c)))
    add_mut("m22_wintner_boundary_defect_drop", lambda c: (c["wintner_wielandt"]["dimensions"][2].__setitem__("boundary_defect", "1"), _restamp_sha(c)))
    add_mut("m23_wintner_fock_diag_corrupt", lambda c: (c["wintner_wielandt"]["dimensions"][1].__setitem__("fock_diagonal", ["1", "1", "1"]), _restamp_sha(c)))
    add_mut("m24_unreduced_rational_token", lambda c: (c["belanger_hirota"]["hirota_two_soliton"][0].__setitem__("a12", "2/18"), _restamp_sha(c)))

    killed = 0
    survivors: list[str] = []
    for name, mutate in mutants:
        cand = copy.deepcopy(base_cert)
        mutate(cand)
        try:
            accept_certificate(cand)
            survivors.append(name)
        except (IndependentAuditError, ValueError, KeyError, TypeError):
            killed += 1

    require(killed == len(mutants) and not survivors, f"Mutants survived: {survivors}")
    return {"total_mutants": len(mutants), "killed_mutants": killed, "survivors": survivors}


def run_static_hygiene_audit(repo_root: Path) -> dict[str, int]:
    slash = chr(47)
    rx_home = re.compile(slash + "ho" + "me" + slash + r"[A-Za-z0-9._-]+")
    rx_users = re.compile(slash + "Us" + "ers" + slash + r"[A-Za-z0-9._-]+")
    rx_lean_banned = re.compile(r"\b(?:sorry|admit|axiom|native_decide)\b")

    targets = [
        repo_root / "lean" / "PhysicsConservationBraid.lean",
        repo_root / "lean" / "VerifyPhysicsConservationBraid.lean",
        repo_root / "lean" / "physics_conservation_braid_axioms.txt",
        repo_root / "tests" / "verify_physics_conservation_braid.py",
        repo_root / "tests" / "test_physics_conservation_braid_independent.py",
        repo_root / ".github" / "workflows" / "verify-physics-conservation-braid.yml",
    ]

    scanned = 0
    for p in targets:
        require(p.is_file() and not p.is_symlink(), f"Missing or symlinked target file: {p.name}")
        raw = p.read_text(encoding="utf-8")
        require("\r" not in raw, f"CRLF forbidden in {p.name}")
        require(not rx_home.search(raw) and not rx_users.search(raw), f"Host path leak in {p.name}")
        if p.suffix == ".py":
            tree = ast.parse(raw, filename=p.name)
            for node in ast.walk(tree):
                require(not isinstance(node, ast.Assert), f"Bare assert in {p.name}:{getattr(node, 'lineno', 0)}")
                if isinstance(node, ast.Constant):
                    require(not isinstance(node.value, float), f"Float literal in {p.name}:{node.lineno}")
                if p.name == "verify_physics_conservation_braid.py":
                    require(not isinstance(node, ast.Div), f"True-div (/) in {p.name}:{getattr(node, 'lineno', 0)}")
        elif p.suffix == ".lean":
            stripped = re.sub(r"/\-.*?\-/", "", raw, flags=re.DOTALL)
            stripped = re.sub(r"--[^\n]*", "", stripped)
            require(not rx_lean_banned.search(stripped), f"Banned Lean token in {p.name}")
        scanned += 1
    return {"files_audited": scanned}


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    verifier = repo_root / "tests" / "verify_physics_conservation_braid.py"
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(verifier), "--check"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=True,
    )
    cert = json.loads(proc.stdout, parse_constant=reject_float, parse_float=reject_float)
    accept_certificate(cert)
    mut_report = run_r5_mutation_suite(cert)
    hyg_report = run_static_hygiene_audit(repo_root)

    summary = {
        "status": "PASS",
        "module": "PhysicsConservationBraid",
        "certificate_sha256": cert["certificate_sha256"],
        "r5_mutation": mut_report,
        "hygiene": hyg_report,
    }
    sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
