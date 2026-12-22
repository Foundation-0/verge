"""Native exact targets for the optional search suite."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from verge import ef_compression as ef
from verge.exact import frac_str, require
from verge.lakatos import exact_psd_or_refute_all, pencil_mat, quad_eval, rref_basis
from verge.meta_search import (
    FINITE_LAYER,
    MONOTONE_PENCIL,
    OracleFeedback,
    SearchManifest,
    search,
)


class Pencil:
    """Find a sharp rational threshold. Solve the kernel equations after tightening."""

    alpha0 = Q(0)
    size = 0

    def __init__(self, family):
        self.A, self.C = ([[Q(x) for x in row] for row in family[k]] for k in ("A", "C"))

    def sharp_ray(self, alpha):
        rows = rref_basis(pencil_mat(self.A, self.C, alpha))
        pivots = [next(i for i, v in enumerate(row) if v) for row in rows]
        for j in range(len(self.A)):
            if j not in pivots:
                ray = [Q(int(i == j)) for i in range(len(self.A))]
                for i, row in zip(pivots, rows):
                    ray[i] = -row[j] / row[i]
                if quad_eval(self.A, ray) > 0:
                    return ray
        return None

    def steps_at(self, alpha, ray):
        status, terms = exact_psd_or_refute_all(pencil_mat(self.A, self.C, alpha))
        require(status == "CERTIFIED", "no SOS")
        return [{"rule": "SHARP_SOS", "alpha": alpha, "ray": ray, "terms": terms}]

    def verify_independent(self, payload):
        (step,) = payload["steps"]
        if set(step) != {"rule", "alpha", "ray", "terms"} or step["rule"] != "SHARP_SOS":
            return False
        v, terms, alpha = step["ray"], step["terms"], step["alpha"]
        n = len(self.A)
        if len(v) != n or any(d <= 0 or len(e) != n for d, e in terms):
            return False
        slope = residual = Q(0)
        for i, j in product(range(n), repeat=2):
            entry = alpha * self.A[i][j] + self.C[i][j]
            if entry != sum(d * e[i] * e[j] for d, e in terms):
                return False
            slope += v[i] * v[j] * self.A[i][j]
            residual += v[i] * v[j] * entry
        return slope > 0 and residual == 0


class RecipeBank:
    """Each slot offers a symmetric definition, an asymmetric truncation or a stronger rule."""

    names = ("p1", "p2", "e2", "Delta_2")
    choices = tuple(product(range(3), repeat=4))
    size = len(choices)

    def __init__(self, n=5):
        require(n >= 3, "need at least three variables")
        self.n = n
        self.targets = ef.ground_target_polys(n)

    def certificate(self, i):
        return [
            {"rule": "Classical.choice" if variant == 2 else name, "slot": j, "variant": variant}
            for j, (name, variant) in enumerate(zip(self.names, self.choices[i]))
        ]

    def evaluate(self, i):
        xs = [ef.p_var(j) for j in range(self.n)]
        p = []
        for j, variant in enumerate(self.choices[i]):
            if j < 2:
                body = {}
                for x in xs[:2] if variant == 1 else xs:
                    body = ef.p_add(body, x if j == 0 else ef.p_mul(x, x))
            elif j == 2:
                body = ef.p_scale(Q(1, 2), ef.p_sub(ef.p_mul(p[0], p[0]), p[1]))
            else:
                body = ef.p_sub(ef.p_scale(Q(self.n), p[1]), ef.p_mul(p[0], p[0]))
            if variant == 1 and j >= 2:
                body = ef.p_sub(body, ef.p_mul(xs[0], xs[1]))
            if not ef.is_sn_invariant(body, self.n):
                return OracleFeedback(1, refutation_witness=j)
            p.append(body)
        return OracleFeedback(
            sum(
                a != b
                for a, b in zip(
                    (
                        p[3],
                        ef.p_scale(Q(2), p[2]),
                        p[3],
                        ef.p_mul(p[1], p[1]),
                        ef.p_scale(Q(4 * self.n), p[1]),
                        ef.p_scale(Q(2), ef.p_mul(p[1], p[3])),
                    ),
                    self.targets.values(),
                )
            )
        )

    def compression(self):
        targets = ef.ground_target_polys(self.n)
        return (
            ef.build_frege_dag(self.n, targets)["total_nodes"]
            - ef.build_ef_quotient_dag(self.n, targets)["total_nodes"]
        )

    def verify_independent(self, payload):
        # The four permitted instructions expand to the existing full quotient DAG.
        expected = [{"rule": name, "slot": j, "variant": 0} for j, name in enumerate(self.names)]
        return payload["steps"] == expected and self.compression() > 0


def live_context():
    """Fixed axiom ceilings and binder counts, independent of the library under test."""
    counts = {
        "VergeCore.ef_delta_k_pos_iff": 1,
        "VergeCore.lakatos_schur_sharp_dichotomy": 3,
        "VergeCore.lakatos_rayleigh_tighten_no_overshoot": 6,
        "VergeCore.m9_weakest_theory_sound": 1,
        "VergeCore.meta_firewall_soundness_invariance": 6,
    }
    baseline = {
        "root_module": "VergeCore",
        "summary": {"axiom_union": [], "total_user_theorems": len(counts)},
        "public_theorems": [{"name": name, "axioms": []} for name in counts],
    }
    return {
        "project_dir": Path(__file__).resolve().parents[1] / "lean",
        "module": "VergeCore",
        "base_report": baseline,
        "binders": counts.pop("VergeCore.ef_delta_k_pos_iff"),
        "other_goals": counts,
    }


def suite_d(families, live=False):
    results = {}
    for name, family in families.items():
        goal = "lakatos_schur_sharp_dichotomy" if name == "Q_Schur" else "lakatos_rayleigh_tighten_no_overshoot"
        m = SearchManifest(name, MONOTONE_PENCIL, 12, 0, frozenset({"SHARP_SOS"}), "VergeCore." + goal)
        r = search(m, Pencil(family))
        require(r.admitted, f"pencil failed: {name}")
        alpha = frac_str(r.payload["steps"][0]["alpha"])
        require(alpha == family["expected_alpha_star"], "threshold mismatch")
        results[name] = {
            "alpha": alpha,
            "evals": r.evals_used,
            "payload_sha256": r.payload_sha256,
            "manifest_sha256": r.manifest_sha256,
        }
    bank = RecipeBank()
    m = SearchManifest(
        "EF5",
        FINITE_LAYER,
        bank.size,
        0,
        frozenset(bank.names),
        "VergeCore.ef_delta_k_pos_iff",
        require_live_m9=live,
    )
    r = search(m, bank, live_context() if live else None)
    require(r.admitted, "quotient replay or live Lean binding failed")
    return {
        "pencils": results,
        "definitions": list(bank.names),
        "delta_k": bank.compression(),
        "evals": r.evals_used,
        "blocked": r.blocked,
        "payload_sha256": r.payload_sha256,
        "manifest_sha256": r.manifest_sha256,
        "live_audit": r.m9_report,
    }
