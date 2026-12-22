"""Deterministic exact-Q certificate generator for Verge Stage-1 suites (A, B, C)."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

from verge.ef_compression import build_suite_b
from verge.lakatos import build_suite_a
from verge.reverse_math import build_suite_c


def build_stage1_certificate() -> dict:
    return {
        "schema_version": "verge-stage1-exact-q-v1",
        "oracle_discipline": "exact_Q_int_Fraction_zero_floats_zero_bare_asserts",
        "suite_a_m13_lakatos": build_suite_a(),
        "suite_b_m3_ef_compression": build_suite_b(),
        "suite_c_m9_reverse_math": build_suite_c(),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run Verge exact-Q verification suites (M13, M3+M2+M16, M9+DI-1)."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional output path for the deterministic JSON certificate.",
    )
    parser.add_argument("--with-meta-search", "--suite-d", action="store_true",
                        help="Run exact pencil and definition search after the default suites.")
    parser.add_argument("--live-m9", action="store_true",
                        help="Include Suite D and bind the suite to a fresh Lean kernel audit.")
    args = parser.parse_args(argv)

    cert = build_stage1_certificate()
    if args.with_meta_search or args.live_m9:
        from verge.meta_benchmarks import suite_d

        cert["suite_d_meta_search"] = suite_d(cert["suite_a_m13_lakatos"]["families"], args.live_m9)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    sa = cert["suite_a_m13_lakatos"]["families"]
    sb = cert["suite_b_m3_ef_compression"]
    sc = cert["suite_c_m9_reverse_math"]
    row10 = [r for r in sb["scaling"] if r["N"] == 10][0]
    row12 = [r for r in sb["scaling"] if r["N"] == 12][0]

    print("VERGE_STAGE1_CERT_GENERATED: PASS")
    for fname in ("Q_Schur", "Q_WCS", "Q_MM"):
        f = sa[fname]
        print(
            f"  [Suite A] {fname}: alpha*={f['expected_alpha_star']} "
            f"mm_steps={f['multimode_rref']['tightening_steps']} "
            f"seq_steps={f['sequential_novel']['tightening_steps']} "
            f"naive_conv={f['naive_first_only_ablation']['converged']} "
            f"dyadic24_exact={f['dyadic_bisection_24_steps']['exact_hit']}"
        )
    print(
        f"  [Suite B] N=10: Frege={row10['frege_nodes']} EF={row10['ef_total_nodes']} "
        f"DeltaK={row10['delta_k']} ratio={row10['compression_ratio_exact']} "
        f"M16_irrev={row10['m16_irrev_ratio_ef_over_frege']}"
    )
    print(
        f"  [Suite B] N=12: Frege={row12['frege_nodes']} EF={row12['ef_total_nodes']} "
        f"DeltaK={row12['delta_k']} ratio={row12['compression_ratio_exact']} "
        f"null_rand={sb['matched_null_random_defs']['strictly_negative_count']}/{sb['matched_null_random_defs']['B']} "
        f"null_asym_dK={sb['matched_null_asymmetric_targets']['delta_k']}"
    )
    print(
        f"  [Suite C] terms={len(sc['proof_terms'])} "
        f"P1_pruned={sc['proof_terms'][0]['pruned_count']} "
        f"P2_pruned={sc['proof_terms'][1]['pruned_count']} "
        f"P3_pruned={sc['proof_terms'][2]['pruned_count']} "
        f"P4_null_pruned={sc['proof_terms'][3]['pruned_count']} "
        f"DI1_caught={sc['di1_axiom_inflation_guard']['all_planted_inflations_caught']}"
    )
    if "suite_d_meta_search" in cert:
        d = cert["suite_d_meta_search"]
        print(f"  [Suite D] sharp={len(d['pencils'])} definitions={','.join(d['definitions'])} "
              f"DeltaK={d['delta_k']} blocked={d['blocked']} live_m9={args.live_m9}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
