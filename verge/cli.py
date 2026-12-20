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
    args = parser.parse_args(argv)

    cert = build_stage1_certificate()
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
    for row in (row10, row12):
        print(
            f"  [Suite B] N={row['N']}: nodes tree={row['tree_nodes']} shared={row['shared_nodes']} "
            f"bank={row['bank_nodes']} tree/bank={row['ratio_tree_over_bank']} "
            f"shared/bank={row['ratio_shared_over_bank']}"
        )
    print(
        f"  [Suite B] controls N={sb['random_bank_null']['N']}: random banks dK_shared "
        f"<0/=0/>0={sb['random_bank_null']['delta_k_shared_counts']['negative']}/"
        f"{sb['random_bank_null']['delta_k_shared_counts']['zero']}/"
        f"{sb['random_bank_null']['delta_k_shared_counts']['positive']} "
        f"asym dK tree/shared/tree-vs-shared={sb['asymmetric_target_control']['delta_k_tree']}/"
        f"{sb['asymmetric_target_control']['delta_k_shared']}/"
        f"{sb['asymmetric_target_control']['delta_k_tree_baseline_vs_shared_bank']} "
        f"split_bank={min(sb['split_bank_control']['with_bank_shared_nodes'], sb['split_bank_control']['hand_written_shared_nodes'])}"
        f" vs power_sum_bank={sb['split_bank_control']['power_sum_bank_nodes']}"
    )
    print(
        f"  [Suite C] terms={len(sc['proof_terms'])} "
        f"P1_pruned={sc['proof_terms'][0]['pruned_count']} "
        f"P2_pruned={sc['proof_terms'][1]['pruned_count']} "
        f"P3_pruned={sc['proof_terms'][2]['pruned_count']} "
        f"P4_null_pruned={sc['proof_terms'][3]['pruned_count']} "
        f"DI1_caught={sc['di1_axiom_inflation_guard']['all_planted_inflations_caught']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
