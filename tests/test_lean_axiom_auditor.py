#!/usr/bin/env python3
"""
Stage-2 Live Lean 4 M9 Axiom, Unused-Hypothesis & Extended-Frege Auditor Test Suite.

Runs `verge.lean_axiom_auditor` sequentially (`LEAN_NUM_THREADS=1`, zero floats, zero bare asserts) on:
  1. The real `VergeCore` Pure-Init Lean library (`65/65` public + `21/21` private = `86/86 []` axioms,
     `0` unused hypotheses, `>150x` EF lemma-reuse compression).
  2. Temporary adversarial Lean 4.36.0 fixtures testing:
     - exact detection of planted dead `Prop` hypotheses (`2/2` caught, `0` false positives),
     - exact detection of planted unused value binders (`1/1` caught, `0` false positives),
     - exact detection of planted `propext` and `Classical.choice` axiom taint,
     - DI-1 axiom-inflation guard rejecting tainted candidates and admitting pure candidates.
"""

from __future__ import annotations

from contextlib import redirect_stdout
from fractions import Fraction
import io
import json
from pathlib import Path
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verge.exact import require
from verge.lean_axiom_auditor import (
    LeanMemoryLimitExceededError,
    audit_lean_library,
    check_di1_axiom_inflation,
    main as auditor_cli_main,
)


def _write_temp_lake_project(root: Path, toolchain: str, module_name: str, lean_src: str) -> None:
    (root / "lean-toolchain").write_text(toolchain.strip() + "\n", encoding="utf-8")
    (root / "lakefile.toml").write_text(
        f'name = "{module_name}"\ndefaultTargets = ["{module_name}"]\n\n[[lean_lib]]\nname = "{module_name}"\n',
        encoding="utf-8",
    )
    (root / f"{module_name}.lean").write_text(lean_src, encoding="utf-8")


def test_live_vergecore_audit(repo_root: Path) -> dict:
    report = audit_lean_library(repo_root / "lean", "VergeCore", build_first=False)
    s = report["summary"]
    ef = report["ef_compression"]

    require(s["public_theorems"] == 65, f"Expected 65 public VergeCore thms, got {s['public_theorems']}")
    require(s["private_theorems"] == 21, f"Expected 21 private VergeCore thms, got {s['private_theorems']}")
    require(s["pure_empty_axiom_theorems"] == 65, "Expected 65/65 pure empty VergeCore axioms")
    require(s["all_public_pure_empty"] is True, "VergeCore public theorems must be pure empty")
    require(s["all_user_pure_empty"] is True, "VergeCore user theorems must all be pure empty")
    require(s["axiom_union"] == [], f"Expected empty VergeCore axiom_union, got {s['axiom_union']}")
    require(s["unused_prop_hypotheses_count"] == 0, "VergeCore has unexpected unused Prop hypotheses")
    require(s["unused_value_binders_count"] == 0, "VergeCore has unexpected unused value binders")
    require(
        Fraction(ef["ef_lemma_reuse_ratio_exact"]) > Fraction(150, 1),
        f"Expected VergeCore EF reuse > 150x, got {ef['ef_lemma_reuse_ratio_exact']}",
    )
    require(
        Fraction(ef["intra_dag_sharing_ratio_exact"]) > Fraction(20, 1),
        f"Expected VergeCore intra-DAG sharing > 20x, got {ef['intra_dag_sharing_ratio_exact']}",
    )
    require(ef["tree_metrics_exact"] is True, "VergeCore default audit must keep exact tree metrics")
    require(
        report["audit_limits"]["tree_capped_theorems_count"] == 0,
        f"Unexpected tree_capped count on VergeCore: {report['audit_limits']}",
    )

    dag_rep = audit_lean_library(
        repo_root / "lean",
        "VergeCore",
        build_first=False,
        dag_only=True,
        max_memory_mib=2048,
    )
    require(
        dag_rep["ef_compression"]["ef_lemma_reuse_ratio_exact"] == ef["ef_lemma_reuse_ratio_exact"],
        "dag_only must preserve exact inter-theorem EF lemma-reuse ratio",
    )
    require(
        dag_rep["summary"]["unused_prop_hypotheses_count"] == 0
        and dag_rep["summary"]["all_user_pure_empty"] is True,
        "dag_only must preserve exact axiom and unused-hypothesis summary",
    )
    require(
        dag_rep["ef_compression"]["tree_metrics_exact"] is False
        and dag_rep["audit_limits"]["tree_capped_theorems_count"] == 86,
        f"Expected all 86 VergeCore thms capped under dag_only, got {dag_rep['audit_limits']}",
    )
    require(
        dag_rep["ef_compression"]["intra_dag_sharing_ratio_exact"] is None
        and dag_rep["ef_compression"]["intra_dag_sharing_ratio_decimal_3dp"] is None
        and Fraction(dag_rep["ef_compression"]["intra_dag_sharing_ratio_lower_bound_exact"]) == Fraction(1, 1)
        and dag_rep["ef_compression"]["ef_full_tree_vs_library_dag_exact"] is None,
        f"Capped dag_only report must mark exact tree ratios unavailable and expose lower bound: {dag_rep['ef_compression']}",
    )

    mem_caught: LeanMemoryLimitExceededError | None = None
    try:
        audit_lean_library(
            repo_root / "lean",
            "VergeCore",
            build_first=False,
            dag_only=True,
            max_memory_mib=64,
        )
    except LeanMemoryLimitExceededError as exc:
        mem_caught = exc
    require(
        mem_caught is not None and mem_caught.max_memory_mib == 64,
        "Expected max_memory_mib=64 to fire LeanMemoryLimitExceededError",
    )
    return {
        "public_theorems": s["public_theorems"],
        "private_theorems": s["private_theorems"],
        "pure_empty": f"{s['pure_empty_axiom_theorems']}/{s['public_theorems']}",
        "unused_prop_hypotheses": s["unused_prop_hypotheses_count"],
        "unused_value_binders": s["unused_value_binders_count"],
        "intra_dag_sharing": ef["intra_dag_sharing_ratio_decimal_3dp"],
        "ef_lemma_reuse": ef["ef_lemma_reuse_ratio_decimal_3dp"],
        "dag_only_ef_reuse_exact_match": True,
        "dag_only_tree_capped_count": dag_rep["audit_limits"]["tree_capped_theorems_count"],
        "low_memory_limit_error_verified": True,
    }


def test_adversarial_planted_fixtures(repo_root: Path) -> dict:
    toolchain = (repo_root / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()

    clean_src = """namespace PlantedClean

theorem add_zero_tight (n : Nat) : n + 0 = n := Nat.add_zero n

theorem eq_symm_tight (a b : Nat) (h : a = b) : b = a := h.symm

end PlantedClean
"""

    tainted_src = """namespace PlantedTainted

theorem dead_hyps_thm (n : Nat) (hDead1 : True) (hDead2 : n = n) : n + 0 = n :=
  Nat.add_zero n

theorem dead_val_thm (x y : Nat) : x = x := rfl

theorem propext_thm : (True ∧ True) = True :=
  propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

theorem choice_thm (P : Prop) : P ∨ ¬ P :=
  Classical.em P

end PlantedTainted
"""

    with tempfile.TemporaryDirectory(prefix="verge_m9_fixture_") as tmp_dir:
        tmp_path = Path(tmp_dir)
        clean_dir = tmp_path / "clean_proj"
        tainted_dir = tmp_path / "tainted_proj"
        clean_dir.mkdir()
        tainted_dir.mkdir()

        _write_temp_lake_project(clean_dir, toolchain, "PlantedClean", clean_src)
        _write_temp_lake_project(tainted_dir, toolchain, "PlantedTainted", tainted_src)

        clean_rep = audit_lean_library(clean_dir, "PlantedClean", build_first=True)
        tainted_rep = audit_lean_library(tainted_dir, "PlantedTainted", build_first=True)

    cs = clean_rep["summary"]
    require(cs["public_theorems"] == 2, "PlantedClean theorem count mismatch")
    require(cs["all_public_pure_empty"] is True, "PlantedClean must be pure []")
    require(cs["unused_prop_hypotheses_count"] == 0, "PlantedClean false positive on Prop hyps")
    require(cs["unused_value_binders_count"] == 0, "PlantedClean false positive on value binders")

    ts = tainted_rep["summary"]
    by_name = {t["name"]: t for t in tainted_rep["public_theorems"]}

    dead_hyps = by_name["PlantedTainted.dead_hyps_thm"]
    dead_prop_names = [u["name"] for u in dead_hyps["unused_prop_hypotheses"]]
    require(
        dead_prop_names == ["hDead1", "hDead2"],
        f"Expected ['hDead1', 'hDead2'] dead hyps, got {dead_prop_names}",
    )
    require(dead_hyps["unused_value_binders"] == [], "False positive on used value binder n")

    dead_val = by_name["PlantedTainted.dead_val_thm"]
    dead_val_names = [u["name"] for u in dead_val["unused_value_binders"]]
    require(dead_val_names == ["y"], f"Expected ['y'] dead value binder, got {dead_val_names}")
    require(dead_val["unused_prop_hypotheses"] == [], "False positive on Prop hyps in dead_val_thm")

    p_thm = by_name["PlantedTainted.propext_thm"]
    require(p_thm["axioms"] == ["propext"], f"Expected ['propext'], got {p_thm['axioms']}")
    require(p_thm["axiom_class"] == "propext_only", f"Unexpected class {p_thm['axiom_class']}")

    c_thm = by_name["PlantedTainted.choice_thm"]
    require("Classical.choice" in c_thm["axioms"], f"Missing Classical.choice in {c_thm['axioms']}")
    require(c_thm["axiom_class"] == "classical_choice", f"Unexpected class {c_thm['axiom_class']}")

    di1_reject = check_di1_axiom_inflation(clean_rep, tainted_rep)
    require(di1_reject["admitted"] is False, "DI-1 must reject tainted candidate")
    require(
        di1_reject["verdict"] == "AXIOM_INFLATION_DETECTED_REJECTED",
        f"Unexpected DI-1 verdict: {di1_reject['verdict']}",
    )
    require(
        "Classical.choice" in di1_reject["inflated_axioms"]
        and "propext" in di1_reject["inflated_axioms"],
        f"DI-1 missed inflated axioms: {di1_reject['inflated_axioms']}",
    )

    di1_admit = check_di1_axiom_inflation(clean_rep, clean_rep)
    require(di1_admit["admitted"] is True, "DI-1 falsely rejected pure baseline")

    return {
        "clean_fixture_false_positives": 0,
        "planted_dead_prop_hyps_caught": "2/2",
        "planted_dead_value_binders_caught": "1/1",
        "planted_propext_caught": True,
        "planted_classical_choice_caught": True,
        "di1_tainted_rejected": not di1_reject["admitted"],
        "di1_clean_admitted": di1_admit["admitted"],
        "inflated_axioms_flagged": di1_reject["inflated_axioms"],
    }


def test_bounded_tree_caps_and_exponential_dag(repo_root: Path) -> dict:
    """
    Regression test for bounded O(N) DAG multiplicity propagation & tree/RSS caps:
    constructs a small-DAG, exponential-tree-sharing proof (measured 124 DAG nodes and
    786,401 unrolled tree nodes; assertion gate `tree_n > 2^16`) and verifies:
      1. Uncapped O(N) pass computes exact exponential tree size and exact ratio cleanly.
      2. `max_tree_nodes` cap trips cleanly, keeps exact DAG nodes, marks exact tree ratio
         unavailable (`None`), and emits a named lower bound in JSON and CLI output.
      3. `max_tree_dag_nodes` cap trips cleanly with exact DAG nodes preserved.
      4. `dag_only=True` skips tree unrolling while preserving exact axioms & DAG stats.
    """
    toolchain = (repo_root / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()

    lines = [
        "namespace ExpSharingDag",
        "",
        "def pairDup {α : Type} (x : α) : α × α := (x, x)",
        "",
        "theorem exp_shared_proof : (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (pairDup (0 : Nat))))))))))))))))).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 = 0 := rfl",
        "",
        "end ExpSharingDag",
        "",
    ]
    exp_src = "\n".join(lines)

    with tempfile.TemporaryDirectory(prefix="verge_m9_expdag_") as tmp_dir:
        exp_dir = Path(tmp_dir) / "exp_proj"
        exp_dir.mkdir()
        _write_temp_lake_project(exp_dir, toolchain, "ExpSharingDag", exp_src)

        exact_rep = audit_lean_library(exp_dir, "ExpSharingDag", build_first=True)
        cap_tree_rep = audit_lean_library(
            exp_dir, "ExpSharingDag", build_first=False, max_tree_nodes=10_000
        )
        cap_dag_rep = audit_lean_library(
            exp_dir, "ExpSharingDag", build_first=False, max_tree_dag_nodes=10
        )
        dag_only_rep = audit_lean_library(
            exp_dir, "ExpSharingDag", build_first=False, dag_only=True
        )

        exact_buf = io.StringIO()
        with redirect_stdout(exact_buf):
            rc_exact = auditor_cli_main(["--project", str(exp_dir), "--module", "ExpSharingDag"])
        exact_cli_out = exact_buf.getvalue()

        capped_buf = io.StringIO()
        with redirect_stdout(capped_buf):
            rc_capped = auditor_cli_main(
                ["--project", str(exp_dir), "--module", "ExpSharingDag", "--max-tree-nodes", "10000"]
            )
        capped_cli_out = capped_buf.getvalue()

    require(rc_exact == 0 and "intra_dag=" in exact_cli_out and "(capped)" not in exact_cli_out, f"Unexpected uncapped CLI output: {exact_cli_out}")
    require(
        rc_capped == 0 and "intra_dag_lower_bound>=" in capped_cli_out and "(capped)" in capped_cli_out and "intra_dag=" not in capped_cli_out,
        f"Capped CLI output must print lower bound rather than exact ratio: {capped_cli_out}",
    )

    thm_exact = exact_rep["public_theorems"][0]
    dag_n = int(thm_exact["expr_dag_nodes"])
    tree_n = int(thm_exact["expr_tree_nodes"])
    require(dag_n > 20 and dag_n < 1000, f"Unexpected exponential DAG node count: {dag_n}")
    require(tree_n > (1 << 16), f"Expected exponential tree_nodes > 2^16, got {tree_n}")
    require(thm_exact["tree_capped"] is False, "Default uncapped exponential DAG should not cap")
    require(exact_rep["summary"]["all_user_pure_empty"] is True, "ExpSharingDag must be [] axioms")
    require(
        exact_rep["ef_compression"]["intra_dag_sharing_ratio_exact"] is not None,
        "Uncapped report must emit exact intra-DAG ratio",
    )

    thm_cap_tree = cap_tree_rep["public_theorems"][0]
    require(
        thm_cap_tree["tree_capped"] is True and thm_cap_tree["tree_cap_reason"] == "max_tree_nodes",
        f"Expected max_tree_nodes cap, got {thm_cap_tree}",
    )
    require(int(thm_cap_tree["expr_dag_nodes"]) == dag_n, "max_tree_nodes must preserve exact dag_nodes")
    require(cap_tree_rep["ef_compression"]["tree_metrics_exact"] is False, "tree_metrics_exact must be False")
    require(
        cap_tree_rep["ef_compression"]["intra_dag_sharing_ratio_exact"] is None
        and cap_tree_rep["ef_compression"]["intra_dag_sharing_ratio_decimal_3dp"] is None
        and Fraction(cap_tree_rep["ef_compression"]["intra_dag_sharing_ratio_lower_bound_exact"]) == Fraction(1, 1),
        f"Capped report must emit null exact ratio and named lower bound: {cap_tree_rep['ef_compression']}",
    )

    thm_cap_dag = cap_dag_rep["public_theorems"][0]
    require(
        thm_cap_dag["tree_capped"] is True and thm_cap_dag["tree_cap_reason"] == "max_tree_dag_nodes",
        f"Expected max_tree_dag_nodes cap, got {thm_cap_dag}",
    )
    require(int(thm_cap_dag["expr_dag_nodes"]) == dag_n, "max_tree_dag_nodes must preserve exact dag_nodes")
    require(
        cap_dag_rep["ef_compression"]["intra_dag_sharing_ratio_exact"] is None
        and Fraction(cap_dag_rep["ef_compression"]["intra_dag_sharing_ratio_lower_bound_exact"]) == Fraction(1, 1),
        "max_tree_dag_nodes capped report must emit lower bound and null exact ratio",
    )

    thm_dag_only = dag_only_rep["public_theorems"][0]
    require(
        thm_dag_only["tree_capped"] is True and thm_dag_only["tree_cap_reason"] == "dag_only",
        f"Expected dag_only cap, got {thm_dag_only}",
    )
    require(int(thm_dag_only["expr_dag_nodes"]) == dag_n, "dag_only must preserve exact dag_nodes")

    return {
        "exp_dag_nodes": dag_n,
        "exp_tree_nodes_exact": str(tree_n),
        "max_tree_nodes_cap_triggered": True,
        "max_tree_dag_nodes_cap_triggered": True,
        "dag_only_cap_triggered": True,
        "dag_nodes_preserved_across_all_modes": True,
        "capped_json_and_cli_lower_bound_verified": True,
    }


def main() -> int:
    verge_res = test_live_vergecore_audit(REPO_ROOT)
    adv_res = test_adversarial_planted_fixtures(REPO_ROOT)
    cap_res = test_bounded_tree_caps_and_exponential_dag(REPO_ROOT)
    print(
        json.dumps(
            {
                "verdict": "PASS",
                "vergecore_live_audit": verge_res,
                "adversarial_fixtures": adv_res,
                "bounded_rss_cap_regression": cap_res,
            },
            sort_keys=True,
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
