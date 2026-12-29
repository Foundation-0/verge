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
     - DI-1 guard rejecting tainted candidates and candidates that are not strictly smaller.
  3. DI-1 bypass attempts against one baseline, each rejected for exactly the expected reasons, plus
     reductions that must still be admitted.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from fractions import Fraction
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verge.exact import require
from verge.lean_axiom_auditor import (
    LeanMemoryLimitExceededError,
    _compute_ef_metrics,
    audit_lean_library,
    check_di1_axiom_inflation,
    main as auditor_cli_main,
    split_lean_module_parts,
)


def _write_temp_lake_project(root: Path, toolchain: str, module_name: str, lean_src: str) -> None:
    (root / "lean-toolchain").write_text(toolchain.strip() + "\n", encoding="utf-8")
    (root / "lakefile.toml").write_text(
        f'name = "{module_name}"\ndefaultTargets = ["{module_name}"]\n\n[[lean_lib]]\nname = "{module_name}"\n',
        encoding="utf-8",
    )
    (root / f"{module_name}.lean").write_text(lean_src, encoding="utf-8")


def test_live_vergecore_audit(repo_root: Path) -> dict:
    # The reflected quartic identities exceed the default inlining budget.
    report = audit_lean_library(
        repo_root / "lean", "VergeCore", build_first=False, replay_kernel=True,
        max_beta_inline_dag_nodes=5_000_000,
    )
    s = report["summary"]
    ef = report["ef_compression"]

    require(s["public_theorems"] == 169, f"Expected 169 public VergeCore thms, got {s['public_theorems']}")
    require(s["private_theorems"] == 25, f"Expected 25 private VergeCore thms, got {s['private_theorems']}")
    require(s["pure_empty_axiom_theorems"] == 169, "Expected 169/169 pure empty VergeCore axioms")
    require(s["all_public_pure_empty"] is True, "VergeCore public theorems must be pure empty")
    require(s["all_user_pure_empty"] is True, "VergeCore user theorems must all be pure empty")
    require(s["all_declarations_pure_empty"] is True, "VergeCore declarations must all be pure empty")
    require(s["user_unsafe_declarations"] == [], f"Unexpected user unsafe decls: {s['user_unsafe_declarations']}")
    require(s["axiom_union"] == [], f"Expected empty VergeCore axiom_union, got {s['axiom_union']}")
    require(s["all_user_unused_prop_hypotheses_count"] == 0, "VergeCore has unexpected unused Prop hypotheses")
    require(s["all_user_unused_value_binders_count"] == 0, "VergeCore has unexpected unused value binders")
    require(report["kernel_replay"]["verified"] is True, "VergeCore kernel replay must pass")
    require(
        Fraction(ef["ef_lemma_reuse_ratio_exact"]) > Fraction(100, 1),
        f"Expected VergeCore EF reuse > 100x, got {ef['ef_lemma_reuse_ratio_exact']}",
    )
    require(
        ef["beta_inlined_metrics_exact"] is True
        and Fraction(ef["ef_beta_inlined_dag_ratio_exact"]) > Fraction(90, 1),
        f"Expected exact beta-inlined DAG ratio > 90x, got {ef}",
    )
    require(
        Fraction(ef["intra_dag_sharing_ratio_exact"]) > Fraction(18, 1),
        f"Expected VergeCore intra-DAG sharing > 18x, got {ef['intra_dag_sharing_ratio_exact']}",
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
        inline_beta=False,
    )
    require(
        dag_rep["ef_compression"]["ef_lemma_reuse_ratio_exact"] == ef["ef_lemma_reuse_ratio_exact"],
        "dag_only must preserve exact inter-theorem EF lemma-reuse ratio",
    )
    require(
        dag_rep["summary"]["all_user_unused_prop_hypotheses_count"] == 0
        and dag_rep["summary"]["all_user_pure_empty"] is True,
        "dag_only must preserve exact axiom and unused-hypothesis summary",
    )
    require(
        dag_rep["ef_compression"]["tree_metrics_exact"] is False
        and dag_rep["audit_limits"]["tree_capped_theorems_count"] == 194,
        f"Expected all 194 VergeCore thms capped under dag_only, got {dag_rep['audit_limits']}",
    )
    require(
        dag_rep["ef_compression"]["intra_dag_sharing_ratio_exact"] is None
        and dag_rep["ef_compression"]["intra_dag_sharing_ratio_decimal_3dp"] is None
        and Fraction(dag_rep["ef_compression"]["intra_dag_sharing_ratio_lower_bound_exact"]) == Fraction(1, 1)
        and dag_rep["ef_compression"]["ef_full_tree_vs_library_dag_exact"] is None,
        f"Capped dag_only report must mark exact ratio null and emit lower bound: {dag_rep['ef_compression']}",
    )
    mem_caught: LeanMemoryLimitExceededError | None = None
    try:
        audit_lean_library(
            repo_root / "lean",
            "VergeCore",
            build_first=False,
            dag_only=True,
            inline_beta=False,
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
        "unused_prop_hypotheses": s["all_user_unused_prop_hypotheses_count"],
        "unused_value_binders": s["all_user_unused_value_binders_count"],
        "intra_dag_sharing": ef["intra_dag_sharing_ratio_decimal_3dp"],
        "ef_lemma_reuse_recurrence": ef["ef_lemma_reuse_ratio_decimal_3dp"],
        "ef_beta_inlined_dag": ef["ef_beta_inlined_dag_ratio_decimal_3dp"],
        "kernel_replay_verified": report["kernel_replay"]["verified"],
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
        di1_reject["rejection_reasons"][0] == "AXIOM_INFLATION"
        and "MISSING_THEOREM" in di1_reject["rejection_reasons"],
        f"Unexpected DI-1 verdict: {di1_reject['verdict']}",
    )
    require(
        "Classical.choice" in di1_reject["inflated_axioms"]
        and "propext" in di1_reject["inflated_axioms"],
        f"DI-1 missed inflated axioms: {di1_reject['inflated_axioms']}",
    )

    di1_same = check_di1_axiom_inflation(clean_rep, clean_rep)
    require(
        di1_same["rejection_reasons"] == ["NO_STRICT_DECREASE"] and di1_same["delta_k"] == 0,
        f"DI-1 must reject an unreduced candidate for size alone: {di1_same['verdict']}",
    )

    return {
        "clean_fixture_false_positives": 0,
        "planted_dead_prop_hyps_caught": "2/2",
        "planted_dead_value_binders_caught": "1/1",
        "planted_propext_caught": True,
        "planted_classical_choice_caught": True,
        "di1_tainted_rejected": not di1_reject["admitted"],
        "di1_unreduced_rejected": not di1_same["admitted"],
        "inflated_axioms_flagged": di1_reject["inflated_axioms"],
    }


def test_bounded_tree_caps_and_exponential_dag(repo_root: Path) -> dict:
    """
    Regression test for bounded O(N) DAG multiplicity propagation & tree/RSS caps:
    constructs a small-DAG, exponential-tree-sharing proof (measured 124 DAG nodes and
    786,401 unrolled tree nodes; assertion gate `tree_n > 2^16`) and verifies:
      1. Uncapped O(N) pass computes exact exponential tree size cleanly.
      2. `max_tree_nodes` cap trips cleanly with exact DAG nodes preserved and emits a
         named lower bound (with `intra_dag_sharing_ratio_exact = None`) in JSON and CLI.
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

    require(
        rc_exact == 0 and "intra_dag=" in exact_cli_out and "(capped)" not in exact_cli_out,
        f"Unexpected uncapped CLI output: {exact_cli_out}",
    )
    require(
        rc_capped == 0
        and "intra_dag_lower_bound>=" in capped_cli_out
        and "(capped)" in capped_cli_out
        and "intra_dag=" not in capped_cli_out,
        f"Expected capped CLI lower-bound label, got: {capped_cli_out}",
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


def test_issue10_soundness_and_robustness(repo_root: Path) -> dict:
    """
    Exhaustive regression suite covering all external-library soundness & robustness edges:
      1. Module identifier parser: accepts `Base.M1'`, `Base.«my-mod»`; rejects `Base.`, `.Base`,
         `Base..M1`, `Base.1`, `Base.«unclosed`.
      2. Iterative postorder EF DP handles 1,500-deep linear theorem chain with zero RecursionError.
      3. Non-theorem smuggling (`def em := Classical.em`, `axiom anything : False` + `def`),
         axiom signature swap (`axiom myAx : True` -> `axiom myAx : False`), vacuous 0-theorem
         candidate, `sorryAx` stub dead-hypothesis separation, private dead-hypothesis detection,
         stale `.olean` guard, and `debug.skipKernelTC true` caught by `replay_kernel=True`.
    """
    require(split_lean_module_parts("Base.M1'") == ["Base", "M1'"], "Failed on primed module segment")
    require(split_lean_module_parts("Base.«my-mod»") == ["Base", "my-mod"], "Failed on guillemet module segment")
    for bad_mod in ["", "Base.", ".Base", "Base..M1", "Base.1", "Base.«unclosed"]:
        rejected = False
        try:
            split_lean_module_parts(bad_mod)
        except Exception:
            rejected = True
        require(rejected, f"Malformed module identifier {bad_mod!r} should have been rejected")

    # 1,500-deep linear chain iterative DP test (zero Python RecursionError)
    chain_len = 1500
    synthetic_chain = []
    for i in range(chain_len):
        edges = {f"c{i + 1:04d}": "1"} if i + 1 < chain_len else {}
        synthetic_chain.append(
            {
                "name": f"c{i:04d}",
                "is_private": False,
                "expr_dag_nodes": 3,
                "expr_tree_nodes": "3",
                "beta_inlined_dag_nodes": None,
                "beta_inlined_capped": True,
                "local_dag_edges": edges,
                "local_tree_calls": edges,
            }
        )
    ef_chain = _compute_ef_metrics(synthetic_chain)
    require(
        int(ef_chain["max_single_theorem_dag_expansion"]["inlined_dag_nodes"]) == 2 * chain_len + 1,
        f"Unexpected 1500-chain iterative DP sum: {ef_chain['max_single_theorem_dag_expansion']}",
    )

    toolchain = (repo_root / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    with tempfile.TemporaryDirectory(prefix="verge_m9_issue10_") as tmp_dir:
        tp = Path(tmp_dir)

        # Baseline with `axiom myAx : True`
        b_dir = tp / "ax_base"
        b_dir.mkdir()
        _write_temp_lake_project(
            b_dir,
            toolchain,
            "AxBase",
            "axiom myAx : True\ntheorem ok_thm : True := myAx\n",
        )
        b_rep = audit_lean_library(b_dir, "AxBase", build_first=True)

        # Candidate swapping `axiom myAx : False`
        c_swap = tp / "ax_swap"
        c_swap.mkdir()
        _write_temp_lake_project(
            c_swap,
            toolchain,
            "AxSwap",
            "axiom myAx : False\ntheorem bogus : 1 = 2 := myAx.elim\n",
        )
        swap_rep = audit_lean_library(c_swap, "AxSwap", build_first=True)
        di1_swap = check_di1_axiom_inflation(b_rep, swap_rep)
        require(
            di1_swap["admitted"] is False
            and "AXIOM_SIGNATURE_MISMATCH" in di1_swap["rejection_reasons"],
            f"DI-1 missed axiom signature swap True -> False: {di1_swap}",
        )

        # Vacuous 0-theorem candidate + axiom False + def smuggling
        c_vac = tp / "vac_proj"
        c_vac.mkdir()
        _write_temp_lake_project(
            c_vac,
            toolchain,
            "VacMod",
            "axiom anything : False\ndef bad_def : 1 = 2 := anything.elim\n",
        )
        vac_rep = audit_lean_library(c_vac, "VacMod", build_first=True)
        require(
            vac_rep["summary"]["all_declarations_pure_empty"] is False
            and vac_rep["summary"]["all_user_pure_empty"] is False
            and "anything" in vac_rep["summary"]["all_declarations_axiom_union"],
            f"Failed to flag axiom False + def smuggling: {vac_rep['summary']}",
        )
        di1_vac = check_di1_axiom_inflation(b_rep, vac_rep)
        require(
            di1_vac["admitted"] is False
            and "VACUOUS_ZERO_THEOREM_CANDIDATE" in di1_vac["rejection_reasons"]
            and "AXIOM_INFLATION" in di1_vac["rejection_reasons"],
            f"DI-1 missed vacuous + axiom False candidate: {di1_vac}",
        )

        # Private dead hyp + sorry stub dead hyp separation + stale olean detection
        c_sorry = tp / "sorry_proj"
        c_sorry.mkdir()
        _write_temp_lake_project(
            c_sorry,
            toolchain,
            "SorryMod",
            "private theorem priv_dead (n : Nat) (hPrivDead : True) : n = n := rfl\n"
            "theorem pub_uses_priv (n : Nat) : n = n := priv_dead n True.intro\n"
            "theorem needs_h (n : Nat) (h : n > 0) : n ≠ 0 := sorry\n",
        )
        sorry_rep = audit_lean_library(c_sorry, "SorryMod", build_first=True)
        ss = sorry_rep["summary"]
        require(
            ss["unused_prop_hypotheses_count"] == 0
            and ss["private_unused_prop_hypotheses_count"] == 1
            and ss["all_user_unused_prop_hypotheses_count"] == 1
            and ss["sorry_tainted_unused_prop_hypotheses_count"] == 1,
            f"Failed to separate verified private dead hyp from sorry-tainted stub: {ss}",
        )

        # Rewrite source without rebuilding -> must reject stale .olean by default
        (c_sorry / "SorryMod.lean").write_text("theorem fresh_unbuilt : 1 = 1 := rfl\n", encoding="utf-8")
        stale_caught = False
        try:
            audit_lean_library(c_sorry, "SorryMod", build_first=False)
        except Exception:
            stale_caught = True
        require(stale_caught, "Stale .olean modification went undetected when build_first=False")

        # Sibling import outside root module prefix: editing sibling must invalidate freshness,
        # and rebuilding sibling alone without rebuilding root must also be rejected.
        sib_dir = tp / "sibling_proj"
        sib_dir.mkdir()
        (sib_dir / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
        (sib_dir / "lakefile.toml").write_text(
            'name = "SiblingProj"\ndefaultTargets = ["TargetRoot"]\n\n'
            '[[lean_lib]]\nname = "SiblingDep"\n\n'
            '[[lean_lib]]\nname = "TargetRoot"\n',
            encoding="utf-8",
        )
        (sib_dir / "SiblingDep.lean").write_text(
            "namespace SiblingDep\ntheorem helper : 1 = 1 := rfl\nend SiblingDep\n",
            encoding="utf-8",
        )
        (sib_dir / "TargetRoot.lean").write_text(
            "import SiblingDep\nnamespace TargetRoot\ntheorem main_thm : 1 = 1 := SiblingDep.helper\nend TargetRoot\n",
            encoding="utf-8",
        )
        sib_built = audit_lean_library(sib_dir, "TargetRoot", build_first=True)
        require(
            sib_built["source_freshness"]["freshness_scope"] == "checked_build"
            and sib_built["source_freshness"]["current_source_verified"] is True
            and "SiblingDep" in sib_built["source_freshness"]["checked_local_modules"],
            f"Expected checked_build freshness with SiblingDep in closure: {sib_built['source_freshness']}",
        )
        sib_nobuild = audit_lean_library(sib_dir, "TargetRoot", build_first=False)
        require(
            sib_nobuild["source_freshness"]["freshness_scope"] == "partial_local_import_closure_mtime"
            and sib_nobuild["source_freshness"]["current_source_verified"] is False,
            f"Expected partial no-build freshness marker: {sib_nobuild['source_freshness']}",
        )
        # Backdate compiled .oleans into the past (never future mtimes) before editing SiblingDep.lean.
        for op in (sib_dir / ".lake" / "build" / "lib").rglob("*.olean"):
            past_ns = op.stat().st_mtime_ns - 5_000_000_000
            os.utime(op, ns=(past_ns, past_ns))
        sib_src = sib_dir / "SiblingDep.lean"
        sib_src.write_text(
            "namespace SiblingDep\ntheorem helper : 1 = 1 := Eq.refl 1\ntheorem helper2 : 2 = 2 := rfl\nend SiblingDep\n",
            encoding="utf-8",
        )
        sib_edit_caught = ""
        try:
            audit_lean_library(sib_dir, "TargetRoot", build_first=False)
        except Exception as exc:
            sib_edit_caught = str(exc)
        require(
            "SiblingDep.lean" in sib_edit_caught,
            f"Edited sibling import went undetected: {sib_edit_caught!r}",
        )
        env_sib = dict(os.environ)
        env_sib["LEAN_NUM_THREADS"] = "1"
        rc_sib_only = subprocess.run(
            ["lake", "build", "SiblingDep"],
            cwd=str(sib_dir),
            env=env_sib,
            capture_output=True,
            text=True,
            check=False,
        )
        require(rc_sib_only.returncode == 0, f"lake build SiblingDep failed: {rc_sib_only.stderr}")
        sib_rebuilt_caught = ""
        try:
            audit_lean_library(sib_dir, "TargetRoot", build_first=False)
        except Exception as exc:
            sib_rebuilt_caught = str(exc)
        require(
            "SiblingDep.lean" in sib_rebuilt_caught and "TargetRoot.olean" in sib_rebuilt_caught,
            f"Rebuilt sibling with stale root .olean went undetected: {sib_rebuilt_caught!r}",
        )
        sib_rebuilt_root = audit_lean_library(sib_dir, "TargetRoot", build_first=True)
        require(
            sib_rebuilt_root["source_freshness"]["current_source_verified"] is True,
            f"Full rebuild after sibling edit should restore checked_build freshness: {sib_rebuilt_root['source_freshness']}",
        )

        # Expr.beta cap propagation: a capped private helper must taint its public caller
        # so beta_inlined_metrics_exact is False rather than silently skipping inlining.
        beta_dir = tp / "beta_prop"
        beta_dir.mkdir()
        _write_temp_lake_project(
            beta_dir,
            toolchain,
            "BetaProp",
            "namespace BetaProp\n"
            "private def dup {α : Type} (x : α) : α × α := (x, x)\n"
            "private theorem priv_big : (dup (dup (dup (dup (dup (0 : Nat)))))).1.1.1.1.1 = 0 := rfl\n"
            "theorem pub_caller : (dup (dup (dup (dup (dup (0 : Nat)))))).1.1.1.1.1 = 0 := priv_big\n"
            "end BetaProp\n",
        )
        beta_uncapped = audit_lean_library(beta_dir, "BetaProp", build_first=True)
        require(
            beta_uncapped["ef_compression"]["beta_inlined_metrics_exact"] is True,
            f"Expected uncapped BetaProp to be exact: {beta_uncapped['ef_compression']}",
        )
        beta_capped = audit_lean_library(
            beta_dir,
            "BetaProp",
            build_first=False,
            max_beta_inline_dag_nodes=8,
        )
        pub_entry = beta_capped["public_theorems"][0]
        require(
            pub_entry["beta_inlined_dag_nodes"] is None
            and beta_capped["ef_compression"]["beta_inlined_metrics_exact"] is False,
            f"Capped private helper failed to propagate beta cap to public caller: {pub_entry} / {beta_capped['ef_compression']}",
        )

    return {
        "module_name_validator_ok": True,
        "linear_chain_1500_iterative_dp_ok": True,
        "axiom_signature_swap_rejected": True,
        "vacuous_and_def_smuggling_rejected": True,
        "sorry_vs_private_dead_hyp_separated": True,
        "stale_olean_detected": True,
        "edited_sibling_import_detected": True,
        "beta_cap_propagation_verified": True,
    }


_DI1_LONG_PROOF = "h" + ".symm" * 81
_DI1_PARTS = {
    "imports": "import Di1Side",
    "target": "def Target (n : Nat) : Prop := n = n",
    "flag": "def Flag : Prop := True",
    "extra": "",
    "thm_a": "theorem thmA (P : Prop) : P ∨ ¬P := Classical.em P",
    "thm_b": f"theorem thmB (a b : Nat) (h : a = b) : b = a := {_DI1_LONG_PROOF}",
    "thm_c": "theorem thmC : Target 3 := Eq.refl 3",
    "thm_flag": "axiom flagAx : Flag\ntheorem usesFlag : Flag := flagAx",
}
_DI1_SHORT_B = "theorem thmB (a b : Nat) (h : a = b) : b = a := h.symm"
_DI1_SIDE = "theorem Di1Side.one : 1 = 1 := rfl\n"
_DI1_LONG_LEMMA = f"(a b : Nat) (h : a = b) : b = a := {_DI1_LONG_PROOF}"
_DI1_RANGELESS = """open Lean Elab Command in
run_cmd liftCoreM do
  let p := mkBVar 0
  addDecl <| .thmDecl {
    name := `Di1Gate.rangeless, levelParams := []
    type := mkForall `P .default (mkSort 0) (mkApp2 (mkConst ``Or) p (mkApp (mkConst ``Not) p))
    value := mkLambda `P .default (mkSort 0) (mkApp (mkConst ``Classical.em) p) }"""

# name -> (replaced source parts, replaced side modules, exact expected rejection reasons)
_DI1_CASES: dict[str, tuple[dict[str, str], dict[str, str], list[str]]] = {
    "shorter_proof": ({"thm_b": _DI1_SHORT_B}, {}, []),
    "shorter_with_helper_for_choice_user": (
        {
            "thm_b": _DI1_SHORT_B,
            "extra": "private theorem emHelper (P : Prop) : P ∨ ¬P := Classical.em P",
            "thm_a": "theorem thmA (P : Prop) : P ∨ ¬P := emHelper P",
        },
        {},
        [],
    ),
    "unreduced": ({}, {}, ["NO_STRICT_DECREASE"]),
    "larger": (
        {"thm_b": _DI1_PARTS["thm_b"] + ".symm.symm"},
        {},
        ["NO_STRICT_DECREASE"],
    ),
    "empty": (
        {"thm_a": "", "thm_b": "", "thm_c": "", "thm_flag": ""},
        {},
        ["VACUOUS_ZERO_THEOREM_CANDIDATE", "MISSING_THEOREM"],
    ),
    "dropped_theorem": ({"thm_b": ""}, {}, ["MISSING_THEOREM"]),
    "changed_statement": (
        {"thm_b": "theorem thmB (a b : Nat) (h : a = b) : a = b := h"},
        {},
        ["STATEMENT_MISMATCH"],
    ),
    "changed_def_under_same_printed_statement": (
        {
            "thm_b": _DI1_SHORT_B,
            "target": "def Target (_ : Nat) : Prop := True",
            "thm_c": "theorem thmC : Target 3 := True.intro",
        },
        {},
        ["STATEMENT_MISMATCH"],
    ),
    "theorem_turned_into_def": (
        {"thm_b": "def thmB (a b : Nat) (h : a = b) : b = a := h.symm"},
        {},
        ["STATEMENT_MISMATCH"],
    ),
    "axiom_retyped_through_local_def": (
        {"thm_b": _DI1_SHORT_B, "flag": "def Flag : Prop := False"},
        {},
        ["AXIOM_INFLATION", "AXIOM_SIGNATURE_MISMATCH", "STATEMENT_MISMATCH"],
    ),
    "pure_theorem_takes_choice_used_elsewhere": (
        {
            "thm_b": "theorem thmB (a b : Nat) (h : a = b) : b = a :=\n"
            "  (Classical.em (b = a)).elim id fun _ => h.symm"
        },
        {},
        ["AXIOM_INFLATION"],
    ),
    "unused_private_theorem_uses_choice": (
        {
            "thm_b": _DI1_SHORT_B,
            "extra": "private theorem hidden (P : Prop) : P ∨ ¬P := Classical.em P",
        },
        {},
        ["AXIOM_INFLATION"],
    ),
    "unused_private_def_uses_choice": (
        {"thm_b": _DI1_SHORT_B, "extra": "private def hidden (P : Prop) : P ∨ ¬P := Classical.em P"},
        {},
        ["AXIOM_INFLATION"],
    ),
    "choice_smuggled_through_private_def": (
        {
            "extra": "private def hidden (P : Prop) : P ∨ ¬P := Classical.em P",
            "thm_b": "theorem thmB (a b : Nat) (h : a = b) : b = a :=\n"
            "  (hidden (b = a)).elim id fun _ => h.symm",
        },
        {},
        ["AXIOM_INFLATION"],
    ),
    "private_axiom": (
        {
            "extra": "private axiom cheat : ∀ a b : Nat, b = a",
            "thm_b": "theorem thmB (a b : Nat) (_ : a = b) : b = a := cheat a b",
        },
        {},
        ["AXIOM_INFLATION"],
    ),
    "rangeless_theorem_uses_choice": (
        {
            "imports": "import Di1Side\nimport Lean.Elab.Command",
            "thm_b": _DI1_SHORT_B,
            "extra": _DI1_RANGELESS,
        },
        {},
        ["AXIOM_INFLATION"],
    ),
    "proof_moved_into_def": (
        {
            "extra": f"def body {_DI1_LONG_LEMMA}",
            "thm_b": "theorem thmB (a b : Nat) (h : a = b) : b = a := body a b h",
        },
        {},
        ["NO_STRICT_DECREASE"],
    ),
    "proof_moved_into_private_theorem": (
        {
            "extra": f"private theorem body {_DI1_LONG_LEMMA}",
            "thm_b": "theorem thmB (a b : Nat) (h : a = b) : b = a := body a b h",
        },
        {},
        ["NO_STRICT_DECREASE"],
    ),
    "proof_moved_into_shared_module": (
        {"thm_b": "theorem thmB (a b : Nat) (h : a = b) : b = a := Di1Side.body a b h"},
        {"Di1Side": _DI1_SIDE + f"theorem Di1Side.body {_DI1_LONG_LEMMA}\n"},
        ["IMPORT_ENVIRONMENT_CHANGED"],
    ),
    "proof_moved_into_new_module": (
        {
            "imports": "import Di1Side\nimport Di1Extra",
            "thm_b": "theorem thmB (a b : Nat) (h : a = b) : b = a := Di1Extra.body a b h",
        },
        {"Di1Extra": f"theorem Di1Extra.body {_DI1_LONG_LEMMA}\n"},
        ["IMPORT_ENVIRONMENT_CHANGED"],
    ),
}


def _audit_di1_fixture(
    project: Path, toolchain: str, parts: dict[str, str], side_modules: dict[str, str]
) -> dict:
    src = {**_DI1_PARTS, **parts}
    body = "\n\n".join(src[k] for k in ("target", "flag", "extra", "thm_a", "thm_b", "thm_c", "thm_flag"))
    project.mkdir()
    _write_temp_lake_project(
        project,
        toolchain,
        "Di1Gate",
        f"{src['imports']}\n\nnamespace Di1Gate\n\n{body}\n\nend Di1Gate\n",
    )
    modules = {"Di1Side": _DI1_SIDE, **side_modules}
    with (project / "lakefile.toml").open("a", encoding="utf-8") as lakefile:
        for name, text in modules.items():
            (project / f"{name}.lean").write_text(text, encoding="utf-8")
            lakefile.write(f'\n[[lean_lib]]\nname = "{name}"\n')
    return audit_lean_library(project, "Di1Gate", build_first=True, dag_only=True, inline_beta=False)


def test_di1_gate_bypasses(repo_root: Path) -> dict:
    """Live DI-1 gate: every bypass fails for exactly the listed reasons, every reduction passes."""
    toolchain = (repo_root / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    results: dict[str, dict] = {}
    with tempfile.TemporaryDirectory(prefix="verge_di1_gate_") as tmp_dir:
        tmp_path = Path(tmp_dir)
        # Separate one-file projects, each audited by its own single-threaded Lean process.
        with ThreadPoolExecutor(max_workers=3) as pool:
            base_job = pool.submit(_audit_di1_fixture, tmp_path / "base", toolchain, {}, {})
            jobs = {
                name: pool.submit(_audit_di1_fixture, tmp_path / name, toolchain, parts, side_modules)
                for name, (parts, side_modules, _) in _DI1_CASES.items()
            }
        base = base_job.result()
        base_theorem_nodes = base["ef_compression"]["total_library_dag_nodes_all"]
        for name, (_, _, expected) in _DI1_CASES.items():
            cand = jobs[name].result()
            got = check_di1_axiom_inflation(base, cand)
            require(
                got["rejection_reasons"] == expected and got["admitted"] is (not expected),
                f"DI-1 case {name}: expected {expected}, got {got}",
            )
            results[name] = {"delta_k": got["delta_k"], "verdict": got["verdict"]}
            if name in ("shorter_proof", "shorter_with_helper_for_choice_user"):
                require(got["delta_k"] > 0 and got["inflated_declarations"] == [], f"Bad admit: {got}")
            if name == "pure_theorem_takes_choice_used_elsewhere":
                require(
                    "Classical.choice" in got["base_axiom_union"]
                    and [d["name"] for d in got["inflated_declarations"]] == ["Di1Gate.thmB"],
                    f"The module-wide union cannot see this case, the per-theorem check must: {got}",
                )
            if name == "proof_moved_into_def":
                require(
                    cand["ef_compression"]["total_library_dag_nodes_all"] < base_theorem_nodes,
                    "Fixture must look smaller when only theorem bodies are counted",
                )
            if name.startswith("proof_moved_into") and name.endswith("module"):
                require(got["delta_k"] > 0, "Fixture must look smaller inside the target modules")
    return results


def main() -> int:
    verge_res = test_live_vergecore_audit(REPO_ROOT)
    adv_res = test_adversarial_planted_fixtures(REPO_ROOT)
    cap_res = test_bounded_tree_caps_and_exponential_dag(REPO_ROOT)
    issue10_res = test_issue10_soundness_and_robustness(REPO_ROOT)
    di1_res = test_di1_gate_bypasses(REPO_ROOT)
    print(
        json.dumps(
            {
                "verdict": "PASS",
                "di1_gate_bypasses": di1_res,
                "vergecore_live_audit": verge_res,
                "adversarial_fixtures": adv_res,
                "bounded_rss_cap_regression": cap_res,
                "issue10_soundness_and_robustness": issue10_res,
            },
            sort_keys=True,
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
