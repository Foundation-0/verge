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

from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verge.exact import require
from verge.lean_axiom_auditor import audit_lean_library, check_di1_axiom_inflation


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
    return {
        "public_theorems": s["public_theorems"],
        "private_theorems": s["private_theorems"],
        "pure_empty": f"{s['pure_empty_axiom_theorems']}/{s['public_theorems']}",
        "unused_prop_hypotheses": s["unused_prop_hypotheses_count"],
        "unused_value_binders": s["unused_value_binders_count"],
        "intra_dag_sharing": ef["intra_dag_sharing_ratio_decimal_3dp"],
        "ef_lemma_reuse": ef["ef_lemma_reuse_ratio_decimal_3dp"],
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


def main() -> int:
    verge_res = test_live_vergecore_audit(REPO_ROOT)
    adv_res = test_adversarial_planted_fixtures(REPO_ROOT)
    print(
        json.dumps(
            {
                "verdict": "PASS",
                "vergecore_live_audit": verge_res,
                "adversarial_fixtures": adv_res,
            },
            sort_keys=True,
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
