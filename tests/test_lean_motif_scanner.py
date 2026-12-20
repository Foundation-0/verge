#!/usr/bin/env python3
"""
Live Lean 4 M3 Motif Scanner Test Suite (M3 + DI-1).

Runs `verge.lean_motif_scanner` sequentially (`LEAN_NUM_THREADS=1`, zero floats, zero bare asserts) on:
  1. Temporary Lean 4.36.0 fixture libraries:
     (a) the same proof block planted in three theorems under different binders: the motif has to be
         found, every rewritten theorem kernel-checked, and the measured Delta_K has to equal the value
         computed here from the reported sizes and the K of a separately compiled hand-factored library;
     (b) a library without repetition: nothing to measure, nothing accepted;
     (c) a repeated sub-proof too small to pay for its statement: measured, Delta_K <= 0, rejected;
     (d) two separate Lake projects sharing the planted block: reported as cross-library.
  2. Negative controls (each gate is shown to reject):
     - the DI-1 gate function on synthetic records, and end to end with a lemma proved from a fresh axiom;
     - the kernel gate end to end with an ill-typed lemma value and an ill-typed rewritten theorem;
     - the report validator and the certificate checker of results/m3-motif-scanner on tampered reports,
       and on every single-leaf change of the planted report (integer +1, boolean negated): both must
       reject it, except for an exact, pinned list of leaves that no check constrains;
     - the structural checks verify.py applies to VergeCore reports when lean/VergeCore has changed.
  3. The real `VergeCore` library: structural facts only (the numbers are recorded in results/m3-motif-scanner).
  4. A hand-factored copy of lean/VergeCore/SignedArith.lean (the two rewriting blocks, found verbatim in
     two or more theorems of the file, moved into two named lemmas, in source), compiled by Lean in a
     temporary project: the sizes Lean produces for it have to equal the sizes the scanner measured for
     its own in-memory extraction.
"""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verge.exact import require
from verge.lean_axiom_auditor import audit_lean_library
from verge.lean_motif_scanner import check_di1_motif_gate, scan_motifs, validate_report

PLANTED_STATEMENT = "∀ (a b c : Nat), a + b + c + 0 = c * 1 + (b + a) + 0"


def _write_temp_lake_project(root: Path, toolchain: str, module_name: str, lean_src: str) -> None:
    (root / "lean-toolchain").write_text(toolchain.strip() + "\n", encoding="utf-8")
    (root / "lakefile.toml").write_text(
        f'name = "{module_name}"\ndefaultTargets = ["{module_name}"]\n\n[[lean_lib]]\nname = "{module_name}"\n',
        encoding="utf-8",
    )
    (root / f"{module_name}.lean").write_text(lean_src, encoding="utf-8")


def _stmt(x: str, y: str, z: str) -> str:
    return f"(({x} + {y}) + {z}) + 0 = ({z} * 1 + ({y} + {x})) + 0"


def _block(x: str, y: str, z: str) -> str:
    """The planted proof block: a five-step rewriting chain proving `_stmt(x, y, z)`."""
    return (
        f"(Eq.trans (Nat.add_zero (({x} + {y}) + {z}))\n"
        f"    (Eq.trans (Nat.add_comm ({x} + {y}) {z})\n"
        f"      (Eq.trans (congrArg (fun t => {z} + t) (Nat.add_comm {x} {y}))\n"
        f"        (Eq.trans (congrArg (fun t => t + ({y} + {x})) (Eq.symm (Nat.mul_one {z})))\n"
        f"          (Eq.symm (Nat.add_zero ({z} * 1 + ({y} + {x}))))))))"
    )


PLANTED_SRC = f"""namespace PlantedMotif

theorem host_one (a b c : Nat) : {_stmt("a", "b", "c")} ∧ True :=
  ⟨{_block("a", "b", "c")}, True.intro⟩

theorem host_two (p : Nat) (hp : p = p) (q r : Nat) (hq : q = r) : {_stmt("p", "q", "r")} :=
  {_block("p", "q", "r")}

theorem host_three (f : Nat → Nat) (u v w : Nat) :
    f (((u + v) + w) + 0) = f ((w * 1 + (v + u)) + 0) :=
  congrArg f {_block("u", "v", "w")}

end PlantedMotif
"""

FACTORED_SRC = f"""namespace PlantedMotif

theorem block (a b c : Nat) : {_stmt("a", "b", "c")} :=
  {_block("a", "b", "c")}

theorem host_one (a b c : Nat) : {_stmt("a", "b", "c")} ∧ True :=
  ⟨block a b c, True.intro⟩

theorem host_two (p : Nat) (hp : p = p) (q r : Nat) (hq : q = r) : {_stmt("p", "q", "r")} :=
  block p q r

theorem host_three (f : Nat → Nat) (u v w : Nat) :
    f (((u + v) + w) + 0) = f ((w * 1 + (v + u)) + 0) :=
  congrArg f (block u v w)

end PlantedMotif
"""

NO_REPETITION_SRC = """namespace PlantedNone

theorem none_one (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem none_two (a b c : Nat) : a * (b + c) = a * b + a * c := Nat.mul_add a b c

theorem none_three (a b : Nat) (h : a < b) : a ≤ b := Nat.le_of_lt h

end PlantedNone
"""

TOO_SMALL_SRC = """namespace PlantedSmall

theorem small_one (a b : Nat) (f : Nat → Nat) : f (a + b) = f (b + a) :=
  congrArg f (Nat.add_comm a b)

theorem small_two (x y : Nat) (g : Nat → Nat) (h : g (y + x) = 0) : g (x + y) = 0 :=
  Eq.trans (congrArg g (Nat.add_comm x y)) h

end PlantedSmall
"""

LEFT_SRC = f"""namespace PlantedLeft

theorem left_one (a b c : Nat) : {_stmt("a", "b", "c")} :=
  {_block("a", "b", "c")}

theorem left_two (f : Nat → Nat) (u v w : Nat) :
    f (((u + v) + w) + 0) = f ((w * 1 + (v + u)) + 0) :=
  congrArg f {_block("u", "v", "w")}

end PlantedLeft
"""

RIGHT_SRC = f"""namespace PlantedRight

theorem right_one (p : Nat) (hp : p = p) (q r : Nat) : {_stmt("p", "q", "r")} ∧ True :=
  ⟨{_block("p", "q", "r")}, True.intro⟩

end PlantedRight
"""


SIGNED_ARITH_NAMESPACE = "VergeCore.Z."

SIGNED_ARITH_BLOCKS = """  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
"""

SIGNED_ARITH_BLOCK_CALLS = """  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := block_hl a b c
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := block_hr a b c
"""

SIGNED_ARITH_ANCHOR = "theorem eq_refl (a : Z) : eq a a := rfl\n"

SIGNED_ARITH_BLOCK_LEMMAS = """theorem block_hl (a b c : Z) : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
  rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]

theorem block_hr (a b c : Z) : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
  rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]

"""


def _independent_delta_k(motif: dict) -> int:
    """Delta_K of one accepted motif recomputed from the reported sizes only."""
    saved = sum(h["value_nodes_before"] - h["value_nodes_after"] for h in motif["hosts"])
    return saved - (motif["type_nodes"] + motif["value_nodes"])


def _require_clean_acceptances(report: dict, label: str) -> None:
    for m in report["accepted_motifs"]:
        require(m["kernel_checked"] is True, f"{label}: motif {m['index']} is not kernel-checked")
        require(m["di1"]["admitted"] is True, f"{label}: motif {m['index']} is not DI-1 clean")
        require(m["measured_delta_k"] > 0, f"{label}: motif {m['index']} accepted without positive Delta_K")
        require(
            _independent_delta_k(m) == m["measured_delta_k"],
            f"{label}: motif {m['index']}: measured Delta_K differs from the recomputed one",
        )
    total = sum(m["measured_delta_k"] for m in report["accepted_motifs"])
    require(total == report["k_before"] - report["k_after"], f"{label}: Delta_K values do not add up")
    require(
        (report["k_after"] < report["k_before"]) == (len(report["accepted_motifs"]) > 0),
        f"{label}: K_after < K_before must hold exactly when a motif was accepted",
    )
    for d in report["declarations"]:
        require(d["statement_equals_original"] is True, f"{label}: statement of {d['name']} changed")
    require(report["kernel_selftest"]["ill_typed_rejected"] is True, f"{label}: kernel self-test did not reject")
    require(report["di1"]["all_admitted"] is True, f"{label}: library-level DI-1 verdict is not ADMITTED")


def test_planted_fixtures(repo_root: Path) -> tuple[dict, dict]:
    toolchain = (repo_root / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    with tempfile.TemporaryDirectory(prefix="verge_m3_fixture_") as tmp_dir:
        tmp_path = Path(tmp_dir)
        projects = {}
        for name, module, src in (
            ("planted", "PlantedMotif", PLANTED_SRC),
            ("factored", "PlantedMotifFactored", FACTORED_SRC),
            ("none", "PlantedNone", NO_REPETITION_SRC),
            ("small", "PlantedSmall", TOO_SMALL_SRC),
            ("left", "PlantedLeft", LEFT_SRC),
            ("right", "PlantedRight", RIGHT_SRC),
        ):
            pdir = tmp_path / f"{name}_proj"
            pdir.mkdir()
            _write_temp_lake_project(pdir, toolchain, module, src)
            projects[name] = (pdir, module)

        planted = scan_motifs([projects["planted"]], audit_singles_cap=1000, build_first=True)
        factored = scan_motifs([projects["factored"]], max_rounds=0, build_first=True)
        none = scan_motifs([projects["none"]], audit_singles_cap=1000, build_first=True)
        small = scan_motifs([projects["small"]], audit_singles_cap=1000, build_first=True)
        cross = scan_motifs([projects["left"], projects["right"]], audit_singles_cap=1000, build_first=True)
        fault_axiom = scan_motifs([projects["planted"]], fault_injection="lemma_axiom")
        fault_one_host = scan_motifs([projects["planted"]], fault_injection="lemma_axiom_one_host")
        fault_lemma = scan_motifs([projects["planted"]], fault_injection="lemma_value")
        fault_host = scan_motifs([projects["planted"]], fault_injection="host_value")

    # (a) planted motif: found, kernel-checked, Delta_K reproduced two independent ways
    _require_clean_acceptances(planted, "planted")
    require(len(planted["accepted_motifs"]) >= 1, "Planted motif was not accepted")
    m0 = planted["accepted_motifs"][0]
    hosts = {h["name"]: h for h in m0["hosts"]}
    require(
        sorted(hosts) == ["PlantedMotif.host_one", "PlantedMotif.host_three", "PlantedMotif.host_two"],
        f"Planted motif hosts mismatch: {sorted(hosts)}",
    )
    require(all(h["instances"] == 1 for h in hosts.values()), "Planted motif: one instance per theorem expected")
    require(m0["motif_leading_lambdas"] == 3, f"Planted motif should bind three variables: {m0['motif_leading_lambdas']}")
    require(m0["statement"] == PLANTED_STATEMENT, f"Planted motif statement mismatch: {m0['statement']}")
    require(m0["cross_library"] is False and m0["libraries"] == [0], "Planted motif must be single-library")
    require(m0["instances_by_library"] == [3], f"Planted per-library instances: {m0['instances_by_library']}")
    require(factored["accepted_motifs"] == [] and factored["k_after"] == factored["k_before"], "max_rounds=0 must only measure")
    hand_delta_k = planted["k_before"] - factored["k_before"]
    require(
        m0["measured_delta_k"] == hand_delta_k,
        f"Measured Delta_K {m0['measured_delta_k']} differs from K(unfactored) - K(hand-factored) = {hand_delta_k}",
    )
    require(m0["cumulative_k"] == factored["k_before"], "K after the planted extraction differs from the hand-factored K")
    block_decl = [d for d in factored["declarations"] if d["name"] == "PlantedMotif.block"][0]
    require(
        (block_decl["type_nodes"], block_decl["value_nodes_before"]) == (m0["type_nodes"], m0["value_nodes"]),
        "Extracted lemma and hand-written lemma differ in size",
    )
    require(planted["audit"]["shape_prefilter_violations"] == 0, "Shape pre-filter split a motif (planted)")
    require(planted["final_sweep_complete"] is True, "Planted: last round did not measure every candidate")

    # (b) no repetition: no candidate, nothing accepted
    _require_clean_acceptances(none, "none")
    require(none["accepted_motifs"] == [], "A motif was accepted in the fixture without repetition")
    require(none["rounds"][0]["candidates"] == 0, "The fixture without repetition produced a candidate")
    require(none["k_after"] == none["k_before"], "K changed in the fixture without repetition")
    require(none["audit"]["groups_with_two_or_more_occurrences"] == 0, "Audit found a repeated group (none)")

    # (c) repeated but too small: measured, not positive, rejected
    _require_clean_acceptances(small, "small")
    require(small["accepted_motifs"] == [], "A motif that cannot pay for its statement was accepted")
    require(small["k_after"] == small["k_before"], "K changed in the too-small fixture")
    cols = small["rejected_columns"]
    small_rows = [dict(zip(cols, row)) for row in small["rejected_rows"]]
    require(len(small_rows) >= 1, "The too-small repeated sub-proof was never measured")
    require(all(r["measured_delta_k"] <= 0 for r in small_rows), "A rejected row has positive Delta_K")
    # the planted sub-proof `congrArg f (Nat.add_comm a b)` is the largest repeated one
    largest = max(r["value_nodes"] for r in small_rows)
    planted_small = [r for r in small_rows if r["value_nodes"] == largest]
    require(len(planted_small) == 1, f"Expected one largest repeated sub-proof, got {len(planted_small)}")
    require(
        (planted_small[0]["motif_leading_lambdas"], planted_small[0]["occurrences"], planted_small[0]["hosts"]) == (3, 2, 2),
        f"Planted small sub-proof has an unexpected shape: {planted_small[0]}",
    )
    require(small["final_sweep_complete"] is True, "Too-small: last round did not measure every candidate")

    # (d) the same block in two separate Lake projects: cross-library
    _require_clean_acceptances(cross, "cross")
    require(len(cross["accepted_motifs"]) >= 1, "Cross-library motif was not accepted")
    x0 = cross["accepted_motifs"][0]
    require(x0["cross_library"] is True and x0["libraries"] == [0, 1], "Planted motif not reported as cross-library")
    require(x0["instances_by_library"] == [2, 1], f"Cross-library instances: {x0['instances_by_library']}")
    x_hosts = {h["name"]: h for h in x0["hosts"]}
    require(
        sorted(x_hosts) == ["PlantedLeft.left_one", "PlantedLeft.left_two", "PlantedRight.right_one"],
        f"Cross-library hosts mismatch: {sorted(x_hosts)}",
    )
    # left_one is the closed lambda itself, the other two contain the block with free variables
    require(x_hosts["PlantedLeft.left_one"]["value_nodes_after"] == 1, "left_one should become the lemma constant")
    require(cross["cross_library"]["accepted_motifs"] >= 1, "Cross-library breakdown is empty")
    require(cross["counts"]["accepted_cross_library"] == cross["cross_library"]["accepted_motifs"], "Cross count mismatch")
    require([lib["root_module"] for lib in cross["libraries"]] == ["PlantedLeft", "PlantedRight"], "Library order")
    require(cross["audit"]["shape_prefilter_violations"] == 0, "Shape pre-filter split a motif (cross)")

    # negative controls, end to end
    require(fault_axiom["accepted_motifs"] == [], "DI-1 control: a lemma proved from a fresh axiom was accepted")
    require(fault_axiom["counts"]["rejected_di1"] >= 1, "DI-1 control: no rejection recorded")
    require(fault_axiom["k_after"] == fault_axiom["k_before"], "DI-1 control: K changed")
    di1_rej = [r for r in fault_axiom["rejected_details"] if r["reason"] == "di1_axiom_inflation"][0]
    require(di1_rej["di1"]["admitted"] is False, "DI-1 control: stored verdict is not a rejection")
    require(
        di1_rej["di1"]["lemma_axioms_outside_host_union"] == ["VergeM3Motif.FaultAxiom.0"],
        f"DI-1 control: planted axiom not flagged on the lemma: {di1_rej['di1']}",
    )
    require(
        len(di1_rej["di1"]["inflated_rewritten_declarations"]) == 3,
        "DI-1 control: planted axiom not flagged on every rewritten theorem",
    )
    # the same, but the axiom counts as an original axiom of one rewritten theorem: only the
    # per-theorem condition of DI-1 can reject
    require(fault_one_host["accepted_motifs"] == [], "DI-1 control (one host): the extraction was accepted")
    one_rej = [r for r in fault_one_host["rejected_details"] if r["reason"] == "di1_axiom_inflation"][0]
    require(one_rej["di1"]["lemma_axioms_outside_host_union"] == [], "DI-1 control (one host): lemma outside the union")
    require(
        len(one_rej["di1"]["inflated_rewritten_declarations"]) == 2,
        f"DI-1 control (one host): expected the two other theorems to inflate: {one_rej['di1']}",
    )
    require(fault_lemma["accepted_motifs"] == [], "Kernel control (lemma): an ill-typed lemma was accepted")
    require(fault_lemma["counts"]["rejected_kernel"] >= 1, "Kernel control (lemma): no rejection recorded")
    require(
        all(r["kernel_stage"] == "lemma" for r in fault_lemma["rejected_details"]),
        "Kernel control (lemma): rejection at an unexpected stage",
    )
    require(fault_host["accepted_motifs"] == [], "Kernel control (host): an ill-typed rewritten theorem was accepted")
    require(fault_host["counts"]["rejected_kernel"] >= 1, "Kernel control (host): no rejection recorded")
    require(
        all(r["kernel_stage"].startswith("rewritten:") for r in fault_host["rejected_details"]),
        "Kernel control (host): rejection at an unexpected stage",
    )

    summary = {
        "planted_k_before": planted["k_before"],
        "planted_k_after_planted_motif": m0["cumulative_k"],
        "planted_k_after": planted["k_after"],
        "planted_accepted_motifs": len(planted["accepted_motifs"]),
        "planted_motif_statement": m0["statement"],
        "planted_motif_type_nodes": m0["type_nodes"],
        "planted_motif_value_nodes": m0["value_nodes"],
        "planted_motif_instances_per_theorem": {name: h["instances"] for name, h in sorted(hosts.items())},
        "planted_measured_delta_k": m0["measured_delta_k"],
        "planted_delta_k_from_reported_sizes": _independent_delta_k(m0),
        "planted_delta_k_from_hand_factored_library": hand_delta_k,
        "hand_factored_k": factored["k_before"],
        "no_repetition_candidates": none["rounds"][0]["candidates"],
        "no_repetition_accepted": len(none["accepted_motifs"]),
        "too_small_measured": len(small_rows),
        "too_small_planted_measured_delta_k": planted_small[0]["measured_delta_k"],
        "too_small_max_measured_delta_k": max(r["measured_delta_k"] for r in small_rows),
        "too_small_accepted": len(small["accepted_motifs"]),
        "cross_library_accepted_motifs": cross["cross_library"]["accepted_motifs"],
        "cross_library_planted_motif_instances_by_library": x0["instances_by_library"],
        "cross_library_planted_motif_measured_delta_k": x0["measured_delta_k"],
        "cross_library_k_before": cross["k_before"],
        "cross_library_k_after": cross["k_after"],
        "fixture_shape_prefilter_violations": sum(
            r["audit"]["shape_prefilter_violations"] for r in (planted, none, small, cross)
        ),
        "fixture_single_occurrence_groups_audited": sum(r["audit"]["audited"] for r in (planted, none, small, cross)),
        "fixture_single_occurrence_groups_positive": sum(
            r["audit"]["positive_measured_delta_k"] for r in (planted, none, small, cross)
        ),
        "control_di1_lemma_axiom_rejections": fault_axiom["counts"]["rejected_di1"],
        "control_di1_lemma_axiom_one_host_rejections": fault_one_host["counts"]["rejected_di1"],
        "control_kernel_lemma_value_rejections": fault_lemma["counts"]["rejected_kernel"],
        "control_kernel_host_value_rejections": fault_host["counts"]["rejected_kernel"],
    }
    return summary, planted


def test_di1_gate_unit() -> dict:
    def record(lemma_axioms: list[str], hosts: list[tuple[list[str], list[str]]]) -> dict:
        return {
            "lemma_axioms": lemma_axioms,
            "hosts": [
                {"name": f"T{i}", "old_axioms": old, "new_axioms": new} for i, (old, new) in enumerate(hosts)
            ],
        }

    clean = check_di1_motif_gate(record([], [([], []), ([], [])]))
    require(clean["admitted"] is True and clean["verdict"] == "ADMITTED", "DI-1 falsely rejected a clean record")

    kept = check_di1_motif_gate(record(["propext"], [(["propext"], ["propext"]), (["propext"], [])]))
    require(kept["admitted"] is True, "DI-1 falsely rejected a record that stays inside the original axioms")

    extra_host = check_di1_motif_gate(record([], [([], ["propext"]), ([], [])]))
    require(extra_host["admitted"] is False, "DI-1 admitted a rewritten theorem with an extra axiom")
    require(
        extra_host["inflated_rewritten_declarations"] == [{"name": "T0", "inflated_axioms": ["propext"]}],
        f"DI-1 did not name the inflated theorem: {extra_host}",
    )
    require(extra_host["lemma_axioms_outside_host_union"] == [], "DI-1 blamed the lemma for a host inflation")

    extra_lemma = check_di1_motif_gate(record(["Classical.choice"], [([], []), (["propext"], ["propext"])]))
    require(extra_lemma["admitted"] is False, "DI-1 admitted a lemma with an axiom outside the host union")
    require(
        extra_lemma["lemma_axioms_outside_host_union"] == ["Classical.choice"],
        f"DI-1 did not name the lemma axiom: {extra_lemma}",
    )

    # the lemma may use an axiom of one host, but then the other host must not inherit it
    spread = check_di1_motif_gate(record(["propext"], [(["propext"], ["propext"]), ([], ["propext"])]))
    require(spread["admitted"] is False, "DI-1 admitted an axiom spreading to a theorem that did not use it")
    require(spread["lemma_axioms_outside_host_union"] == [], "Lemma axiom inside the host union was flagged")
    require(
        spread["inflated_rewritten_declarations"] == [{"name": "T1", "inflated_axioms": ["propext"]}],
        f"DI-1 did not name the theorem that inherited the axiom: {spread}",
    )
    return {"synthetic_admitted": "2/2", "synthetic_rejected": "3/3"}


def _load_certificate_checker(repo_root: Path):
    path = repo_root / "results" / "m3-motif-scanner" / "verify.py"
    spec = importlib.util.spec_from_file_location("verge_m3_motif_verify", path)
    require(spec is not None and spec.loader is not None, "Cannot load results/m3-motif-scanner/verify.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_validators_reject_tampering(repo_root: Path, good: dict) -> dict:
    """Both validators accept the untouched report and reject each single-field corruption."""
    checker = _load_certificate_checker(repo_root)

    def bump(path: list, delta: int):
        def apply(rep: dict) -> None:
            node = rep
            for key in path[:-1]:
                node = node[key]
            node[path[-1]] = node[path[-1]] + delta

        return apply

    def assign(path: list, value: object):
        def apply(rep: dict) -> None:
            node = rep
            for key in path[:-1]:
                node = node[key]
            node[path[-1]] = value

        return apply

    def add_axiom(rep: dict) -> None:
        rep["accepted_motifs"][0]["hosts"][0]["new_axioms"] = ["propext"]

    tamperings = [
        ("measured_delta_k", bump(["accepted_motifs", 0, "measured_delta_k"], 1)),
        ("cumulative_k", bump(["accepted_motifs", 0, "cumulative_k"], -1)),
        ("k_after", bump(["k_after"], -1)),
        ("k_before", bump(["k_before"], 1)),
        ("host_value_nodes_after", bump(["accepted_motifs", 0, "hosts", 0, "value_nodes_after"], -1)),
        ("lemma_type_nodes", bump(["accepted_motifs", 0, "type_nodes"], -1)),
        ("declaration_value_nodes_readback", bump(["declarations", 0, "value_nodes_readback"], 1)),
        ("statement_equals_original", assign(["declarations", 0, "statement_equals_original"], False)),
        ("kernel_checked", assign(["accepted_motifs", 0, "kernel_checked"], False)),
        ("rewritten_theorem_extra_axiom", add_axiom),
        ("lemma_extra_axiom", assign(["accepted_motifs", 0, "lemma_axioms"], ["Classical.choice"])),
        ("cross_library_flag", assign(["accepted_motifs", 0, "cross_library"], True)),
        ("instances_by_library", assign(["accepted_motifs", 0, "instances_by_library"], [2])),
        ("exact_ratio", assign(["ratio_k_before_over_k_after_exact"], "2")),
        ("round_measured", bump(["rounds", 0, "measured"], 1)),
        ("kernel_selftest", assign(["kernel_selftest", "ill_typed_rejected"], False)),
    ]

    validate_report(copy.deepcopy(good))
    checker.check_report(copy.deepcopy(good), "untouched")
    rejected_by_module = 0
    rejected_by_checker = 0
    for label, apply in tamperings:
        bad = copy.deepcopy(good)
        apply(bad)
        try:
            validate_report(bad)
        except RuntimeError:
            rejected_by_module += 1
        else:
            raise RuntimeError(f"validate_report accepted a report with tampered {label}")
        try:
            checker.check_report(bad, label)
        except checker.CertificateError:
            rejected_by_checker += 1
        else:
            raise RuntimeError(f"certificate checker accepted a report with tampered {label}")

    # the PROOF.md number rule of the certificate checker has to be able to fail too
    printed = {"facts": {"k": 19, "ratio": "7/5"}, "text": "threshold 12"}
    ok_missing = checker.numbers_not_printed("K is 19, ratio 7/5, threshold 12.", printed)
    require(ok_missing == [], f"Number rule flagged printed numbers: {ok_missing}")
    bad_missing = checker.numbers_not_printed("K is 19 and the saving is 23 nodes.", printed)
    require(bad_missing == ["23"], f"Number rule missed an unprinted number: {bad_missing}")
    # only the "Prior art" section (citations) is exempt from the rule
    sectioned = "K is 19.\n## Prior art\nA paper from 2001.\n## Limits\nSaving 23 nodes.\n"
    section_missing = checker.numbers_not_printed(checker.without_prior_art(sectioned), printed)
    require(section_missing == ["23"], f"Number rule exempted more than the prior-art section: {section_missing}")

    return {
        "tampered_reports": len(tamperings),
        "rejected_by_validate_report": rejected_by_module,
        "rejected_by_certificate_checker": rejected_by_checker,
        "proof_number_rule_flags_unprinted_number": True,
    }


def _leaves(obj: object, path: tuple = ()):
    if isinstance(obj, dict):
        for key in sorted(obj):
            yield from _leaves(obj[key], path + (key,))
    elif isinstance(obj, list):
        for i, x in enumerate(obj):
            yield from _leaves(x, path + (i,))
    else:
        yield path, obj


def _set_leaf(rep: dict, path: tuple, value: object) -> None:
    node = rep
    for key in path[:-1]:
        node = node[key]
    node[path[-1]] = value


# Leaves of the planted report whose change neither validator notices: values that no aggregate
# and no gate depends on (descriptive scan statistics, rejected-candidate attributes other than
# Delta_K, the cap settings, counters of skipped work). Removing or weakening a check makes a
# leaf join this list, which fails the sweep below.
UNCONSTRAINED_LEAVES_PLANTED: list[str] = [
    "accepted_motifs/0/constants_from_library/0",
    "accepted_motifs/0/estimate",
    "accepted_motifs/0/instance_nodes",
    "accepted_motifs/0/instance_tree_nodes",
    "accepted_motifs/0/motif_leading_lambdas",
    "accepted_motifs/0/motif_uid",
    "accepted_motifs/0/universe_params",
    "audit/cap",
    "audit/max_measured_delta_k",
    "audit/positive_measured_delta_k",
    "audit/shape_prefilter_violations",
    "audit/stride",
    "caps/audit_singles_cap",
    "caps/max_candidates_per_round",
    "caps/max_measurements",
    "caps/max_rounds",
    "caps/min_tree_nodes",
    "counts/distinct_motifs_measured",
    "declarations/0/proof_subterm_occurrences",
    "declarations/0/rewrites",
    "declarations/0/value_has_mdata",
    "declarations/1/proof_subterm_occurrences",
    "declarations/1/rewrites",
    "declarations/1/value_has_mdata",
    "declarations/2/proof_subterm_occurrences",
    "declarations/2/rewrites",
    "declarations/2/value_has_mdata",
    "lemmas/0/rewrites",
    "libraries/0/target_modules_count",
    "rejected_rows/0/2",
    "rejected_rows/0/3",
    "rejected_rows/0/4",
    "rejected_rows/0/5",
    "rejected_rows/0/6",
    "rejected_rows/0/7",
    "rejected_rows/0/8",
    "rejected_rows/0/9",
    "rounds/0/occurrences",
    "rounds/0/pruned_unique_shape",
    "scan/proof_lambda_bodies_merged",
    "scan/proof_subterm_occurrences",
    "scan/subterm_roots_below_min_tree",
    "scan/subterms_visited",
    "scan/type_inference_failures",
]


# SHA-256 of the sorted list of (leaf, check of validate_report that rejects it, check of the
# certificate checker that rejects it), messages with digits removed. A check that is removed or
# weakened hands its leaves to another check (or to none), which changes this digest.
SWEEP_REJECTIONS_SHA256 = "36f1998834c936168cddbcf374af5005d924f40570c730398631e50304b334fe"


def _first_rejection(action) -> str:
    try:
        action()
    except Exception as exc:  # the type is part of the record
        return re.sub(r"\d+", "#", f"{type(exc).__name__}: {exc}")
    return ""


def test_validators_reject_every_field_change(repo_root: Path, good: dict) -> dict:
    """Every integer leaf of the planted report is changed by +1 and every boolean leaf is negated,
    one at a time (for `rejected_rows` the first row only). Both validators must reject every
    change except for the leaves listed in UNCONSTRAINED_LEAVES_PLANTED, which must be accepted
    by both (so the list is exact)."""
    checker = _load_certificate_checker(repo_root)
    rep = copy.deepcopy(good)
    accepted_by_both: list[str] = []
    split: list[str] = []
    record: list[str] = []
    perturbed = 0
    for path, value in list(_leaves(rep)):
        if path[0] == "rejected_rows" and path[1] != 0:
            continue
        if isinstance(value, bool):
            new = not value
        elif isinstance(value, int):
            new = value + 1
        else:
            continue
        perturbed += 1
        _set_leaf(rep, path, new)
        module_msg = _first_rejection(lambda: validate_report(rep))
        checker_msg = _first_rejection(lambda: checker.check_report(rep, "sweep"))
        module_rejects = module_msg != ""
        checker_rejects = checker_msg != ""
        _set_leaf(rep, path, value)
        label = "/".join(str(p) for p in path)
        record.append(json.dumps([label, module_msg, checker_msg], ensure_ascii=True))
        if not module_rejects and not checker_rejects:
            accepted_by_both.append(label)
        elif module_rejects != checker_rejects:
            split.append(label)
    validate_report(rep)
    checker.check_report(rep, "restored")
    require(split == [], f"The two validators disagree on: {split[:10]}")
    require(
        accepted_by_both == UNCONSTRAINED_LEAVES_PLANTED,
        f"Unconstrained leaves changed: {sorted(set(accepted_by_both) ^ set(UNCONSTRAINED_LEAVES_PLANTED))[:20]}",
    )
    digest = hashlib.sha256("\n".join(sorted(record)).encode("utf-8")).hexdigest()
    require(
        digest == SWEEP_REJECTIONS_SHA256,
        f"The checks that reject the single-leaf changes have changed (digest {digest}):\n" + "\n".join(sorted(record)),
    )
    # the structural checks verify.py applies when the VergeCore sources have changed
    checker.check_changed_sources_report(copy.deepcopy(good), "untouched")
    structural = {}
    for label, apply, fragment in (
        ("stopped_at_cap", lambda r: r.update(stop_reason="max_rounds", final_sweep_complete=False), "stopped at a cap"),
        ("audit_positive", lambda r: r["audit"].update(positive_measured_delta_k=1), "single-instance motif"),
        ("audit_split_motif", lambda r: r["audit"].update(shape_prefilter_violations=1), "split a motif"),
    ):
        bad = copy.deepcopy(good)
        apply(bad)
        try:
            checker.check_changed_sources_report(bad, label)
        except checker.CertificateError as exc:
            require(fragment in str(exc), f"structural control {label} rejected for another reason: {exc}")
            structural[label] = "rejected"
            continue
        raise RuntimeError(f"structural control {label} was not rejected")
    return {
        "structural_checks_for_changed_sources": structural,
        "leaves_perturbed": perturbed,
        "distinct_rejecting_checks_module": len({json.loads(r)[1] for r in record} - {""}),
        "distinct_rejecting_checks_certificate_checker": len({json.loads(r)[2] for r in record} - {""}),
        "rejected_by_both_validators": perturbed - len(accepted_by_both),
        "accepted_by_both_validators": len(accepted_by_both),
    }


def test_live_vergecore_scan(repo_root: Path) -> tuple[dict, dict]:
    report = scan_motifs([(repo_root / "lean", "VergeCore")], audit_singles_cap=200)
    _require_clean_acceptances(report, "VergeCore")
    require(report["libraries"][0]["root_module"] == "VergeCore", "Unexpected root module")
    require(report["counts"]["rejected_kernel"] == 0, "VergeCore: the kernel rejected an extraction")
    require(report["counts"]["rejected_di1"] == 0, "VergeCore: DI-1 rejected an extraction")
    require(report["audit"]["shape_prefilter_violations"] == 0, "VergeCore: shape pre-filter split a motif")
    require(
        report["di1"]["axiom_union_after"] == report["di1"]["axiom_union_before"],
        "VergeCore: axiom union changed",
    )

    # size cross-check against the independent implementation in verge.lean_axiom_auditor
    audit = audit_lean_library(repo_root / "lean", "VergeCore", build_first=False)
    auditor_nodes = {t["name"]: t["expr_dag_nodes"] for t in audit["public_theorems"]}
    by_name = {d["name"]: d for d in report["declarations"]}
    compared = 0
    equal = 0
    for name, nodes in sorted(auditor_nodes.items()):
        require(name in by_name, f"Auditor theorem {name} is missing from the scan")
        d = by_name[name]
        compared += 1
        if d["value_has_mdata"]:
            require(d["value_nodes_before"] <= nodes, f"size exceeds the auditor's count for {name}")
        else:
            require(d["value_nodes_before"] == nodes, f"size differs from the auditor's count for {name}")
        if d["value_nodes_before"] == nodes:
            equal += 1
    require(compared >= 1, "No theorem was compared with the auditor")
    require(
        len(report["declarations"]) == audit["summary"]["total_user_theorems"],
        "Scanner and auditor disagree on the number of user theorems",
    )

    c = report["counts"]
    return report, {
        "user_theorems": len(report["declarations"]),
        "k_before": report["k_before"],
        "k_after": report["k_after"],
        "delta_k_total": report["delta_k_total"],
        "accepted_motifs": c["accepted_motifs"],
        "measurements": c["measurements"],
        "rejected_measured_not_positive": c["rejected_measured_not_positive"],
        "rejected_measured_not_positive_estimate_positive": c["rejected_measured_not_positive_estimate_positive"],
        "stop_reason": report["stop_reason"],
        "final_sweep_complete": report["final_sweep_complete"],
        "di1_verdict": report["di1"]["verdict"],
        "single_occurrence_groups_audited": report["audit"]["audited"],
        "single_occurrence_groups_positive": report["audit"]["positive_measured_delta_k"],
        "sizes_compared_with_auditor": compared,
        "sizes_equal_to_auditor": equal,
    }


def signed_arith_block_hosts(src: str) -> list[str]:
    """Theorems of SignedArith.lean whose source contains the two rewriting blocks verbatim."""
    hosts = []
    start = 0
    while True:
        at = src.find(SIGNED_ARITH_BLOCKS, start)
        if at < 0:
            break
        head = src.rfind("\ntheorem ", 0, at)
        require(head >= 0, "SignedArith.lean: a rewriting block outside a theorem")
        hosts.append(SIGNED_ARITH_NAMESPACE + src[head + len("\ntheorem ") :].split()[0])
        start = at + len(SIGNED_ARITH_BLOCKS)
    return sorted(hosts)


def test_signed_arith_hand_factored(repo_root: Path, live: dict) -> dict:
    """Source-level control for the real library: factor the two repeated blocks by hand, let Lean compile it."""
    src = (repo_root / "lean" / "VergeCore" / "SignedArith.lean").read_text(encoding="utf-8")
    block_hosts = signed_arith_block_hosts(src)
    require(
        len(block_hosts) >= 2 and len(set(block_hosts)) == len(block_hosts),
        f"SignedArith.lean: the two rewriting blocks are not repeated in distinct theorems: {block_hosts}",
    )
    require(src.count(SIGNED_ARITH_ANCHOR) == 1, "SignedArith.lean: insertion point for the block lemmas not found")
    require("\nimport " not in "\n" + src, "SignedArith.lean is expected to import nothing")
    patched = src.replace(SIGNED_ARITH_BLOCKS, SIGNED_ARITH_BLOCK_CALLS).replace(
        SIGNED_ARITH_ANCHOR, SIGNED_ARITH_BLOCK_LEMMAS + SIGNED_ARITH_ANCHOR
    )
    toolchain = (repo_root / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    with tempfile.TemporaryDirectory(prefix="verge_m3_hand_") as tmp_dir:
        pdir = Path(tmp_dir) / "hand_proj"
        pdir.mkdir()
        _write_temp_lake_project(pdir, toolchain, "SignedArithHandFactored", patched)
        hand = scan_motifs([(pdir, "SignedArithHandFactored")], max_rounds=0, build_first=True)

    hand_size = {d["name"]: (d["type_nodes"], d["value_nodes_before"]) for d in hand["declarations"]}
    live_decl = {d["name"]: d for d in live["declarations"]}
    blocks = [m for m in live["accepted_motifs"] if sorted(h["name"] for h in m["hosts"]) == block_hosts]
    require(len(blocks) == 2, "The scanner did not extract exactly two motifs hosted by the block theorems")
    for m in blocks:
        require(all(h["instances"] == 1 for h in m["hosts"]), "A block motif is not one instance per theorem")

    # the hand-written lemmas have exactly the sizes of the extracted ones
    hand_lemmas = sorted([hand_size["VergeCore.Z.block_hl"], hand_size["VergeCore.Z.block_hr"]])
    require(
        hand_lemmas == sorted((m["type_nodes"], m["value_nodes"]) for m in blocks),
        "Hand-written block lemmas and extracted lemmas differ in size",
    )
    # each block theorem has, in the hand-factored source, the size measured after both extractions
    later = max(blocks, key=lambda m: m["index"])
    earlier = min(blocks, key=lambda m: m["index"])
    saved_in_hosts = 0
    for name in block_hosts:
        before = next(h for h in earlier["hosts"] if h["name"] == name)
        after = next(h for h in later["hosts"] if h["name"] == name)
        require(before["value_nodes_before"] == live_decl[name]["value_nodes_before"], f"{name}: size before")
        require(
            hand_size[name] == (live_decl[name]["type_nodes"], after["value_nodes_after"]),
            f"{name}: hand-factored size differs from the size measured after the two extractions",
        )
        saved_in_hosts += before["value_nodes_before"] - hand_size[name][1]
    # every other public theorem of the file is untouched by the hand edit
    untouched = 0
    for name, size in sorted(hand_size.items()):
        if name.startswith("_private.") or name in block_hosts or name.startswith("VergeCore.Z.block_"):
            continue
        require(name in live_decl, f"{name} is missing from the VergeCore scan")
        require(size == (live_decl[name]["type_nodes"], live_decl[name]["value_nodes_before"]), f"{name}: size changed")
        untouched += 1
    require(untouched >= 1, "No untouched theorem was compared")
    hand_delta_k = saved_in_hosts - sum(t + v for t, v in hand_lemmas)
    scanner_delta_k = sum(m["measured_delta_k"] for m in blocks)
    require(hand_delta_k == scanner_delta_k, "Hand-factored saving differs from the measured Delta_K of the two motifs")
    require(hand_delta_k > 0, "The hand-factored source is not smaller")
    return {
        "block_host_theorems": block_hosts,
        "block_motifs_found": len(blocks),
        "hand_factored_lemma_sizes_type_value": [list(x) for x in hand_lemmas],
        "hand_factored_delta_k": hand_delta_k,
        "scanner_measured_delta_k": scanner_delta_k,
        "host_sizes_equal": len(block_hosts),
        "untouched_public_theorems_compared": untouched,
    }


def main() -> int:
    fixture_res, planted_report = test_planted_fixtures(REPO_ROOT)
    di1_res = test_di1_gate_unit()
    tamper_res = test_validators_reject_tampering(REPO_ROOT, planted_report)
    sweep_res = test_validators_reject_every_field_change(REPO_ROOT, planted_report)
    live_report, verge_res = test_live_vergecore_scan(REPO_ROOT)
    hand_res = test_signed_arith_hand_factored(REPO_ROOT, live_report)
    print(
        json.dumps(
            {
                "verdict": "PASS",
                "planted_fixtures": fixture_res,
                "di1_gate_unit": di1_res,
                "validators_reject_tampering": tamper_res,
                "validators_reject_every_field_change": sweep_res,
                "vergecore_live_scan": verge_res,
                "signed_arith_hand_factored": hand_res,
            },
            sort_keys=True,
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
