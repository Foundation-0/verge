#!/usr/bin/env python3
"""
Verifier for results/m3-motif-scanner (M3 motif scanner, measured on real Lean libraries).

    python3 -I -B results/m3-motif-scanner/verify.py

does three things and exits 0 only if all of them succeed:

  1. Re-checks the arithmetic of certificate.json with code that imports nothing from the
     `verge` package: every K is re-summed from the per-theorem sizes, the chain of measured
     Delta_K values is replayed, the DI-1 verdicts are recomputed from the axiom lists, the
     per-library / cross-library breakdown and the exact ratios are recomputed, and the three
     reports are compared with each other (the same theorem must have the same size in every
     report).
  2. Regenerates the reports and the threshold table with the scanner and requires them to be
     equal to the ones in certificate.json. This needs Lean: `lean` must be on PATH and the
     library in `lean/` must already be built (`cd lean && LEAN_NUM_THREADS=1 lake build`).
     VergeCore is always regenerated. HoneCore and the two libraries together are regenerated
     only when the environment variable VERGE_HONE_LEAN_DIR names the `lean/` directory of a
     built checkout of the recorded commit; otherwise those reports are checked arithmetically
     only and the output lists them under "not_regenerated". The certificate is tied to the
     VergeCore sources by a SHA-256. When `lean/VergeCore` has changed since the certificate
     was generated, the reports that contain VergeCore are regenerated and checked structurally
     (arithmetic re-check, no gate rejection, search run to completion, audit clean) instead of
     being compared with the certificate; the output lists them with their current K values
     under "structurally_checked_on_changed_vergecore_sources", and the threshold rows are not
     regenerated. The numbers in PROOF.md then still describe the recorded commit.
  3. Requires every number written in PROOF.md (outside its "Prior art" section, which holds
     citation years and identifiers) to occur among the numbers this script prints
     (a mechanical guard: it compares number tokens, not the sentences around them).

Options: `--no-lean` skips step 2 completely (and says so in the output); `--write` runs the
scanner and rewrites certificate.json (VERGE_HONE_LEAN_DIR is then required).

Everything is exact integer / Fraction arithmetic; no floats, no clocks, no randomness.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
CERT_PATH = HERE / "certificate.json"
PROOF_PATH = HERE / "PROOF.md"

HONE_ENV = "VERGE_HONE_LEAN_DIR"
HONE_REPOSITORY = "https://github.com/Moissanite-Labs/hone"
HONE_COMMIT = "53095871d30793f97aaec7ec621108a1dff2be9c"
HONE_BRANCH = "feat/preregistration-and-formal-core"

CERT_SCHEMA = "verge-m3-motif-certificate-v1"
REPORT_SCHEMA = "verge-m3-motif-v1"

SCAN_CAPS = {
    "min_tree_nodes": 2,
    "max_rounds": 64,
    "max_measurements": 20000,
    "max_candidates_per_round": 5000,
    "audit_singles_cap": 1000000,
}
SENSITIVITY_THRESHOLDS = {
    "VergeCore": [4, 8, 12, 24],
    "VergeCore+HoneCore": [4, 12],
}
REPORT_KEYS = ["VergeCore", "HoneCore", "VergeCore+HoneCore"]
# The theorems of lean/VergeCore/SignedArith.lean that contain the two rewriting blocks verbatim,
# at the repository commit the certificate was generated at (see PROOF.md).
SIGNED_ARITH_HOSTS = [
    "VergeCore.Z.eq_trans",
    "VergeCore.Z.le_trans",
    "VergeCore.Z.lt_of_eq_left",
    "VergeCore.Z.lt_of_eq_right",
    "VergeCore.Z.lt_of_lt_of_le",
]

NO_CANDIDATE = "no_candidate_with_positive_measured_delta_k"


class CertificateError(RuntimeError):
    """Raised on any verification failure (never stripped under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CertificateError(msg)


def reject_float(raw: str) -> None:
    raise CertificateError(f"Float token forbidden in certificate: {raw}")


def decimal_str(q: Fraction, places: int) -> str:
    """Half-up decimal rendering of a non-negative rational in integer arithmetic."""
    require(q >= 0, "decimal rendering expects a non-negative rational")
    scale = 10**places
    whole, rem = divmod(q.numerator * scale, q.denominator)
    if 2 * rem >= q.denominator:
        whole += 1
    return f"{whole // scale}.{whole % scale:0{places}d}"


def dumps(obj: object, level: int = 0) -> str:
    """Deterministic JSON text: sorted keys, lists of scalars on one line, no floats."""
    if obj is None or isinstance(obj, (str, bool, int)):
        return json.dumps(obj, ensure_ascii=True)
    pad = " " * level
    if isinstance(obj, list):
        if all(x is None or isinstance(x, (str, bool, int)) for x in obj):
            return "[" + ", ".join(json.dumps(x, ensure_ascii=True) for x in obj) + "]"
        return "[\n" + ",\n".join(pad + " " + dumps(x, level + 1) for x in obj) + "\n" + pad + "]"
    require(isinstance(obj, dict), f"Unsupported value: {type(obj).__name__}")
    if not obj:
        return "{}"
    items = [pad + " " + json.dumps(k, ensure_ascii=True) + ": " + dumps(obj[k], level + 1) for k in sorted(obj)]
    return "{\n" + ",\n".join(items) + "\n" + pad + "}"


def lean_sources_sha256(project_dir: Path, root_module: str) -> str:
    """SHA-256 over the Lean sources of a library (relative path and content of every file)."""
    files = [project_dir / f"{root_module}.lean"] + sorted((project_dir / root_module).rglob("*.lean"))
    hasher = hashlib.sha256()
    for path in files:
        require(path.is_file(), f"Missing Lean source {path.name}")
        hasher.update(path.relative_to(project_dir).as_posix().encode("utf-8"))
        hasher.update(b"\x00")
        hasher.update(path.read_bytes())
        hasher.update(b"\x00")
    return hasher.hexdigest()


# --------------------------------------------------------------------------------------
# Step 1: arithmetic re-check of one report (no import from the verge package)
# --------------------------------------------------------------------------------------


def di1_verdict(lemma_axioms: list[str], hosts: list[dict]) -> bool:
    """DI-1: no rewritten declaration gains an axiom; the lemma stays inside the host union."""
    union: set[str] = set()
    for h in hosts:
        union.update(h["old_axioms"])
        if not set(h["new_axioms"]) <= set(h["old_axioms"]):
            return False
    return set(lemma_axioms) <= union


def check_report(rep: dict, label: str) -> dict:
    """Re-derives the aggregates of one scan report from its records; returns summary facts."""
    require(rep["schema_version"] == REPORT_SCHEMA, f"{label}: unexpected schema_version")
    require(rep["kernel_selftest"] == {"ill_typed_rejected": True, "well_typed_accepted": True}, f"{label}: kernel self-test")
    theorems = rep["declarations"]
    lemmas = rep["lemmas"]
    motifs = rep["accepted_motifs"]
    n_libs = len(rep["libraries"])

    # K before and after, re-summed
    types_total = sum(t["type_nodes"] for t in theorems)
    values_before = sum(t["value_nodes_before"] for t in theorems)
    values_after = sum(t["value_nodes_after"] for t in theorems)
    lemma_total = sum(m["type_nodes"] + m["value_nodes_final"] for m in lemmas)
    require(rep["k_before"] == types_total + values_before, f"{label}: K_before is not the sum of the theorem sizes")
    require(rep["k_after"] == types_total + values_after + lemma_total, f"{label}: K_after is not the sum of the final sizes")
    require(rep["delta_k_total"] == rep["k_before"] - rep["k_after"], f"{label}: delta_k_total")
    require(rep["k_after"] > 0, f"{label}: K_after must be positive")

    # read-back of the final constants
    readback = 0
    for rec in theorems:
        require(rec["statement_equals_original"] is True, f"{label}: statement of {rec['name']} changed")
        require(rec["type_nodes_readback"] == rec["type_nodes"], f"{label}: type read-back of {rec['name']}")
        require(rec["value_nodes_readback"] == rec["value_nodes_after"], f"{label}: value read-back of {rec['name']}")
        readback += rec["type_nodes_readback"] + rec["value_nodes_readback"]
    for rec in lemmas:
        require(rec["type_nodes_readback"] == rec["type_nodes"], f"{label}: type read-back of {rec['name']}")
        require(rec["value_nodes_readback"] == rec["value_nodes_final"], f"{label}: value read-back of {rec['name']}")
        readback += rec["type_nodes_readback"] + rec["value_nodes_readback"]
    require(rep["readback"]["k_after_readback"] == readback == rep["k_after"], f"{label}: read-back K_after")
    require(rep["readback"]["declarations_checked"] == len(theorems) + len(lemmas), f"{label}: read-back count")

    # replay of the extractions
    size = {t["name"]: t["value_nodes_before"] for t in theorems}
    home = {t["name"]: {t["library"]} for t in theorems}
    require(len(size) == len(theorems), f"{label}: duplicate theorem names")
    require(len(motifs) == len(lemmas), f"{label}: motifs and lemmas differ in number")
    k = rep["k_before"]
    delta_sum = 0
    upstream: dict[str, bool] = {}
    for i, m in enumerate(motifs):
        require(m["index"] == i and m["kernel_checked"] is True, f"{label}: motif {i} index / kernel flag")
        drop = 0
        libs: set[int] = set()
        per_lib = [0] * n_libs
        in_lemmas = 0
        require(len(m["hosts"]) >= 1, f"{label}: motif {i} has no host")
        for h in m["hosts"]:
            name = h["name"]
            require(name in size and size[name] == h["value_nodes_before"], f"{label}: motif {i}: size chain at {name}")
            require(h["instances"] >= 1, f"{label}: motif {i}: host without instance")
            require(h["libraries"] == sorted(home[name]), f"{label}: motif {i}: host libraries of {name}")
            drop += h["value_nodes_before"] - h["value_nodes_after"]
            size[name] = h["value_nodes_after"]
            libs |= home[name]
            if h["is_lemma"]:
                in_lemmas += h["instances"]
            else:
                require(len(home[name]) == 1, f"{label}: theorem {name} in several libraries")
                per_lib[min(home[name])] += h["instances"]
        cost = m["type_nodes"] + m["value_nodes"]
        require(m["lemma_cost"] == cost, f"{label}: motif {i}: lemma cost")
        require(m["measured_delta_k"] == drop - cost, f"{label}: motif {i}: Delta_K is not reproduced by the sizes")
        require(m["measured_delta_k"] > 0, f"{label}: motif {i}: accepted without positive Delta_K")
        k -= m["measured_delta_k"]
        delta_sum += m["measured_delta_k"]
        require(m["cumulative_k"] == k, f"{label}: motif {i}: cumulative K")
        require(m["libraries"] == sorted(libs), f"{label}: motif {i}: library set")
        require(m["cross_library"] is (len(libs) > 1), f"{label}: motif {i}: cross_library flag")
        require(m["instances_by_library"] == per_lib, f"{label}: motif {i}: instances per library")
        require(m["instances_in_lemmas"] == in_lemmas, f"{label}: motif {i}: instances in lemmas")
        require(m["instances_total"] == sum(per_lib) + in_lemmas == m["occurrences"], f"{label}: motif {i}: instance total")
        require(len(m["constants_from_library"]) == n_libs, f"{label}: motif {i}: constants_from_library")
        require(all(name in upstream for name in m["earlier_lemmas_used"]), f"{label}: motif {i}: unknown earlier lemma")
        # a lemma can sit upstream of every target library iff it mentions no constant of a
        # target library and only earlier lemmas that can sit there too
        upstream[m["lemma"]] = sum(m["constants_from_library"]) == 0 and all(
            upstream[name] for name in m["earlier_lemmas_used"]
        )
        admitted = di1_verdict(m["lemma_axioms"], m["hosts"])
        require(admitted and m["di1"]["admitted"] is True, f"{label}: motif {i}: DI-1 verdict")
        require(m["di1"]["verdict"] == "ADMITTED", f"{label}: motif {i}: DI-1 verdict text")
        lm = lemmas[i]
        require(lm["name"] == m["lemma"], f"{label}: motif {i}: lemma name")
        require((lm["type_nodes"], lm["value_nodes_at_acceptance"]) == (m["type_nodes"], m["value_nodes"]), f"{label}: motif {i}: lemma sizes")
        size[m["lemma"]] = m["value_nodes"]
        home[m["lemma"]] = libs
    require(k == rep["k_after"], f"{label}: K_before minus the measured Delta_K values is not K_after")
    require(delta_sum == rep["delta_k_total"], f"{label}: measured Delta_K values do not add up to delta_k_total")
    for t in theorems:
        require(size[t["name"]] == t["value_nodes_after"], f"{label}: final size of {t['name']}")
    for lm in lemmas:
        require(size[lm["name"]] == lm["value_nodes_final"], f"{label}: final size of {lm['name']}")
        require(lm["libraries"] == sorted(home[lm["name"]]), f"{label}: libraries of {lm['name']}")
        require(lm["cross_library"] is (len(lm["libraries"]) > 1), f"{label}: cross flag of {lm['name']}")
    require((rep["k_after"] < rep["k_before"]) is (len(motifs) > 0), f"{label}: K decreases iff a motif was accepted")

    # exact ratios
    ratio = Fraction(rep["k_before"], rep["k_after"])
    saving = Fraction(rep["delta_k_total"], rep["k_before"])
    require(Fraction(rep["ratio_k_before_over_k_after_exact"]) == ratio, f"{label}: exact ratio")
    require(rep["ratio_k_before_over_k_after_decimal_6dp"] == decimal_str(ratio, 6), f"{label}: decimal ratio")
    require(Fraction(rep["saving_fraction_exact"]) == saving, f"{label}: saving fraction")
    require(rep["saving_percent_decimal_3dp"] == decimal_str(saving * 100, 3), f"{label}: saving percent")

    # rejections and per-round bookkeeping
    cols = rep["rejected_columns"]
    rows = [dict(zip(cols, row)) for row in rep["rejected_rows"]]
    require(all(len(row) == len(cols) for row in rep["rejected_rows"]), f"{label}: malformed rejected row")
    require(all(r["measured_delta_k"] <= 0 for r in rows), f"{label}: rejected row with positive Delta_K")
    details = rep["rejected_details"]
    kernel_rej = [d for d in details if d["reason"] == "kernel_rejected"]
    di1_rej = [d for d in details if d["reason"] == "di1_axiom_inflation"]
    require(len(kernel_rej) + len(di1_rej) == len(details), f"{label}: unknown rejection reason")
    for d in di1_rej:
        require(not di1_verdict(d["lemma_axioms"], d["hosts"]), f"{label}: DI-1 rejection is not reproduced")
        require(d["di1"]["admitted"] is False, f"{label}: stored DI-1 rejection")
    require(all(d["measured_delta_k"] > 0 for d in details), f"{label}: gate rejection without positive Delta_K")
    c = rep["counts"]
    null_rows = [r for r in rows if r["estimate"] > 0]
    expected_counts = {
        "accepted_motifs": len(motifs),
        "accepted_cross_library": sum(1 for m in motifs if len(m["libraries"]) > 1),
        "accepted_estimate_not_positive": sum(1 for m in motifs if m["estimate"] <= 0),
        "measurements": len(motifs) + len(rows) + len(details),
        "rejected_measured_not_positive": len(rows),
        "rejected_measured_not_positive_estimate_positive": len(null_rows),
        "rejected_measured_not_positive_estimate_not_positive": len(rows) - len(null_rows),
        "distinct_motifs_rejected_measured_not_positive": len({r["motif_uid"] for r in rows}),
        "distinct_motifs_rejected_estimate_positive": len({r["motif_uid"] for r in null_rows}),
        "rejected_kernel": len(kernel_rej),
        "rejected_di1": len(di1_rej),
    }
    for key, value in expected_counts.items():
        require(c[key] == value, f"{label}: counts.{key} is {c[key]}, recomputed {value}")
    rounds = rep["rounds"]
    caps = rep["caps"]
    require(len(rounds) <= caps["max_rounds"] and c["measurements"] <= caps["max_measurements"], f"{label}: caps exceeded")
    for i, r in enumerate(rounds):
        require(r["round"] == i, f"{label}: round index")
        require(
            r["groups"] == r["single_occurrence"] + r["excluded_after_gate_rejection"] + r["untypable"] + r["candidates"],
            f"{label}: round {i}: groups not accounted for",
        )
        require(
            r["candidates"] == r["dropped_by_candidate_cap"] + r["cached_not_positive"] + r["measured"] + r["not_examined"],
            f"{label}: round {i}: candidates not accounted for",
        )
        acc = sum(1 for m in motifs if m["round"] == i)
        gate = sum(1 for d in details if d["round"] == i)
        require(acc == (1 if r["accepted"] else 0) and gate == r["gate_rejected"], f"{label}: round {i}: outcome flags")
        require(r["measured"] == acc + gate + sum(1 for x in rows if x["round"] == i), f"{label}: round {i}: measurements")
        require(r["accepted"] or i == len(rounds) - 1, f"{label}: round {i} accepted nothing but is not the last")
        require(r["pruned_unique_shape"] <= r["occurrences"], f"{label}: round {i}: unique shapes")
    stop = rep["stop_reason"]
    require(stop in (NO_CANDIDATE, "max_rounds", "max_measurements"), f"{label}: unknown stop reason")
    if stop == NO_CANDIDATE:
        require(len(rounds) >= 1 and rounds[-1]["accepted"] is False, f"{label}: stop reason contradicts the last round")
    sweep = stop == NO_CANDIDATE and rounds[-1]["not_examined"] == 0 and rounds[-1]["dropped_by_candidate_cap"] == 0
    require(rep["final_sweep_complete"] is sweep, f"{label}: final_sweep_complete")

    # audit of the single-instance groups
    audit = rep["audit"]
    if audit is not None:
        require(audit["measured"] == audit["audited"] - audit["untypable"], f"{label}: audit counts")
        require(
            audit["groups_total"] == audit["single_occurrence_groups"] + audit["groups_with_two_or_more_occurrences"],
            f"{label}: audit groups",
        )
        require(audit["exhaustive"] is (audit["audited"] == audit["single_occurrence_groups"]), f"{label}: audit exhaustive flag")
        if rounds and rounds[-1]["accepted"] is False and audit["shape_prefilter_violations"] == 0:
            last = rounds[-1]
            require(audit["occurrences"] == last["occurrences"], f"{label}: audit occurrences")
            require(
                audit["groups_with_two_or_more_occurrences"]
                == last["candidates"] + last["excluded_after_gate_rejection"] + last["untypable"],
                f"{label}: the shape pre-filter changed the repeated groups",
            )
            require(
                audit["single_occurrence_groups"] == last["single_occurrence"] + last["pruned_unique_shape"],
                f"{label}: the shape pre-filter changed the single-instance groups",
            )

    # per-library and cross-library breakdown
    attributed = 0
    delta_single = 0
    for lib in rep["libraries"]:
        i = lib["index"]
        mine = [t for t in theorems if t["library"] == i]
        own_lemmas = [m for m in lemmas if m["libraries"] == [i]]
        own_motifs = [m for m in motifs if m["libraries"] == [i]]
        expected_lib = {
            "user_theorems": len(mine),
            "type_nodes_total": sum(t["type_nodes"] for t in mine),
            "value_nodes_total_before": sum(t["value_nodes_before"] for t in mine),
            "k_before": sum(t["type_nodes"] + t["value_nodes_before"] for t in mine),
            "k_after_theorems": sum(t["type_nodes"] + t["value_nodes_after"] for t in mine),
            "lemma_cost_single_library": sum(m["type_nodes"] + m["value_nodes_final"] for m in own_lemmas),
            "accepted_motifs_single_library": len(own_motifs),
            "measured_delta_k_single_library": sum(m["measured_delta_k"] for m in own_motifs),
        }
        for key, value in expected_lib.items():
            require(lib[key] == value, f"{label}: library {i}: {key} is {lib[key]}, recomputed {value}")
        require(
            lib["k_after_attributed"] == lib["k_after_theorems"] + lib["lemma_cost_single_library"],
            f"{label}: library {i}: attributed K_after",
        )
        attributed += lib["k_after_attributed"]
        delta_single += lib["measured_delta_k_single_library"]
    cross_lemmas = [m for m in lemmas if len(m["libraries"]) > 1]
    cross_motifs = [m for m in motifs if len(m["libraries"]) > 1]
    cross = rep["cross_library"]
    require(cross["accepted_motifs"] == len(cross_motifs), f"{label}: cross-library motif count")
    require(cross["measured_delta_k"] == sum(m["measured_delta_k"] for m in cross_motifs), f"{label}: cross-library Delta_K")
    require(
        cross["lemma_cost_final"] == sum(m["type_nodes"] + m["value_nodes_final"] for m in cross_lemmas),
        f"{label}: cross-library lemma cost",
    )
    require(sum(lib["k_before"] for lib in rep["libraries"]) == rep["k_before"], f"{label}: per-library K_before")
    require(attributed + cross["lemma_cost_final"] == rep["k_after"], f"{label}: per-library K_after")
    require(delta_single + cross["measured_delta_k"] == rep["delta_k_total"], f"{label}: per-library Delta_K")

    # library-level DI-1
    before: set[str] = set()
    for t in theorems:
        before.update(t["axioms"])
    after: set[str] = set()
    latest = {t["name"]: t["axioms"] for t in theorems}
    for m in motifs:
        for h in m["hosts"]:
            latest[h["name"]] = h["new_axioms"]
        latest[m["lemma"]] = m["lemma_axioms"]
    for axioms in latest.values():
        after.update(axioms)
    di1 = rep["di1"]
    require(di1["axiom_union_before"] == sorted(before) and di1["axiom_union_after"] == sorted(after), f"{label}: axiom unions")
    require(after <= before and di1["all_admitted"] is True and di1["verdict"] == "ADMITTED", f"{label}: library DI-1 verdict")
    require(di1["motifs_checked"] == len(motifs), f"{label}: DI-1 motif count")
    require(di1["rewritten_declarations_checked"] == sum(len(m["hosts"]) for m in motifs), f"{label}: DI-1 host count")

    short = [m for m in motifs if m["value_nodes"] <= m["type_nodes"]]
    facts = {
        "libraries": [lib["root_module"] for lib in rep["libraries"]],
        "user_theorems": len(theorems),
        "user_theorems_by_library": [lib["user_theorems"] for lib in rep["libraries"]],
        "target_modules_by_library": [lib["target_modules_count"] for lib in rep["libraries"]],
        "type_nodes_total": types_total,
        "value_nodes_total_before": values_before,
        "k_before": rep["k_before"],
        "k_after": rep["k_after"],
        "delta_k_total": rep["delta_k_total"],
        "ratio_k_before_over_k_after_exact": rep["ratio_k_before_over_k_after_exact"],
        "ratio_k_before_over_k_after_decimal_6dp": rep["ratio_k_before_over_k_after_decimal_6dp"],
        "saving_percent_decimal_3dp": rep["saving_percent_decimal_3dp"],
        "k_before_by_library": [lib["k_before"] for lib in rep["libraries"]],
        "k_after_attributed_by_library": [lib["k_after_attributed"] for lib in rep["libraries"]],
        "measured_delta_k_single_library": [lib["measured_delta_k_single_library"] for lib in rep["libraries"]],
        "accepted_motifs": len(motifs),
        "accepted_cross_library": len(cross_motifs),
        "cross_library_measured_delta_k": cross["measured_delta_k"],
        "cross_library_lemmas_without_target_library_constants": sum(1 for m in cross_motifs if upstream[m["lemma"]]),
        "single_library_lemmas_without_target_library_constants": sum(
            1 for m in motifs if len(m["libraries"]) == 1 and upstream[m["lemma"]]
        ),
        # lemmas whose proof term is no larger than their statement (specialisations of existing lemmas)
        "lemmas_with_value_not_larger_than_type": len(short),
        "measured_delta_k_of_lemmas_with_value_not_larger_than_type": sum(m["measured_delta_k"] for m in short),
        "measured_delta_k_of_the_other_lemmas": sum(m["measured_delta_k"] for m in motifs) - sum(m["measured_delta_k"] for m in short),
        "rounds": len(rounds),
        "last_round_measured": rounds[-1]["measured"] if rounds else None,
        "last_round_carried_over_not_positive": rounds[-1]["cached_not_positive"] if rounds else None,
        "measurements": c["measurements"],
        "distinct_motifs_measured": c["distinct_motifs_measured"],
        "rejected_measured_not_positive": len(rows),
        "rejected_measured_not_positive_estimate_positive": len(null_rows),
        "rejected_measured_not_positive_estimate_not_positive": len(rows) - len(null_rows),
        "distinct_motifs_rejected_estimate_positive": c["distinct_motifs_rejected_estimate_positive"],
        "largest_estimate_among_rejected": max((r["estimate"] for r in rows), default=None),
        "accepted_estimate_not_positive": c["accepted_estimate_not_positive"],
        "rejected_kernel": len(kernel_rej),
        "rejected_di1": len(di1_rej),
        "stop_reason": stop,
        "final_sweep_complete": sweep,
        "last_round_candidates": rounds[-1]["candidates"] if rounds else None,
        "di1_verdict": di1["verdict"],
        "axiom_union_before": di1["axiom_union_before"],
        "axiom_union_after": di1["axiom_union_after"],
        "theorems_with_mdata": sum(1 for t in theorems if t["value_has_mdata"]),
        "scan": dict(rep["scan"]),
        "caps": dict(caps),
        "audit": None if audit is None else dict(audit),
        "motifs": [
            {
                "index": m["index"],
                "statement": m["statement"],
                "type_nodes": m["type_nodes"],
                "value_nodes": m["value_nodes"],
                "instances_total": m["instances_total"],
                "instances_by_library": m["instances_by_library"],
                "instances_in_lemmas": m["instances_in_lemmas"],
                "rewritten_declarations": len(m["hosts"]),
                "estimate": m["estimate"],
                "measured_delta_k": m["measured_delta_k"],
                "cumulative_k": m["cumulative_k"],
                "cross_library": m["cross_library"],
                "constants_from_library": m["constants_from_library"],
                "earlier_lemmas_used": len(m["earlier_lemmas_used"]),
            }
            for m in motifs
        ],
    }
    return facts


# --------------------------------------------------------------------------------------
# Certificate-level checks and facts
# --------------------------------------------------------------------------------------


def check_certificate(cert: dict) -> dict:
    require(cert["schema_version"] == CERT_SCHEMA, "Unexpected certificate schema_version")
    require(cert["scan_caps"] == SCAN_CAPS, "Certificate caps differ from the caps of this verifier")
    require(sorted(cert["reports"]) == sorted(REPORT_KEYS), "Certificate does not hold the three reports")
    hone = cert["sources"]["HoneCore"]
    require(
        (hone["repository"], hone["commit"], hone["branch"]) == (HONE_REPOSITORY, HONE_COMMIT, HONE_BRANCH),
        "HoneCore provenance differs from the one recorded in this verifier",
    )
    facts = {}
    for key in REPORT_KEYS:
        rep = cert["reports"][key]
        facts[key] = check_report(rep, key)
        require(rep["caps"] == SCAN_CAPS, f"{key}: report caps differ from the certificate caps")
        require(rep["toolchain"] == cert["toolchain"], f"{key}: toolchain mismatch")
        require(rep["fault_injection"] is None, f"{key}: fault injection active in a certificate report")
        require("+".join(facts[key]["libraries"]) == key, f"{key}: library list mismatch")

    # the same theorem has the same sizes in every report it occurs in
    both = cert["reports"]["VergeCore+HoneCore"]
    joint = {(t["library"], t["name"]): (t["type_nodes"], t["value_nodes_before"], t["axioms"]) for t in both["declarations"]}
    seen = 0
    for lib_index, key in enumerate(["VergeCore", "HoneCore"]):
        for t in cert["reports"][key]["declarations"]:
            require(
                joint.get((lib_index, t["name"])) == (t["type_nodes"], t["value_nodes_before"], t["axioms"]),
                f"Sizes of {t['name']} differ between the {key} report and the joint report",
            )
            seen += 1
    require(seen == len(joint), "The joint report holds theorems that are in neither single report")
    v, h, vh = facts["VergeCore"], facts["HoneCore"], facts["VergeCore+HoneCore"]
    require(vh["k_before"] == v["k_before"] + h["k_before"], "K_before is not additive over the two libraries")
    require(vh["k_before_by_library"] == [v["k_before"], h["k_before"]], "Per-library K_before of the joint report")

    # threshold sensitivity summaries
    sens = cert["threshold_sensitivity"]
    require(sorted(sens) == sorted(SENSITIVITY_THRESHOLDS), "Unexpected sensitivity keys")
    for key, thresholds in SENSITIVITY_THRESHOLDS.items():
        rows = sens[key]
        require([r["min_tree_nodes"] for r in rows] == thresholds, f"{key}: sensitivity thresholds")
        for r in rows:
            require(r["k_before"] == facts[key]["k_before"], f"{key}: K_before must not depend on the threshold")
            require(r["delta_k_total"] == r["k_before"] - r["k_after"], f"{key}: sensitivity Delta_K")
            require(r["k_after"] <= r["k_before"], f"{key}: sensitivity K_after exceeds K_before")

    blocks = [
        m
        for m in cert["reports"]["VergeCore"]["accepted_motifs"]
        if sorted(h["name"] for h in m["hosts"]) == SIGNED_ARITH_HOSTS
    ]
    signed_arith = {
        "theorems": SIGNED_ARITH_HOSTS,
        "motifs_with_exactly_these_hosts": len(blocks),
        "statements": [m["statement"] for m in blocks],
        "type_nodes": [m["type_nodes"] for m in blocks],
        "value_nodes": [m["value_nodes"] for m in blocks],
        "instances_per_theorem": [sorted({h["instances"] for h in m["hosts"]}) for m in blocks],
        "measured_delta_k": [m["measured_delta_k"] for m in blocks],
        "measured_delta_k_sum": sum(m["measured_delta_k"] for m in blocks),
    }
    cross_statements = [m["statement"] for m in both["accepted_motifs"] if m["cross_library"]]
    return {
        "reports": facts,
        "signed_arith_blocks": signed_arith,
        "cross_library_statements": cross_statements,
        "joint_versus_separate": {
            "k_before_sum_of_separate": v["k_before"] + h["k_before"],
            "k_after_sum_of_separate": v["k_after"] + h["k_after"],
            "k_after_joint": vh["k_after"],
            "delta_k_sum_of_separate": v["delta_k_total"] + h["delta_k_total"],
            "delta_k_joint": vh["delta_k_total"],
            "delta_k_joint_minus_separate": vh["delta_k_total"] - v["delta_k_total"] - h["delta_k_total"],
        },
        "threshold_sensitivity": sens,
        "headline_min_tree_nodes": SCAN_CAPS["min_tree_nodes"],
    }


# --------------------------------------------------------------------------------------
# Step 2: regeneration with the scanner (the only part that imports the verge package)
# --------------------------------------------------------------------------------------


def _scanner():
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from verge.lean_motif_scanner import scan_motifs

    return scan_motifs


def _project_list(key: str, hone_dir: Path | None) -> list[tuple[Path, str]]:
    projects = {"VergeCore": (REPO_ROOT / "lean", "VergeCore")}
    if hone_dir is not None:
        projects["HoneCore"] = (hone_dir, "HoneCore")
    return [projects[name] for name in key.split("+")]


def run_report(key: str, hone_dir: Path | None) -> dict:
    return _scanner()(
        _project_list(key, hone_dir),
        min_tree_nodes=SCAN_CAPS["min_tree_nodes"],
        max_rounds=SCAN_CAPS["max_rounds"],
        max_measurements=SCAN_CAPS["max_measurements"],
        max_candidates_per_round=SCAN_CAPS["max_candidates_per_round"],
        audit_singles_cap=SCAN_CAPS["audit_singles_cap"],
    )


def run_sensitivity(key: str, hone_dir: Path | None) -> list[dict]:
    rows = []
    for threshold in SENSITIVITY_THRESHOLDS[key]:
        rep = _scanner()(
            _project_list(key, hone_dir),
            min_tree_nodes=threshold,
            max_rounds=SCAN_CAPS["max_rounds"],
            max_measurements=SCAN_CAPS["max_measurements"],
            max_candidates_per_round=SCAN_CAPS["max_candidates_per_round"],
        )
        rows.append(
            {
                "min_tree_nodes": threshold,
                "k_before": rep["k_before"],
                "k_after": rep["k_after"],
                "delta_k_total": rep["delta_k_total"],
                "accepted_motifs": rep["counts"]["accepted_motifs"],
                "accepted_cross_library": rep["counts"]["accepted_cross_library"],
                "measurements": rep["counts"]["measurements"],
                "proof_subterm_occurrences": rep["scan"]["proof_subterm_occurrences"],
                "subterm_roots_below_min_tree": rep["scan"]["subterm_roots_below_min_tree"],
                "stop_reason": rep["stop_reason"],
                "final_sweep_complete": rep["final_sweep_complete"],
            }
        )
    return rows


def hone_directory() -> Path | None:
    raw = os.environ.get(HONE_ENV, "")
    if not raw:
        return None
    path = Path(raw).resolve()
    require(path.is_dir(), f"{HONE_ENV} does not name a directory")
    return path


def build_certificate(hone_dir: Path) -> dict:
    toolchain = (REPO_ROOT / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    return {
        "schema_version": CERT_SCHEMA,
        "toolchain": toolchain,
        "scan_caps": dict(SCAN_CAPS),
        "sources": {
            "VergeCore": {
                "location": "directory lean/ of this repository",
                "root_module": "VergeCore",
                "lean_sources_sha256": lean_sources_sha256(REPO_ROOT / "lean", "VergeCore"),
            },
            "HoneCore": {
                "repository": HONE_REPOSITORY,
                "commit": HONE_COMMIT,
                "branch": HONE_BRANCH,
                "directory": "lean",
                "root_module": "HoneCore",
                "environment_variable": HONE_ENV,
                "lean_sources_sha256": lean_sources_sha256(hone_dir, "HoneCore"),
            },
        },
        "reports": {key: run_report(key, hone_dir) for key in REPORT_KEYS},
        "threshold_sensitivity": {key: run_sensitivity(key, hone_dir) for key in sorted(SENSITIVITY_THRESHOLDS)},
    }


def check_changed_sources_report(rep: dict, key: str) -> dict:
    """Structural checks for a report regenerated from VergeCore sources that differ from the ones
    the certificate was generated from: the arithmetic re-check, every gate clean, the search run
    to completion. The counts are not compared with the certificate."""
    facts = check_report(rep, key)
    c = rep["counts"]
    require(c["rejected_kernel"] == 0 and c["rejected_di1"] == 0, f"{key}: a gate rejected an extraction")
    require(rep["stop_reason"] == NO_CANDIDATE, f"{key}: the search stopped at a cap ({rep['stop_reason']})")
    require(rep["final_sweep_complete"] is True, f"{key}: the last round was not measured completely")
    require(rep["audit"]["shape_prefilter_violations"] == 0, f"{key}: the shape pre-filter split a motif")
    require(rep["audit"]["positive_measured_delta_k"] == 0, f"{key}: a single-instance motif has a positive Delta_K")
    return {"k_before": facts["k_before"], "k_after": facts["k_after"], "accepted_motifs": c["accepted_motifs"]}


def regenerate_and_compare(cert: dict, hone_dir: Path | None) -> tuple[list[str], list[str], dict]:
    """Regenerates the reports. When the VergeCore sources equal the recorded ones, every
    regenerated report must equal the certificate. When they differ (VergeCore changed after the
    certificate was generated), the reports that contain VergeCore are checked structurally only
    and listed separately, with their current K values; the threshold rows are not regenerated."""
    regenerated: list[str] = []
    skipped: list[str] = []
    changed: dict = {}
    same_sources = (
        lean_sources_sha256(REPO_ROOT / "lean", "VergeCore") == cert["sources"]["VergeCore"]["lean_sources_sha256"]
    )
    if hone_dir is not None:
        require(
            lean_sources_sha256(hone_dir, "HoneCore") == cert["sources"]["HoneCore"]["lean_sources_sha256"],
            f"The directory named by {HONE_ENV} does not hold the HoneCore sources recorded in the certificate",
        )
    for key in REPORT_KEYS:
        if "HoneCore" in key and hone_dir is None:
            skipped.append(key)
            continue
        if not same_sources and "VergeCore" in key:
            changed[key] = check_changed_sources_report(run_report(key, hone_dir), key)
            continue
        require(run_report(key, hone_dir) == cert["reports"][key], f"Regenerated {key} report differs from the certificate")
        regenerated.append(key)
    for key in sorted(SENSITIVITY_THRESHOLDS):
        label = f"threshold_sensitivity:{key}"
        if ("HoneCore" in key and hone_dir is None) or not same_sources:
            skipped.append(label)
            continue
        require(
            run_sensitivity(key, hone_dir) == cert["threshold_sensitivity"][key],
            f"Regenerated threshold sensitivity for {key} differs from the certificate",
        )
        regenerated.append(label)
    return regenerated, skipped, changed


# --------------------------------------------------------------------------------------
# Step 3: every number in PROOF.md must be printed by this script
# --------------------------------------------------------------------------------------

_NUMBER_RE = re.compile(r"(?<![A-Za-z0-9_.:/\-])-?\d+(?:[./]\d+)*(?![A-Za-z0-9_/]|\.\d|-[A-Za-z0-9])")


def numeric_tokens(text: str) -> set[str]:
    """Free-standing numbers of a text (integers, p/q, decimals); digits inside identifiers are not numbers."""
    return set(_NUMBER_RE.findall(text))


def without_prior_art(text: str) -> str:
    """PROOF.md without its "## Prior art" section, whose numbers are citations (years, arXiv
    identifiers), not results."""
    start = text.find("\n## Prior art\n")
    if start < 0:
        return text
    end = text.find("\n## ", start + 1)
    return text[:start] + (text[end:] if end >= 0 else "\n")


def numbers_not_printed(text: str, printed: object) -> list[str]:
    """Numbers of `text` that do not occur among the numbers of the JSON rendering of `printed`."""
    available = numeric_tokens(json.dumps(printed, ensure_ascii=True, sort_keys=True))
    return sorted(numeric_tokens(text) - available)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify results/m3-motif-scanner/certificate.json.")
    parser.add_argument("--no-lean", action="store_true", help="Arithmetic re-check only; nothing is regenerated.")
    parser.add_argument("--write", action="store_true", help=f"Run the scanner and rewrite certificate.json ({HONE_ENV} required).")
    args = parser.parse_args(argv)
    require(not (args.write and args.no_lean), "--write needs Lean")

    hone_dir = hone_directory()
    if args.write:
        require(hone_dir is not None, f"--write needs {HONE_ENV}")
        cert = build_certificate(hone_dir)
        check_certificate(cert)
        CERT_PATH.write_text(dumps(cert) + "\n", encoding="utf-8")

    raw = CERT_PATH.read_bytes()
    cert = json.loads(raw.decode("utf-8"), parse_float=reject_float)
    facts = check_certificate(cert)

    changed: dict = {}
    if args.no_lean:
        regenerated: list[str] = []
        skipped = REPORT_KEYS + [f"threshold_sensitivity:{key}" for key in sorted(SENSITIVITY_THRESHOLDS)]
        reason = "--no-lean was given: nothing was regenerated"
    else:
        regenerated, skipped, changed = regenerate_and_compare(cert, hone_dir)
        reasons = []
        if hone_dir is None:
            reasons.append(f"{HONE_ENV} is not set: the second library was not supplied")
        if changed:
            reasons.append("the VergeCore sources differ from the recorded ones: reports containing VergeCore were checked structurally only")
        reason = "; ".join(reasons) if reasons else None

    output = {
        "verdict": "PASS",
        "certificate_sha256": hashlib.sha256(raw).hexdigest(),
        "arithmetic_rechecked": REPORT_KEYS,
        "regenerated_and_equal": regenerated,
        "not_regenerated": skipped,
        "not_regenerated_reason": reason,
        "structurally_checked_on_changed_vergecore_sources": changed,
        "toolchain": cert["toolchain"],
        "lean_version": cert["toolchain"].rsplit(":v", 1)[-1],
        "sources": cert["sources"],
        "hone_commit_short": HONE_COMMIT[:7],
        "facts": facts,
    }
    missing = numbers_not_printed(without_prior_art(PROOF_PATH.read_text(encoding="utf-8")), output)
    require(not missing, f"PROOF.md states numbers that this script does not print: {missing}")
    output["proof_md_numbers_all_printed"] = True
    print(dumps(output))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CertificateError as exc:
        print(f"VERIFICATION_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
