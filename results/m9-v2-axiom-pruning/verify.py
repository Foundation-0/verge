#!/usr/bin/env python3
"""
Verifier for results/m9-v2-axiom-pruning.

Part A (always runs, imports nothing from the verge package): re-derives every count in
certificate.json from the per-reduction name lists stored in the same file, checks that every
recorded reduction is a strict subset step, and feeds tampered copies of the certificate to the
same checker. There is one tampered copy per check of the checker, and each must be rejected by
the check it targets (matched by the message), so that a check that is removed or weakened makes
its control fail.

Part B (runs when `lake` is on PATH and the Lean project under lean/ is built): re-runs the
pruning metaprogram over every measured target with the Lean kernel in the loop. The regenerated
Init.Data.Nat and Init.Data.List entries and the ablation must equal the committed ones. The
VergeCore entry was generated at one repository commit (see PROOF.md); on the current tree Part B
requires the null result (no reduction, no kernel rejection, no axiom in a declaration with a
source range, every axiom-carrying constant a statement-level case) and reports whether the
committed counts still match. Controls require that a committed certificate differing in one
count, or a regenerated null target that violates one of these conditions, is rejected by the
check it targets. When Part B cannot run, the output says so in the field `lean_measurement`;
nothing is silently skipped.

Usage:
  python3 -I -B results/m9-v2-axiom-pruning/verify.py            # check
  python3 -I -B results/m9-v2-axiom-pruning/verify.py --require-lean  # fail if Part B cannot run
  python3 -I -B results/m9-v2-axiom-pruning/verify.py --no-lean  # Part A only
  python3 -I -B results/m9-v2-axiom-pruning/verify.py --write    # regenerate certificate.json

Exact arithmetic only: every quantity is an integer count.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
CERT_PATH = HERE / "certificate.json"
CERT_SCHEMA = "verge-m9v2-certificate-v1"

ALL_PASSES = ["P0", "P1", "P1X", "P2", "P3", "P4"]
NO_P4 = ["P0", "P1", "P1X", "P2", "P3"]

# (label, root module, module prefix, expect_null)
TARGETS = [
    ("Init.Data.Nat", "Init", "Init.Data.Nat", False),
    ("Init.Data.List", "Init", "Init.Data.List", False),
    ("VergeCore", "VergeCore", "VergeCore", True),
]
ABLATION_TARGETS = ["Init.Data.Nat", "Init.Data.List"]
# Targets whose regenerated entry must equal the committed one. The VergeCore entry is pinned for
# the repository commit it was generated at; when VergeCore grows, Part B checks the structure of
# the null result on the current tree instead and reports whether the pinned counts still match.
EXACT_TARGETS = ["Init.Data.Nat", "Init.Data.List"]

HISTOGRAM_TOP = 40
BLAME_TOP = 15

SUMMARY_KEYS = [
    "proof_constants",
    "theorems",
    "prop_typed_definitions",
    "with_source_range",
    "with_axioms",
    "with_axioms_and_source_range",
    "certified_reductions_total",
    "certified_reductions_theorems",
    "certified_reductions_prop_typed_definitions",
    "certified_reductions_with_source_range",
    "certified_reduction_steps_by_pass",
    "kept_rewrites_by_pass",
    "became_axiom_free",
    "kernel_rejected_candidates",
    "kernel_rejected_by_pass_and_reason",
    "discarded_candidates",
    "statement_carries_propext",
    "statement_is_prop_eq",
    "propext_left_and_p4_not_attempted_because_of_statement",
    "residual_axiom_counts",
    "iff_companions_built",
    "external_helpers_visited",
    "external_helpers_certified",
    "independent_check_covered",
    "independent_check_mismatches",
]


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def names_digest(names: list[str]) -> str:
    return hashlib.sha256("\n".join(names).encode("utf-8")).hexdigest()


def top_items(hist: dict, limit: int) -> list[list]:
    ranked = sorted(hist.items(), key=lambda kv: (-kv[1], kv[0]))
    return [[k, v] for k, v in ranked[:limit]]


# --------------------------------------------------------------------------------------------
# Part A: certificate self-consistency (no verge imports)
# --------------------------------------------------------------------------------------------


def check_entry(label: str, entry: dict, expect_null: bool) -> dict:
    s = entry["summary"]
    groups = entry["certified_reductions"]
    all_names: list[str] = []
    steps: dict[str, int] = {}
    axiom_free = 0
    seen_keys = set()
    for g in groups:
        before = list(g["before"])
        after = list(g["after"])
        chain = list(g["steps"])
        names = list(g["names"])
        require(before == sorted(set(before)), f"{label}: unsorted or repeated axioms in a 'before' set")
        require(after == sorted(set(after)), f"{label}: unsorted or repeated axioms in an 'after' set")
        require(set(after) < set(before), f"{label}: recorded reduction {before} -> {after} is not a strict subset")
        require(len(chain) >= 1, f"{label}: reduction group without a responsible pass")
        require(all(p in ALL_PASSES for p in chain), f"{label}: unknown pass in {chain}")
        require(len(chain) <= len(before) - len(after), f"{label}: more strict steps than axioms removed")
        require(names == sorted(set(names)) and len(names) >= 1, f"{label}: names not sorted and unique")
        require(g["count"] == len(names), f"{label}: group count {g['count']} != {len(names)} names")
        key = (tuple(before), tuple(after), tuple(chain))
        require(key not in seen_keys, f"{label}: duplicate reduction group {key}")
        seen_keys.add(key)
        all_names.extend(names)
        for p in chain:
            steps[p] = steps.get(p, 0) + len(names)
        if not after:
            axiom_free += len(names)
    require(len(all_names) == len(set(all_names)), f"{label}: a theorem appears in two reduction groups")
    ordered = sorted(all_names)
    require(
        s["certified_reductions_total"] == len(ordered),
        f"{label}: certified_reductions_total {s['certified_reductions_total']} != {len(ordered)} listed names",
    )
    require(
        s["certified_reduction_steps_by_pass"] == {p: steps[p] for p in ALL_PASSES if p in steps},
        f"{label}: per-pass step counts do not match the listed reductions",
    )
    require(s["became_axiom_free"] == axiom_free, f"{label}: became_axiom_free {s['became_axiom_free']} != {axiom_free}")
    require(
        entry["certified_reduction_names_sha256"] == names_digest(ordered),
        f"{label}: digest of the reduction name list does not match",
    )
    require(s["theorems"] + s["prop_typed_definitions"] == s["proof_constants"], f"{label}: kind counts")
    require(
        s["certified_reductions_theorems"] + s["certified_reductions_prop_typed_definitions"]
        == s["certified_reductions_total"],
        f"{label}: certified kind counts",
    )
    require(s["certified_reductions_total"] <= s["with_axioms"] <= s["proof_constants"], f"{label}: count order")
    require(s["certified_reductions_with_source_range"] <= s["with_axioms_and_source_range"], f"{label}: range counts")
    require(
        s["kernel_rejected_candidates"] == sum(s["kernel_rejected_by_pass_and_reason"].values()),
        f"{label}: kernel rejection counts",
    )
    require(
        s["with_axioms"] - s["became_axiom_free"] == entry["still_with_axioms"],
        f"{label}: still_with_axioms",
    )
    require(s["independent_check_mismatches"] == 0, f"{label}: the independent re-check disagreed")
    require(
        s["independent_check_covered"] == s["certified_reductions_total"] + s["external_helpers_certified"],
        f"{label}: the independent re-check did not cover every certified reduction",
    )
    for key in ("p4_give_up_top", "p4_companion_give_up_top"):
        rows = entry[key]
        require(rows == sorted(rows, key=lambda r: (-r[1], r[0])), f"{label}: {key} not ranked")
        require(sum(r[1] for r in rows) <= entry[key.replace("_top", "_total")], f"{label}: {key} exceeds its total")
    if expect_null:
        # an empty group list follows: every group has at least one name and the total counts them
        require(s["certified_reductions_total"] == 0, f"{label}: expected no reduction")
    return {
        "proof_constants": s["proof_constants"],
        "theorems": s["theorems"],
        "prop_typed_definitions": s["prop_typed_definitions"],
        "with_source_range": s["with_source_range"],
        "with_axioms": s["with_axioms"],
        "with_axioms_and_source_range": s["with_axioms_and_source_range"],
        "certified_reductions_total": s["certified_reductions_total"],
        "certified_reductions_theorems": s["certified_reductions_theorems"],
        "certified_reductions_prop_typed_definitions": s["certified_reductions_prop_typed_definitions"],
        "certified_reductions_with_source_range": s["certified_reductions_with_source_range"],
        "certified_reduction_steps_by_pass": {p: steps.get(p, 0) for p in ALL_PASSES},
        "became_axiom_free": s["became_axiom_free"],
        "still_with_axioms": entry["still_with_axioms"],
        "kernel_rejected_candidates": s["kernel_rejected_candidates"],
        "discarded_candidates": s["discarded_candidates"],
        "statement_carries_propext": s["statement_carries_propext"],
        "statement_is_prop_eq": s["statement_is_prop_eq"],
        "propext_left_and_p4_not_attempted_because_of_statement": s[
            "propext_left_and_p4_not_attempted_because_of_statement"
        ],
        "residual_axiom_counts": s["residual_axiom_counts"],
        "axiom_set_transitions": [
            {"before": g["before"], "after": g["after"], "steps": g["steps"], "count": g["count"]} for g in groups
        ],
        "iff_companions_built": s["iff_companions_built"],
        "external_helpers_visited": s["external_helpers_visited"],
        "external_helpers_certified": s["external_helpers_certified"],
        "independent_check_covered": s["independent_check_covered"],
        "independent_check_mismatches": s["independent_check_mismatches"],
        "p4_give_up_total": entry["p4_give_up_total"],
        "p4_give_up_distinct_keys": entry["p4_give_up_distinct_keys"],
        "p4_give_up_top10": entry["p4_give_up_top"][:10],
        "p4_give_up_by_class": entry["p4_give_up_by_class"],
        "p4_companion_give_up_top5": entry["p4_companion_give_up_top"][:5],
        "propext_blame_top10": entry["residual_blame_top"].get("propext", [])[:10],
    }


def check_certificate(cert: dict) -> dict:
    require(cert.get("schema_version") == CERT_SCHEMA, "unexpected certificate schema")
    require(cert["passes"] == ALL_PASSES, "unexpected pass list")
    require(sorted(cert["targets"]) == sorted(t[0] for t in TARGETS), "unexpected target list")
    out = {}
    for label, root, prefix, expect_null in TARGETS:
        entry = cert["targets"][label]
        require(entry["root_module"] == root, f"{label}: root module")
        require(entry["module_prefixes"] == [prefix], f"{label}: module prefix")
        out[label] = check_entry(label, entry, expect_null)
    ablation = {}
    for label in ABLATION_TARGETS:
        a = cert["ablation_without_p4"][label]
        full = cert["targets"][label]["summary"]
        require(a["passes"] == NO_P4, f"{label}: ablation pass list")
        require(a["proof_constants"] == full["proof_constants"], f"{label}: ablation target set differs")
        require(a["with_axioms"] == full["with_axioms"], f"{label}: ablation axiom counts differ")
        require(
            a["certified_reductions_total"] <= full["certified_reductions_total"],
            f"{label}: ablation without P4 found more reductions than the full run",
        )
        require("P4" not in a["certified_reduction_steps_by_pass"], f"{label}: P4 step in the no-P4 ablation")
        ablation[label] = {
            "certified_reductions_total": a["certified_reductions_total"],
            "became_axiom_free": a["became_axiom_free"],
            "certified_reduction_steps_by_pass": a["certified_reduction_steps_by_pass"],
            "kernel_rejected_candidates": a["kernel_rejected_candidates"],
        }
    out["ablation_without_p4"] = ablation
    return out


def _group(c: dict, label: str, ok) -> dict:
    for g in c["targets"][label]["certified_reductions"]:
        if ok(g):
            return g
    raise VerificationError(f"tamper control: no reduction group of {label} has the needed shape")


def _tampers() -> list:
    """(name, mutation, fragment of the message of the check that must reject it). Each mutation
    violates one check; the control passes only if that check is the one that rejects it."""
    nat = "Init.Data.Nat"
    lst = "Init.Data.List"

    def summ(label: str, key: str, delta: int):
        def m(c: dict) -> None:
            c["targets"][label]["summary"][key] += delta

        return m

    def t_before_unsorted(c):
        g = _group(c, nat, lambda g: len(g["before"]) >= 2)
        g["before"] = list(reversed(g["before"]))

    def t_after_repeated(c):
        g = _group(c, nat, lambda g: len(g["after"]) >= 1)
        g["after"] = g["after"] + g["after"][-1:]

    def t_not_subset(c):
        g = _group(c, nat, lambda g: True)
        g["after"] = list(g["before"])

    def t_no_pass(c):
        _group(c, nat, lambda g: True)["steps"] = []

    def t_unknown_pass(c):
        _group(c, nat, lambda g: True)["steps"] = ["P9"]

    def t_too_many_steps(c):
        g = _group(c, nat, lambda g: True)
        g["steps"] = [g["steps"][0]] * (len(g["before"]) - len(g["after"]) + 1)

    def t_names_unsorted(c):
        g = _group(c, nat, lambda g: len(g["names"]) >= 2)
        g["names"] = list(reversed(g["names"]))

    def t_group_count(c):
        _group(c, nat, lambda g: True)["count"] += 1

    def t_duplicate_group(c):
        g = copy.deepcopy(_group(c, nat, lambda g: True))
        g["names"] = ["~fabricated"]
        g["count"] = 1
        c["targets"][nat]["certified_reductions"].append(g)

    def t_name_twice(c):
        groups = c["targets"][nat]["certified_reductions"]
        second = groups[1]
        second["names"] = sorted(set(second["names"]) | {groups[0]["names"][0]})
        second["count"] = len(second["names"])

    def t_name_renamed(c):
        g = _group(c, lst, lambda g: True)
        g["names"] = g["names"][:-1] + [g["names"][-1] + "~"]

    def t_independent(c):
        c["targets"][nat]["summary"]["independent_check_mismatches"] = 1

    def t_give_up_order(c):
        rows = c["targets"][nat]["p4_give_up_top"]
        rows[0], rows[1] = rows[1], rows[0]

    def t_give_up_total(c):
        c["targets"][nat]["p4_give_up_total"] = 0

    def t_still(c):
        c["targets"][nat]["still_with_axioms"] += 1

    def t_with_axioms_order(c):
        s = c["targets"][nat]["summary"]
        s["with_axioms"] = s["proof_constants"] + 1

    def t_range_order(c):
        s = c["targets"][nat]["summary"]
        s["certified_reductions_with_source_range"] = s["with_axioms_and_source_range"] + 1

    def t_null(c):
        e = c["targets"]["VergeCore"]
        s = e["summary"]
        e["certified_reductions"] = [
            {"before": ["propext"], "after": [], "steps": ["P4"], "count": 1, "names": ["VergeCore.fake"]}
        ]
        e["certified_reduction_names_sha256"] = names_digest(["VergeCore.fake"])
        s["certified_reductions_total"] = 1
        s["certified_reductions_theorems"] = 1
        s["certified_reductions_prop_typed_definitions"] = 0
        s["certified_reduction_steps_by_pass"] = {"P4": 1}
        s["became_axiom_free"] = 1
        s["independent_check_covered"] += 1
        e["still_with_axioms"] = s["with_axioms"] - 1

    def t_schema(c):
        c["schema_version"] = "other"

    def t_passes(c):
        c["passes"] = c["passes"][:-1]

    def t_targets(c):
        c["targets"]["Extra"] = c["targets"][nat]

    def t_root(c):
        c["targets"][nat]["root_module"] = "Other"

    def t_prefix(c):
        c["targets"][nat]["module_prefixes"] = ["Init.Data"]

    def abl(key: str, value):
        def m(c: dict) -> None:
            a = c["ablation_without_p4"][nat]
            a[key] = value(a, c["targets"][nat]["summary"])

        return m

    def t_ablation_p4(c):
        c["ablation_without_p4"][nat]["certified_reduction_steps_by_pass"]["P4"] = 1

    return [
        ("before_set_unsorted", t_before_unsorted, "unsorted or repeated axioms in a 'before' set"),
        ("after_set_repeated", t_after_repeated, "unsorted or repeated axioms in an 'after' set"),
        ("reduction_not_strict_subset", t_not_subset, "is not a strict subset"),
        ("group_without_pass", t_no_pass, "without a responsible pass"),
        ("unknown_pass", t_unknown_pass, "unknown pass"),
        ("more_steps_than_axioms_removed", t_too_many_steps, "more strict steps than axioms removed"),
        ("names_unsorted", t_names_unsorted, "names not sorted and unique"),
        ("group_count", t_group_count, "group count"),
        ("duplicate_group", t_duplicate_group, "duplicate reduction group"),
        ("name_in_two_groups", t_name_twice, "appears in two reduction groups"),
        ("inflated_total", summ(nat, "certified_reductions_total", 1), "listed names"),
        ("steps_by_pass", lambda c: c["targets"][nat]["summary"]["certified_reduction_steps_by_pass"].update(
            P1=c["targets"][nat]["summary"]["certified_reduction_steps_by_pass"]["P1"] + 1), "per-pass step counts"),
        ("became_axiom_free", summ(nat, "became_axiom_free", 1), "became_axiom_free"),
        ("name_renamed_without_updating_digest", t_name_renamed, "digest of the reduction name list"),
        ("kind_counts", summ(nat, "theorems", 1), "kind counts"),
        ("certified_kind_counts", summ(nat, "certified_reductions_theorems", 1), "certified kind counts"),
        ("with_axioms_above_proof_constants", t_with_axioms_order, "count order"),
        ("range_counts", t_range_order, "range counts"),
        ("kernel_rejection_counts", summ(nat, "kernel_rejected_candidates", 1), "kernel rejection counts"),
        ("still_with_axioms", t_still, "still_with_axioms"),
        ("independent_check_disagreed", t_independent, "independent re-check disagreed"),
        ("independent_check_coverage", summ(nat, "independent_check_covered", 1), "did not cover"),
        ("give_up_top_not_ranked", t_give_up_order, "p4_give_up_top not ranked"),
        ("give_up_top_exceeds_total", t_give_up_total, "p4_give_up_top exceeds its total"),
        ("fabricated_reduction_in_null_target", t_null, "expected no reduction"),
        ("schema", t_schema, "unexpected certificate schema"),
        ("pass_list", t_passes, "unexpected pass list"),
        ("target_list", t_targets, "unexpected target list"),
        ("root_module", t_root, "root module"),
        ("module_prefix", t_prefix, "module prefix"),
        ("ablation_pass_list", abl("passes", lambda a, f: ["P0"]), "ablation pass list"),
        ("ablation_target_set", abl("proof_constants", lambda a, f: f["proof_constants"] + 1), "ablation target set"),
        ("ablation_axiom_counts", abl("with_axioms", lambda a, f: f["with_axioms"] + 1), "ablation axiom counts"),
        (
            "ablation_more_reductions",
            abl("certified_reductions_total", lambda a, f: f["certified_reductions_total"] + 1),
            "found more reductions than the full run",
        ),
        ("ablation_has_p4", t_ablation_p4, "P4 step in the no-P4 ablation"),
    ]


def tamper_controls(cert: dict) -> dict:
    """Each tampered certificate must be rejected by check_certificate, by the check it targets."""
    results = {}
    for name, mutate, fragment in _tampers():
        bad = copy.deepcopy(cert)
        mutate(bad)
        try:
            check_certificate(bad)
        except VerificationError as exc:
            if fragment not in str(exc):
                raise VerificationError(f"tamper control '{name}' was rejected by another check: {exc}") from exc
            results[name] = "rejected"
            continue
        raise VerificationError(f"tamper control '{name}' was not rejected")
    return results


# --------------------------------------------------------------------------------------------
# Part B: regeneration with the Lean kernel in the loop
# --------------------------------------------------------------------------------------------


def give_up_class(key: str) -> str:
    return key.split(":", 1)[0] if ":" in key else key


def entry_from_report(report: dict) -> dict:
    s = report["summary"]
    groups: dict[tuple, list[str]] = {}
    for t in report["theorems"]:
        if not t["certified"]:
            continue
        key = (
            tuple(sorted(t["axioms_before"])),
            tuple(sorted(t["axioms_after"])),
            tuple(r["pass"] for r in t["reductions"]),
        )
        groups.setdefault(key, []).append(t["name"])
    ranked = sorted(groups.items(), key=lambda kv: (-len(kv[1]), kv[0]))
    reductions = [
        {"before": list(b), "after": list(a), "steps": list(c), "count": len(names), "names": sorted(names)}
        for (b, a, c), names in ranked
    ]
    all_names = sorted(n for g in reductions for n in g["names"])
    by_class: dict[str, int] = {}
    for k, v in s["p4_give_up_histogram"].items():
        by_class[give_up_class(k)] = by_class.get(give_up_class(k), 0) + v
    return {
        "root_module": report["root_module"],
        "module_prefixes": report["module_prefixes"],
        "target_modules": len(report["target_modules"]),
        "summary": {k: s[k] for k in SUMMARY_KEYS},
        "still_with_axioms": s["with_axioms"] - s["became_axiom_free"],
        "certified_reductions": reductions,
        "certified_reduction_names_sha256": names_digest(all_names),
        "kernel_rejected": [
            {"name": t["name"], "rejections": t["kernel_rejected"]} for t in report["theorems"] if t["kernel_rejected"]
        ],
        "dead_after_dce": s["dead_after_dce"],
        "p4_give_up_total": sum(s["p4_give_up_histogram"].values()),
        "p4_give_up_distinct_keys": len(s["p4_give_up_histogram"]),
        "p4_give_up_by_class": dict(sorted(by_class.items())),
        "p4_give_up_top": top_items(s["p4_give_up_histogram"], HISTOGRAM_TOP),
        "p4_companion_give_up_total": sum(s["p4_companion_give_up_histogram"].values()),
        "p4_companion_give_up_top": top_items(s["p4_companion_give_up_histogram"], HISTOGRAM_TOP),
        "residual_blame_top": {ax: rows[:BLAME_TOP] for ax, rows in s["residual_blame_top"].items()},
    }


def lean_available() -> tuple[bool, str]:
    if shutil.which("lake") is None:
        return False, "skipped: `lake` is not on PATH"
    if not (REPO_ROOT / "lean" / ".lake" / "build").is_dir():
        return False, "skipped: lean/.lake/build is missing (run `lake build` in lean/ beforehand)"
    return True, ""


def regenerate() -> dict:
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from verge.lean_axiom_pruner import prune_lean_library

    project = REPO_ROOT / "lean"
    toolchain = (project / "lean-toolchain").read_text(encoding="utf-8").strip()
    targets = {}
    for label, root, prefix, _ in TARGETS:
        report = prune_lean_library(project, root, module_prefixes=[prefix], passes=ALL_PASSES)
        targets[label] = entry_from_report(report)
    ablation = {}
    for label, root, prefix, _ in TARGETS:
        if label not in ABLATION_TARGETS:
            continue
        s = prune_lean_library(project, root, module_prefixes=[prefix], passes=NO_P4)["summary"]
        ablation[label] = {
            "passes": NO_P4,
            "proof_constants": s["proof_constants"],
            "with_axioms": s["with_axioms"],
            "certified_reductions_total": s["certified_reductions_total"],
            "became_axiom_free": s["became_axiom_free"],
            "certified_reduction_steps_by_pass": s["certified_reduction_steps_by_pass"],
            "kernel_rejected_candidates": s["kernel_rejected_candidates"],
        }
    return {
        "schema_version": CERT_SCHEMA,
        "toolchain": toolchain,
        "passes": ALL_PASSES,
        "targets": targets,
        "ablation_without_p4": ablation,
    }


def locate_difference(a, b, path: str = "") -> str:
    if type(a) is not type(b):
        return f"{path}: type {type(a).__name__} vs {type(b).__name__}"
    if isinstance(a, dict):
        for k in sorted(set(a) | set(b)):
            if k not in a or k not in b:
                return f"{path}/{k}: present on one side only"
            d = locate_difference(a[k], b[k], f"{path}/{k}")
            if d:
                return d
        return ""
    if isinstance(a, list):
        if len(a) != len(b):
            return f"{path}: length {len(a)} vs {len(b)}"
        for i, (x, y) in enumerate(zip(a, b)):
            d = locate_difference(x, y, f"{path}[{i}]")
            if d:
                return d
        return ""
    return "" if a == b else f"{path}: {a!r} vs {b!r}"


def check_regenerated(cert: dict, fresh: dict) -> dict:
    """Init targets and the ablation must be regenerated exactly; the null target structurally."""
    for key in ("schema_version", "toolchain", "passes", "ablation_without_p4"):
        diff = locate_difference(cert[key], fresh[key], "/" + key)
        require(diff == "", f"regenerated certificate differs from the committed one at {diff}")
    for label in EXACT_TARGETS:
        diff = locate_difference(cert["targets"][label], fresh["targets"][label], "/targets/" + label)
        require(diff == "", f"regenerated certificate differs from the committed one at {diff}")
    null_status = {}
    for label, _, _, expect_null in TARGETS:
        if not expect_null:
            continue
        check_entry(label, fresh["targets"][label], True)
        s = fresh["targets"][label]["summary"]
        require(s["kernel_rejected_candidates"] == 0, f"{label}: kernel rejections in the null target")
        require(s["with_axioms_and_source_range"] == 0, f"{label}: a declaration with a source range has an axiom")
        require(
            s["propext_left_and_p4_not_attempted_because_of_statement"] == s["with_axioms"],
            f"{label}: an axiom-carrying constant is not a statement-level case",
        )
        same = locate_difference(cert["targets"][label], fresh["targets"][label]) == ""
        null_status[label] = "equal to the committed entry" if same else (
            "null result holds on the current tree; counts differ from the committed entry"
        )
    return null_status


def regeneration_controls(cert: dict, fresh: dict) -> dict:
    """Each check of check_regenerated must reject a pair (committed, regenerated) that violates it."""

    def committed_count(c, f):
        c["targets"]["Init.Data.Nat"]["summary"]["became_axiom_free"] += 1

    def committed_ablation(c, f):
        c["ablation_without_p4"]["Init.Data.List"]["certified_reductions_total"] += 1

    def null_rejection(c, f):
        s = f["targets"]["VergeCore"]["summary"]
        s["kernel_rejected_candidates"] += 1
        s["kernel_rejected_by_pass_and_reason"]["P4:appTypeMismatch"] = (
            s["kernel_rejected_by_pass_and_reason"].get("P4:appTypeMismatch", 0) + 1
        )

    def null_range(c, f):
        f["targets"]["VergeCore"]["summary"]["with_axioms_and_source_range"] = 1

    def null_statement(c, f):
        f["targets"]["VergeCore"]["summary"]["propext_left_and_p4_not_attempted_because_of_statement"] -= 1

    cases = [
        ("committed_count_differs", committed_count, "differs from the committed one"),
        ("committed_ablation_differs", committed_ablation, "differs from the committed one"),
        ("null_target_kernel_rejection", null_rejection, "kernel rejections in the null target"),
        ("null_target_axiom_with_source_range", null_range, "a declaration with a source range has an axiom"),
        ("null_target_not_statement_level", null_statement, "is not a statement-level case"),
    ]
    out = {}
    for name, mutate, fragment in cases:
        c = copy.deepcopy(cert)
        f = copy.deepcopy(fresh)
        mutate(c, f)
        try:
            check_regenerated(c, f)
        except VerificationError as exc:
            require(fragment in str(exc), f"regeneration control '{name}' was rejected by another check: {exc}")
            out[name] = "rejected"
            continue
        raise VerificationError(f"regeneration control '{name}' was not rejected")
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify results/m9-v2-axiom-pruning/certificate.json.")
    parser.add_argument("--no-lean", action="store_true", help="Run the certificate checks only.")
    parser.add_argument("--write", action="store_true", help="Regenerate certificate.json (needs Lean).")
    parser.add_argument(
        "--require-lean", action="store_true", help="Fail instead of skipping Part B when Lean is not available."
    )
    args = parser.parse_args(argv)

    if args.write:
        ok, why = lean_available()
        require(ok, f"cannot regenerate the certificate: {why}")
        cert = regenerate()
        check_certificate(cert)
        CERT_PATH.write_text(json.dumps(cert, indent=1, sort_keys=True) + "\n", encoding="utf-8")

    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    facts = check_certificate(cert)
    controls = tamper_controls(cert)

    null_status: dict = {}
    regen_control: dict | str = "not run (needs Lean)"
    if args.no_lean:
        lean_status = "skipped: --no-lean was given; the committed certificate was NOT re-measured"
    else:
        ok, why = lean_available()
        require(ok or not args.require_lean, f"--require-lean was given but {why}")
        if not ok:
            lean_status = why + "; the committed certificate was NOT re-measured"
        else:
            fresh = cert if args.write else regenerate()
            null_status = check_regenerated(cert, fresh)
            regen_control = regeneration_controls(cert, fresh)
            lean_status = (
                "re-run with the Lean kernel; regenerated Init.Data.Nat, Init.Data.List and ablation "
                "entries equal the committed ones"
            )

    print(
        json.dumps(
            {
                "verdict": "PASS",
                "toolchain": cert["toolchain"],
                "passes": cert["passes"],
                "certificate_facts": facts,
                "tamper_controls": controls,
                "lean_measurement": lean_status,
                "null_target_status": null_status,
                "regeneration_controls": regen_control,
            },
            sort_keys=True,
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print(f"VERIFY FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
