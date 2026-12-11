#!/usr/bin/env python3
"""
Verifier for results/m9-v2-axiom-pruning.

Part A (always runs, imports nothing from the verge package): re-derives every count in
certificate.json from the per-reduction name lists stored in the same file, checks that every
recorded reduction is a strict subset step, and feeds four tampered copies of the certificate to
the same checker, requiring each to be rejected.

Part B (runs when `lake` is on PATH and the Lean project under lean/ is built): re-runs the
pruning metaprogram over every measured target with the Lean kernel in the loop and requires the
regenerated certificate to be equal to the committed one. When Part B cannot run, the output says
so in the field `lean_measurement`; nothing is silently skipped.

Usage:
  python3 -I -B results/m9-v2-axiom-pruning/verify.py            # check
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
    for key in ("p4_give_up_top", "p4_companion_give_up_top"):
        rows = entry[key]
        require(rows == sorted(rows, key=lambda r: (-r[1], r[0])), f"{label}: {key} not ranked")
        require(sum(r[1] for r in rows) <= entry[key.replace("_top", "_total")], f"{label}: {key} exceeds its total")
    if expect_null:
        require(s["certified_reductions_total"] == 0, f"{label}: expected no reduction")
        require(groups == [], f"{label}: expected an empty reduction list")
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


def tamper_controls(cert: dict) -> dict:
    """Each tampered certificate must be rejected by check_certificate."""

    def t_count(c: dict) -> None:
        c["targets"]["Init.Data.Nat"]["summary"]["certified_reductions_total"] += 1

    def t_not_subset(c: dict) -> None:
        g = c["targets"]["Init.Data.Nat"]["certified_reductions"][0]
        g["after"] = list(g["before"])

    def t_drop_name(c: dict) -> None:
        g = c["targets"]["Init.Data.List"]["certified_reductions"][0]
        g["names"] = g["names"][1:]
        g["count"] -= 1
        c["targets"]["Init.Data.List"]["summary"]["certified_reductions_total"] -= 1

    def t_null(c: dict) -> None:
        e = c["targets"]["VergeCore"]
        e["certified_reductions"] = [
            {"before": ["propext"], "after": [], "steps": ["P4"], "count": 1, "names": ["VergeCore.fake"]}
        ]
        e["summary"]["certified_reductions_total"] = 1
        e["summary"]["certified_reduction_steps_by_pass"] = {"P4": 1}
        e["summary"]["became_axiom_free"] = 1
        e["certified_reduction_names_sha256"] = names_digest(["VergeCore.fake"])

    results = {}
    for name, mutate in (
        ("inflated_total", t_count),
        ("reduction_not_strict_subset", t_not_subset),
        ("name_removed_without_updating_digest", t_drop_name),
        ("fabricated_reduction_in_null_target", t_null),
    ):
        bad = copy.deepcopy(cert)
        mutate(bad)
        try:
            check_certificate(bad)
        except VerificationError:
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


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify results/m9-v2-axiom-pruning/certificate.json.")
    parser.add_argument("--no-lean", action="store_true", help="Run the certificate checks only.")
    parser.add_argument("--write", action="store_true", help="Regenerate certificate.json (needs Lean).")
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

    if args.no_lean:
        lean_status = "skipped: --no-lean was given; the committed certificate was NOT re-measured"
    else:
        ok, why = lean_available()
        if not ok:
            lean_status = why + "; the committed certificate was NOT re-measured"
        else:
            fresh = cert if args.write else regenerate()
            diff = locate_difference(cert, fresh)
            require(diff == "", f"regenerated certificate differs from the committed one at {diff}")
            lean_status = "re-run with the Lean kernel; regenerated certificate equals the committed one"

    print(
        json.dumps(
            {
                "verdict": "PASS",
                "toolchain": cert["toolchain"],
                "passes": cert["passes"],
                "certificate_facts": facts,
                "tamper_controls": controls,
                "lean_measurement": lean_status,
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
