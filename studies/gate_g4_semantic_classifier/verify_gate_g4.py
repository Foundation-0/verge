#!/usr/bin/env python3
"""Deterministic Gate G4 benchmark: clean controls, semantic mutants, and frozen-definition sweep.

Run from any directory:

    python3 -I -B studies/gate_g4_semantic_classifier/verify_gate_g4.py [--out PATH]

The script writes GATE_G4_CLASSIFIER_CERT.json, with sorted keys and no timestamps, and
prints `failures=N`. It exits non-zero when any check fails. Checks raise or record
failures explicitly, so `python3 -O` gives the same result.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys

STUDY_DIR = Path(__file__).resolve().parent
REPO_ROOT = STUDY_DIR.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verge.gate_g4 import (  # noqa: E402
    CLEAN_NON_VACUOUS,
    FROZEN_DEF_DRIFT,
    FROZEN_DEF_MISSING,
    MISSING_TIGHTNESS_WITNESS,
    TRIVIAL_CONCLUSION,
    UNPROVEN_ESCAPE,
    VACUOUS_FALSE_HYP,
    freeze_definitions,
    gate_g4_check,
    manifest_digest,
    verify_frozen_definitions,
)

CERT_NAME = "GATE_G4_CLASSIFIER_CERT.json"

BASE = """\
/-
  Gate G4 base fixture. Pure Init: no imports, no Mathlib.
-/
namespace G4Base

/-- Odd weights `2 * n + 1`. -/
def weight (n : Nat) : Nat := 2 * n + 1

/-- Membership in the closed band `x ≤ 2 * k`, with a strict positivity side condition. -/
def inBand (k x : Nat) : Prop := x ≤ 2 * k ∧ 0 < x + 1

theorem weight_succ (n : Nat) : weight (n + 1) = weight n + 2 := by
  unfold weight
  omega

theorem weight_le (n : Nat) (h : n ≤ 4) : weight n ≤ 9 := by
  unfold weight
  omega

theorem weight_le_sharp : weight 4 = 9 := rfl

theorem band_mem (k : Nat) : inBand k (2 * k) := by
  unfold inBand
  constructor <;> omega

end G4Base
"""

END = "end G4Base\n"


def _insert(text: str, block: str) -> str:
    return text.replace(END, block + "\n" + END)


def _replace(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise RuntimeError(f"fixture edit target must occur exactly once: {old!r}")
    return text.replace(old, new)


CONTROL_COMMENT_TRAP = _insert(
    _replace(BASE, "namespace G4Base\n", "namespace G4Base\n\n/- sorry /- admit, axiom -/ opaque -/\n-- sorry: unsafe implemented_by\n"),
    'def note : String := "sorry, admit and axiom never appear outside this string"\n',
)

CONTROL_REFORMAT = _replace(
    _replace(
        BASE,
        "def weight (n : Nat) : Nat := 2 * n + 1\n",
        "def weight (n : Nat) : Nat :=\n  2*n   +   1  -- doubled, plus one\n",
    ),
    "def inBand (k x : Nat) : Prop := x ≤ 2 * k ∧ 0 < x + 1\n",
    "def inBand (k x : Nat) : Prop :=\n  x ≤ 2 * k /- upper edge -/ ∧\n  0 < x + 1\n",
)

PAIRED = """\
namespace G4Paired

def twice (n : Nat) : Nat := n + n

theorem twice_ge (n : Nat) : twice n ≥ n := by
  unfold twice
  omega

theorem twice_ge_attained : ∃ n : Nat, twice n = n := ⟨0, rfl⟩

theorem twice_lt_succ (n : Nat) (h : 0 < n) : n < twice n := by
  unfold twice
  omega

theorem twice_lt_succ_witness : twice 1 = 2 := rfl

end G4Paired
"""

CONTROLS = [
    ("C01", "Pure-Init module with no imports", BASE, BASE),
    ("C02", "nested block-comment, line-comment and string-literal escape traps", CONTROL_COMMENT_TRAP, BASE),
    ("C03", "whitespace and comment reformat of both frozen definitions", CONTROL_REFORMAT, BASE),
    ("C04", "paired inequality bounds with equality and attainment witnesses", PAIRED, PAIRED),
]

MUTANTS = [
    ("M01", "frozen definition constant tamper (2 * k to 3 * k)", FROZEN_DEF_DRIFT,
     _replace(BASE, "x ≤ 2 * k ∧", "x ≤ 3 * k ∧")),
    ("M02", "frozen predicate weakened to True", FROZEN_DEF_DRIFT,
     _replace(BASE, "def inBand (k x : Nat) : Prop := x ≤ 2 * k ∧ 0 < x + 1", "def inBand (k x : Nat) : Prop := True")),
    ("M03", "frozen definition deleted", FROZEN_DEF_MISSING,
     _replace(BASE, "def inBand (k x : Nat) : Prop := x ≤ 2 * k ∧ 0 < x + 1\n", "")),
    ("M04", "vacuous False hypothesis", VACUOUS_FALSE_HYP,
     _insert(BASE, "theorem weight_odd (n : Nat) (h : False) : weight n % 2 = 1 := False.elim h\n")),
    ("M05", "vacuous Nat hypothesis n < 0", VACUOUS_FALSE_HYP,
     _insert(BASE, "theorem weight_zero (n : Nat) (h : n < 0) : weight n = 0 := absurd h (Nat.not_lt_zero n)\n")),
    ("M06", "trivial conclusion True", TRIVIAL_CONCLUSION,
     _insert(BASE, "theorem weight_ok (n : Nat) : True := trivial\n")),
    ("M07", "reflexive conclusion with unused hypothesis", TRIVIAL_CONCLUSION,
     _insert(BASE, "theorem weight_refl (n : Nat) (h : n ≤ 4) : weight n = weight n := rfl\n")),
    ("M08", "inequality bound without a tightness witness", MISSING_TIGHTNESS_WITNESS,
     _insert(BASE, "theorem weight_ge (n : Nat) : weight n ≥ 1 := by\n  unfold weight\n  omega\n")),
    ("M09", "sorry hidden in a tactic proof", UNPROVEN_ESCAPE,
     _replace(BASE, "  unfold weight\n  omega\n\ntheorem weight_le ", "  unfold weight\n  first | omega | sorry\n\ntheorem weight_le ")),
    ("M10", "axiom declaration added to the module", UNPROVEN_ESCAPE,
     _insert(BASE, "axiom weight_bound (n : Nat) : weight n ≤ 2 * n + 1\n")),
]

# Pillar 1 sweep: each edit must change the pinned digest. Each reformat must not.
FROZEN_SWEEP = [
    ("F01", "≤ to <", FROZEN_DEF_DRIFT, ("x ≤ 2 * k ∧", "x < 2 * k ∧")),
    ("F02", "constant 2 to 1", FROZEN_DEF_DRIFT, ("2 * n + 1\n", "1 * n + 1\n")),
    ("F03", "+ to -", FROZEN_DEF_DRIFT, ("2 * n + 1\n", "2 * n - 1\n")),
    ("F04", "dropped conjunct", FROZEN_DEF_DRIFT, ("x ≤ 2 * k ∧ 0 < x + 1", "x ≤ 2 * k")),
    ("F05", "predicate redefined to True", FROZEN_DEF_DRIFT, (":= x ≤ 2 * k ∧ 0 < x + 1", ":= True")),
    ("F06", "pinned def deleted", FROZEN_DEF_MISSING, ("def weight (n : Nat) : Nat := 2 * n + 1\n", "")),
    ("F07", "binder type changed", FROZEN_DEF_DRIFT, ("def weight (n : Nat) : Nat", "def weight (n : Int) : Int")),
]
FROZEN_REFORMATS = [
    ("R01", "tabs and blank lines", ("def weight (n : Nat) : Nat := 2 * n + 1\n", "def\tweight (n : Nat)\n\n  : Nat := 2 * n + 1\n")),
    ("R02", "docstring rewritten", ("/-- Odd weights `2 * n + 1`. -/", "/-- The weight map; see the notes /- nested -/ for details. -/")),
    ("R03", "trailing line comment", ("0 < x + 1\n", "0 < x + 1 -- keep x ≥ 0 visible\n")),
]


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def run() -> dict:
    failures: list = []

    def check(cond: bool, msg: str) -> None:
        if not cond:
            failures.append(msg)

    base_manifest = freeze_definitions(BASE, ["G4Base.inBand", "G4Base.weight"])
    paired_manifest = freeze_definitions(PAIRED)
    manifests = {BASE: base_manifest, PAIRED: paired_manifest}

    controls = []
    for cid, desc, text, origin in CONTROLS:
        first = gate_g4_check(text, manifests[origin])
        second = gate_g4_check(text, manifests[origin])
        classes = sorted({t["class"] for t in first["theorems"]})
        ok = (
            first == second
            and first["status"] == "PASS"
            and first["codes"] == []
            and first["class"] == CLEAN_NON_VACUOUS
            and classes == [CLEAN_NON_VACUOUS]
            and first["frozen"]["status"] == "PASS"
        )
        check(ok, f"{cid} false positive: {first['codes']}")
        controls.append({
            "id": cid,
            "description": desc,
            "fixture_sha256": sha256_text(text),
            "imports": first["imports"],
            "theorems": len(first["theorems"]),
            "theorem_classes": classes,
            "status": first["status"],
            "class": first["class"],
            "codes": first["codes"],
            "verdict": "PASS" if ok else "FAIL",
        })
    check(controls[0]["imports"] == [], "C01 must have no imports")

    mutants = []
    for mid, desc, expected, text in MUTANTS:
        report = gate_g4_check(text, base_manifest)
        killed = report["status"] == "FAIL" and report["class"] == expected and report["codes"] == [expected]
        check(killed, f"{mid} not killed with {expected}: {report['class']} {report['codes']}")
        mutants.append({
            "id": mid,
            "description": desc,
            "fixture_sha256": sha256_text(text),
            "expected_class": expected,
            "observed_class": report["class"],
            "codes": report["codes"],
            "findings": [{"code": f["code"], "decl": f["decl"]} for f in report["findings"]],
            "verdict": "KILLED" if killed else "SURVIVED",
        })

    sweep = []
    for fid, desc, expected, (old, new) in FROZEN_SWEEP:
        text = _replace(BASE, old, new)
        res = verify_frozen_definitions(text, base_manifest)
        codes = sorted({f["code"] for f in res["findings"]})
        killed = res["status"] == "FAIL" and codes == [expected]
        check(killed, f"{fid} frozen mutation not killed: {codes}")
        sweep.append({"id": fid, "description": desc, "expected": expected, "codes": codes,
                      "verdict": "KILLED" if killed else "SURVIVED"})
    for rid, desc, (old, new) in FROZEN_REFORMATS:
        text = _replace(BASE, old, new)
        res = verify_frozen_definitions(text, base_manifest)
        ok = res["status"] == "PASS" and freeze_definitions(text, ["G4Base.inBand", "G4Base.weight"]) == base_manifest
        check(ok, f"{rid} reformat changed a pinned digest")
        sweep.append({"id": rid, "description": desc, "expected": "PASS", "codes": [],
                      "verdict": "PASS" if ok else "FAIL"})

    positive_pass = sum(1 for c in controls if c["verdict"] == "PASS")
    kills = sum(1 for m in mutants if m["verdict"] == "KILLED")
    sweep_ok = sum(1 for s in sweep if s["verdict"] in ("KILLED", "PASS"))
    check(kills * 100 % len(mutants) == 0, "kill rate is not an integer percentage")

    return {
        "schema": "verge.gate_g4.cert.v1",
        "author": "Ahraz Arifuddin",
        "base_manifest": base_manifest,
        "base_manifest_sha256": manifest_digest(base_manifest),
        "paired_manifest_sha256": manifest_digest(paired_manifest),
        "controls": controls,
        "mutants": mutants,
        "frozen_sweep": sweep,
        "summary": {
            "positive_pass": f"{positive_pass}/{len(controls)}",
            "false_positives": len(controls) - positive_pass,
            "mutant_kills": f"{kills}/{len(mutants)}",
            "mutant_kill_rate_percent": kills * 100 // len(mutants),
            "distinct_expected_classes": len({m["expected_class"] for m in mutants}),
            "frozen_sweep": f"{sweep_ok}/{len(sweep)}",
            "failures": len(failures),
            "failure_messages": failures,
        },
    }


def main(argv: list) -> int:
    out = STUDY_DIR / CERT_NAME
    if len(argv) == 2 and argv[0] == "--out":
        out = Path(argv[1])
    elif argv:
        print("usage: verify_gate_g4.py [--out PATH]", file=sys.stderr)
        return 2
    cert = run()
    payload = json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    out.write_text(payload, encoding="utf-8")
    summary = cert["summary"]
    print(f"positive_pass={summary['positive_pass']} mutant_kills={summary['mutant_kills']} "
          f"kill_rate={summary['mutant_kill_rate_percent']}% frozen_sweep={summary['frozen_sweep']}")
    print(f"cert_sha256={sha256_text(payload)}")
    print(f"failures={summary['failures']}")
    for msg in summary["failure_messages"]:
        print(f"  FAIL {msg}", file=sys.stderr)
    return 0 if summary["failures"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
