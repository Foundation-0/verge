#!/usr/bin/env python3
"""
Unit tests for the M3 motif scanner hardening (zero-eligible-theorem guard + opt-in
kernel-tactic-noise diagnostic).

Pure Python and deterministic (no Lean needed) except the optional live fixture scan, which
runs only when `lean` and `lake` are on PATH. Zero bare asserts: every check goes through
verge.exact.require or an explicit raise. All arithmetic is exact (int / Fraction); no floats.

Covers:
  1. zero eligible theorems -> clean empty report (k_before = k_after = delta_k = 0,
     motifs = [], status = "no_eligible_theorems"), with and without rounds;
  2. fail-closed guards: k_before > 0 with corrupted k_after <= 0 still raises
     "K_after must be positive"; k_before = 0 with corrupted k_after != 0 raises too;
     validate_report rejects tampered zero and non-zero reports;
  3. classify_kernel_heads: primitive-only signature flagged as tactic noise with exact
     Fraction ratio, domain-constant signature not flagged, mixed signatures with exact
     reduced p/q ratios, order/duplicate independence, empty signature;
  4. flag_tactic_noise wiring on a synthetic raw scan: fields surfaced on accepted motifs
     only, flag-off reports byte-identical to pre-diagnostic reports, validator rejects a
     tampered diagnostic;
  5. optional live scan of a temporary fixture with the flag on and off.
"""

from __future__ import annotations

import copy
from fractions import Fraction
import json
from pathlib import Path
import shutil
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verge.exact import require
from verge.lean_motif_scanner import (
    KERNEL_TACTIC_PRIMITIVE_HEADS,
    _post_process,
    classify_kernel_heads,
    dumps_report,
    scan_motifs,
    validate_report,
)

TOOLCHAIN = "leanprover/lean4:v4.36.0"
CAPS = {
    "min_tree_nodes": 2,
    "max_rounds": 64,
    "max_measurements": 20000,
    "max_candidates_per_round": 5000,
    "audit_singles_cap": 0,
}
NO_CANDIDATE = "no_candidate_with_positive_measured_delta_k"


def _reject_float(raw: str) -> None:
    raise RuntimeError(f"Float token forbidden in report: {raw}")


def _expect_runtime_error(fn, fragment: str, label: str) -> None:
    try:
        fn()
    except RuntimeError as exc:
        require(fragment in str(exc), f"{label}: raised for another reason: {exc}")
        return
    raise RuntimeError(f"{label}: expected a RuntimeError containing {fragment!r}")


# ----------------------------------------------------------------------------------------
# Synthetic raw metaprogram output
# ----------------------------------------------------------------------------------------


def _round(accepted: bool, measured: int, candidates: int, groups: int, occurrences: int) -> dict:
    return {
        "round": 0,
        "occurrences": occurrences,
        "pruned_unique_shape": 0,
        "groups": groups,
        "single_occurrence": groups - candidates,
        "excluded_after_gate_rejection": 0,
        "untypable": 0,
        "candidates": candidates,
        "dropped_by_candidate_cap": 0,
        "cached_not_positive": 0,
        "measured": measured,
        "gate_rejected": 0,
        "not_examined": candidates - measured,
        "accepted": accepted,
    }


def _scan_stats() -> dict:
    return {
        "subterms_visited": 0,
        "subterm_roots_below_min_tree": 0,
        "type_inference_failures": 0,
        "proof_lambda_bodies_merged": 0,
        "proof_subterm_occurrences": 0,
    }


def _selftest() -> dict:
    return {"ill_typed_rejected": True, "well_typed_accepted": True}


def _thm(name: str, type_nodes: int, value_before: int, value_after: int) -> dict:
    return {
        "name": name,
        "is_lemma": False,
        "libraries": [0],
        "type_nodes": type_nodes,
        "value_nodes_original": value_before,
        "value_nodes": value_after,
        "type_nodes_readback": type_nodes,
        "value_nodes_readback": value_after,
        "statement_equals_original": True,
        "value_has_mdata": False,
        "proof_subterm_occurrences": 0,
        "axioms": [],
        "version": 0 if value_before == value_after else 1,
        "constant": name,
    }


def _lemma(name: str, type_nodes: int, value: int) -> dict:
    return {
        "name": name,
        "is_lemma": True,
        "libraries": [0],
        "type_nodes": type_nodes,
        "value_nodes_original": value,
        "value_nodes": value,
        "type_nodes_readback": type_nodes,
        "value_nodes_readback": value,
        "statement_equals_original": True,
        "value_has_mdata": False,
        "proof_subterm_occurrences": 0,
        "axioms": [],
        "version": 0,
        "constant": name,
    }


def _zero_raw(rounds: list | None = None, stop_reason: str = NO_CANDIDATE) -> dict:
    """Raw output of a scan with no eligible theorems."""
    return {
        "libraries": [{"root_module": "Empty", "target_modules_count": 0}],
        "kernel_selftest": _selftest(),
        "user_theorems": 0,
        "scan": _scan_stats(),
        "k_before": 0,
        "k_after": 0,
        "stop_reason": stop_reason,
        "measurements": 0,
        "distinct_motifs_measured": 0,
        "declarations": [],
        "rounds": [_round(False, 0, 0, 0, 0)] if rounds is None else rounds,
        "accepted": [],
        "rejected_rows": [],
        "rejected_details": [],
        "audit": None,
    }


def _one_theorem_raw(k_after: int = 10) -> dict:
    """Raw output of a scan of one theorem (type 3 + value 7 = K 10), nothing accepted."""
    return {
        "libraries": [{"root_module": "Fixture", "target_modules_count": 1}],
        "kernel_selftest": _selftest(),
        "user_theorems": 1,
        "scan": _scan_stats(),
        "k_before": 10,
        "k_after": k_after,
        "stop_reason": NO_CANDIDATE,
        "measurements": 0,
        "distinct_motifs_measured": 0,
        "declarations": [_thm("Fixture.t", 3, 7, 7)],
        "rounds": [_round(False, 0, 0, 1, 2)],
        "accepted": [],
        "rejected_rows": [],
        "rejected_details": [],
        "audit": None,
    }


def _motif_raw(head_constants: list[str]) -> dict:
    """Raw output of a scan that accepted one motif hosted by two theorems.

    Sizes: hosts (type 2, value 10 -> 4) each, lemma (type 3, value 5); saved 12, lemma
    cost 8, measured Delta_K 4, K_before 24, K_after 20.
    """
    t_host, v_before, v_after = 2, 10, 4
    t_lemma, v_lemma = 3, 5
    saved = 2 * (v_before - v_after)
    cost = t_lemma + v_lemma
    delta = saved - cost
    k_before = 2 * (t_host + v_before)
    k_after = 2 * (t_host + v_after) + cost
    hosts = [
        {
            "name": f"Fixture.{name}",
            "is_lemma": False,
            "libraries": [0],
            "instances": 1,
            "value_nodes_before": v_before,
            "value_nodes_after": v_after,
            "rewritten_constant": f"Fixture.R_{name}",
            "old_axioms": [],
            "new_axioms": [],
        }
        for name in ("a", "b")
    ]
    motif = {
        "round": 0,
        "motif_uid": 0,
        "occurrences": 2,
        "motif_leading_lambdas": 1,
        "universe_params": 0,
        "instance_nodes": 9,
        "instance_tree_nodes": 12,
        "type_nodes": t_lemma,
        "value_nodes": v_lemma,
        "estimate": delta,
        "measured_delta_k": delta,
        "motif_head_constants": head_constants,
        "lemma": "Fixture.L",
        "statement": "True",
        "constants_from_library": [0],
        "earlier_lemmas_used": [],
        "lemma_axioms": [],
        "host_axiom_union": [],
        "hosts": hosts,
        "libraries": [0],
        "kernel_checked": True,
        "di1_admitted": True,
        "cumulative_k": k_after,
    }
    return {
        "libraries": [{"root_module": "Fixture", "target_modules_count": 1}],
        "kernel_selftest": _selftest(),
        "user_theorems": 2,
        "scan": _scan_stats(),
        "k_before": k_before,
        "k_after": k_after,
        "stop_reason": "max_rounds",
        "measurements": 1,
        "distinct_motifs_measured": 1,
        "declarations": [
            _thm("Fixture.a", t_host, v_before, v_after),
            _thm("Fixture.b", t_host, v_before, v_after),
            _lemma("Fixture.L", t_lemma, v_lemma),
        ],
        "rounds": [_round(True, 1, 1, 1, 2)],
        "accepted": [motif],
        "rejected_rows": [],
        "rejected_details": [],
        "audit": None,
    }


# ----------------------------------------------------------------------------------------
# 1. Zero-eligible-theorem guard
# ----------------------------------------------------------------------------------------


def test_zero_eligible_report() -> dict:
    report = _post_process(_zero_raw(), CAPS, TOOLCHAIN, None)
    require(report["status"] == "no_eligible_theorems", f"zero report status: {report.get('status')}")
    require(report["k_before"] == 0, f"zero report k_before: {report['k_before']}")
    require(report["k_after"] == 0, f"zero report k_after: {report['k_after']}")
    require(report["delta_k_total"] == 0, f"zero report delta_k_total: {report['delta_k_total']}")
    require(report["accepted_motifs"] == [], "zero report has accepted motifs")
    require(report["lemmas"] == [] and report["declarations"] == [], "zero report is not empty")
    require(report["rejected_rows"] == [] and report["rejected_details"] == [], "zero report has rejections")
    require(report["ratio_k_before_over_k_after_exact"] == "0", "zero report ratio is not exact zero")
    require(report["saving_fraction_exact"] == "0", "zero report saving is not exact zero")
    require(Fraction(report["ratio_k_before_over_k_after_exact"]) == 0, "zero report ratio does not parse")
    require(report["counts"]["accepted_motifs"] == 0 and report["counts"]["measurements"] == 0, "zero counts")
    require(report["di1"]["all_admitted"] is True, "zero report DI-1 verdict is not ADMITTED")
    validate_report(report)
    # the deterministic rendering carries no float token
    json.loads(dumps_report(report), parse_float=_reject_float)

    # same, with max_rounds = 0 (no rounds at all): still a clean report, sweep incomplete
    capped = _post_process(_zero_raw(rounds=[], stop_reason="max_rounds"), CAPS, TOOLCHAIN, None)
    require(capped["status"] == "no_eligible_theorems", "capped zero report status")
    require(capped["k_before"] == 0 and capped["k_after"] == 0, "capped zero report K")
    require(capped["final_sweep_complete"] is False, "capped zero report claims a complete sweep")
    validate_report(capped)

    # a non-zero report carries no status key (recorded certificates predate the field)
    normal = _post_process(_one_theorem_raw(), CAPS, TOOLCHAIN, None)
    require("status" not in normal, "non-zero report unexpectedly carries a status key")
    validate_report(normal)
    return {"zero_report_valid": True, "zero_report_capped_valid": True, "normal_report_has_no_status": True}


# ----------------------------------------------------------------------------------------
# 2. Fail-closed guards
# ----------------------------------------------------------------------------------------


def test_fail_closed_guards() -> dict:
    # k_before > 0 with corrupted k_after <= 0 still fails closed
    _expect_runtime_error(
        lambda: _post_process(_one_theorem_raw(k_after=0), CAPS, TOOLCHAIN, None),
        "K_after must be positive",
        "k_after = 0 with k_before > 0",
    )
    _expect_runtime_error(
        lambda: _post_process(_one_theorem_raw(k_after=-4), CAPS, TOOLCHAIN, None),
        "K_after must be positive",
        "k_after < 0 with k_before > 0",
    )
    # k_before = 0 with a corrupted non-zero k_after fails closed too
    corrupted = _zero_raw()
    corrupted["k_after"] = 3
    _expect_runtime_error(
        lambda: _post_process(corrupted, CAPS, TOOLCHAIN, None),
        "K_after must be zero",
        "k_after != 0 with k_before = 0",
    )
    # validate_report rejects tampered reports in both regimes
    zero_report = _post_process(_zero_raw(), CAPS, TOOLCHAIN, None)
    bad_zero = copy.deepcopy(zero_report)
    bad_zero["k_after"] = 1
    _expect_runtime_error(lambda: validate_report(bad_zero), "K_after", "tampered zero k_after")
    bad_ratio = copy.deepcopy(zero_report)
    bad_ratio["ratio_k_before_over_k_after_exact"] = "2"
    _expect_runtime_error(lambda: validate_report(bad_ratio), "Exact ratio mismatch", "tampered zero ratio")
    normal = _post_process(_one_theorem_raw(), CAPS, TOOLCHAIN, None)
    bad_normal = copy.deepcopy(normal)
    bad_normal["k_after"] = 0
    _expect_runtime_error(lambda: validate_report(bad_normal), "K_after", "tampered normal k_after")
    bad_saving = copy.deepcopy(normal)
    bad_saving["saving_fraction_exact"] = "1/2"
    _expect_runtime_error(lambda: validate_report(bad_saving), "Saving fraction mismatch", "tampered saving")
    return {"fail_closed_cases": 7}


# ----------------------------------------------------------------------------------------
# 3. classify_kernel_heads
# ----------------------------------------------------------------------------------------


def test_classify_kernel_heads() -> dict:
    require(
        KERNEL_TACTIC_PRIMITIVE_HEADS
        == frozenset(
            {
                "OfNat.ofNat",
                "Nat.rawCast",
                "Int.ofNat",
                "Rat.divInt",
                "HAdd.hAdd",
                "HMul.hMul",
                "HSub.hSub",
                "HDiv.hDiv",
                "HPow.hPow",
                "Eq.trans",
                "congrArg",
                "congrFun",
            }
        ),
        "primitive head set changed",
    )
    # primitive arithmetic/congruence signature: tactic noise, exact zero ratio
    prim = classify_kernel_heads(["OfNat.ofNat", "HAdd.hAdd", "HMul.hMul", "Eq.trans", "congrArg", "Nat.rawCast"])
    require(prim["likely_kernel_tactic_noise"] is True, f"primitive signature not flagged: {prim}")
    require(prim["domain_head_ratio"] == "0/1", f"primitive ratio: {prim['domain_head_ratio']}")
    require(Fraction(prim["domain_head_ratio"]) == Fraction(0), "primitive ratio is not exact zero")
    all_prim = classify_kernel_heads(sorted(KERNEL_TACTIC_PRIMITIVE_HEADS))
    require(all_prim["likely_kernel_tactic_noise"] is True, "full primitive set not flagged")
    require(Fraction(all_prim["domain_head_ratio"]) == 0, "full primitive set ratio")

    # genuine domain constants: not noise, exact ratio
    dom = classify_kernel_heads(["Nat.add_comm", "VergeCore.Z.eq_trans"])
    require(dom["likely_kernel_tactic_noise"] is False, f"domain signature flagged: {dom}")
    require(dom["domain_head_ratio"] == "1/1", f"domain ratio: {dom['domain_head_ratio']}")
    require(Fraction(dom["domain_head_ratio"]) == Fraction(1), "domain ratio is not exact one")

    # mixed signature: exact reduced p/q
    mixed = classify_kernel_heads(["HAdd.hAdd", "Nat.add_comm", "HMul.hMul", "VergeCore.Z.eq"])
    require(mixed["likely_kernel_tactic_noise"] is False, f"mixed signature flagged: {mixed}")
    require(mixed["domain_head_ratio"] == "1/2", f"mixed ratio: {mixed['domain_head_ratio']}")
    require(Fraction(mixed["domain_head_ratio"]) == Fraction(1, 2), "mixed ratio is not exact 1/2")
    one_domain = classify_kernel_heads(sorted(KERNEL_TACTIC_PRIMITIVE_HEADS) + ["Nat.add_comm"])
    require(one_domain["likely_kernel_tactic_noise"] is False, "one domain head among primitives flagged")
    require(Fraction(one_domain["domain_head_ratio"]) == Fraction(1, 13), "one-domain ratio is not exact 1/13")

    # order- and duplicate-independence (deterministic)
    shuffled = classify_kernel_heads(["VergeCore.Z.eq", "HAdd.hAdd", "Nat.add_comm", "HAdd.hAdd", "HMul.hMul"])
    require(shuffled == mixed, f"classification is not order/duplicate independent: {shuffled} vs {mixed}")

    # empty signature: nothing to classify, not noise, exact zero ratio
    empty = classify_kernel_heads([])
    require(empty["likely_kernel_tactic_noise"] is False, "empty signature flagged as noise")
    require(empty["domain_head_ratio"] == "0/1", f"empty ratio: {empty['domain_head_ratio']}")
    return {
        "primitive_flagged": True,
        "domain_not_flagged": True,
        "mixed_ratio_exact": mixed["domain_head_ratio"],
        "one_domain_ratio_exact": one_domain["domain_head_ratio"],
        "deterministic": True,
    }


# ----------------------------------------------------------------------------------------
# 4. flag_tactic_noise wiring on synthetic raw output
# ----------------------------------------------------------------------------------------


def test_flag_tactic_noise_wiring() -> dict:
    prim_heads = ["OfNat.ofNat", "HAdd.hAdd", "HMul.hMul", "Eq.trans", "congrArg", "Nat.rawCast"]
    dom_heads = ["Nat.add_comm", "Fixture.zone_eq", "Eq.trans"]

    # flag on, primitive signature: surfaced and flagged, exact ratio
    rep = _post_process(_motif_raw(prim_heads), CAPS, TOOLCHAIN, None, flag_tactic_noise=True)
    m = rep["accepted_motifs"][0]
    require(m["motif_head_constants"] == sorted(prim_heads), f"head constants: {m['motif_head_constants']}")
    require(m["likely_kernel_tactic_noise"] is True, "primitive motif not flagged in report")
    require(m["domain_head_ratio"] == "0/1", f"report ratio: {m['domain_head_ratio']}")
    require(Fraction(m["domain_head_ratio"]) == Fraction(0), "report ratio not exact")
    validate_report(rep)
    json.loads(dumps_report(rep), parse_float=_reject_float)

    # flag on, domain signature: surfaced and not flagged, exact ratio
    rep_dom = _post_process(_motif_raw(dom_heads), CAPS, TOOLCHAIN, None, flag_tactic_noise=True)
    m_dom = rep_dom["accepted_motifs"][0]
    require(m_dom["likely_kernel_tactic_noise"] is False, "domain motif flagged in report")
    require(m_dom["domain_head_ratio"] == "2/3", f"domain report ratio: {m_dom['domain_head_ratio']}")
    require(Fraction(m_dom["domain_head_ratio"]) == Fraction(2, 3), "domain report ratio not exact 2/3")
    validate_report(rep_dom)

    # the validator rejects a tampered diagnostic
    bad = copy.deepcopy(rep)
    bad["accepted_motifs"][0]["likely_kernel_tactic_noise"] = False
    _expect_runtime_error(lambda: validate_report(bad), "tactic-noise diagnostic", "tampered noise flag")
    bad_ratio = copy.deepcopy(rep_dom)
    bad_ratio["accepted_motifs"][0]["domain_head_ratio"] = "1/1"
    _expect_runtime_error(lambda: validate_report(bad_ratio), "tactic-noise diagnostic", "tampered ratio")

    # flag off: no diagnostic keys anywhere, and the report is identical to one produced
    # from raw output without the head-constant field (byte-identical to earlier versions)
    raw_with = _motif_raw(prim_heads)
    raw_without = _motif_raw(prim_heads)
    del raw_without["accepted"][0]["motif_head_constants"]
    off_with = _post_process(raw_with, CAPS, TOOLCHAIN, None)
    off_without = _post_process(raw_without, CAPS, TOOLCHAIN, None)
    require(off_with == off_without, "flag-off report changed by the raw diagnostic field")
    for key in ("motif_head_constants", "likely_kernel_tactic_noise", "domain_head_ratio"):
        require(key not in off_with["accepted_motifs"][0], f"flag-off report carries {key}")
    require(dumps_report(off_with) == dumps_report(off_without), "flag-off rendering differs")
    validate_report(off_with)
    return {
        "primitive_report_flagged": True,
        "domain_report_not_flagged": True,
        "domain_report_ratio": m_dom["domain_head_ratio"],
        "tampered_diagnostic_rejected": 2,
        "flag_off_byte_identical": True,
    }


# ----------------------------------------------------------------------------------------
# 5. Optional live fixture scan (needs lean + lake on PATH)
# ----------------------------------------------------------------------------------------

PLANTED_STMT = "((a + b) + c) + 0 = (c * 1 + (b + a)) + 0"


def _planted_block(x: str, y: str, z: str) -> str:
    return (
        f"(Eq.trans (Nat.add_zero (({x} + {y}) + {z}))\n"
        f"    (Eq.trans (Nat.add_comm ({x} + {y}) {z})\n"
        f"      (Eq.trans (congrArg (fun t => {z} + t) (Nat.add_comm {x} {y}))\n"
        f"        (Eq.trans (congrArg (fun t => t + ({y} + {x})) (Eq.symm (Nat.mul_one {z})))\n"
        f"          (Eq.symm (Nat.add_zero ({z} * 1 + ({y} + {x}))))))))"
    )


PLANTED_SRC = f"""namespace TacticNoiseFixture

theorem host_one (a b c : Nat) : {PLANTED_STMT} :=
  {_planted_block("a", "b", "c")}

theorem host_two (p q r : Nat) : ((p + q) + r) + 0 = (r * 1 + (q + p)) + 0 :=
  {_planted_block("p", "q", "r")}

end TacticNoiseFixture
"""


def test_live_flag_tactic_noise() -> dict:
    require(shutil.which("lean") is not None, "live test needs `lean` on PATH")
    require(shutil.which("lake") is not None, "live test needs `lake` on PATH")
    toolchain = (REPO_ROOT / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    with tempfile.TemporaryDirectory(prefix="verge_m3_tactic_noise_") as tmp_dir:
        project = Path(tmp_dir) / "proj"
        project.mkdir()
        (project / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
        (project / "lakefile.toml").write_text(
            'name = "TacticNoiseFixture"\ndefaultTargets = ["TacticNoiseFixture"]\n\n'
            '[[lean_lib]]\nname = "TacticNoiseFixture"\n',
            encoding="utf-8",
        )
        (project / "TacticNoiseFixture.lean").write_text(PLANTED_SRC, encoding="utf-8")
        flagged = scan_motifs([(project, "TacticNoiseFixture")], build_first=True, flag_tactic_noise=True)
        plain = scan_motifs([(project, "TacticNoiseFixture")], build_first=True)

    require(len(flagged["accepted_motifs"]) >= 1, "live fixture accepted no motif")
    for m in flagged["accepted_motifs"]:
        heads = m["motif_head_constants"]
        require(isinstance(heads, list) and len(heads) >= 1, f"live motif without head constants: {m['index']}")
        require(heads == sorted(set(heads)), f"live head constants not sorted distinct: {heads}")
        require(all(isinstance(h, str) for h in heads), "live head constants are not strings")
        diag = classify_kernel_heads(heads)
        require(
            m["likely_kernel_tactic_noise"] == diag["likely_kernel_tactic_noise"],
            f"live motif {m['index']}: noise flag differs from the recomputed one",
        )
        require(
            m["domain_head_ratio"] == diag["domain_head_ratio"],
            f"live motif {m['index']}: ratio differs from the recomputed one",
        )
        require(Fraction(m["domain_head_ratio"]) == Fraction(diag["domain_head_ratio"]), "live ratio not exact")
        require(isinstance(m["likely_kernel_tactic_noise"], bool), "live noise flag is not a bool")
    validate_report(flagged)
    # the same scan without the flag carries no diagnostic keys
    require(flagged["k_before"] == plain["k_before"] and flagged["k_after"] == plain["k_after"], "flag changed K")
    for m in plain["accepted_motifs"]:
        for key in ("motif_head_constants", "likely_kernel_tactic_noise", "domain_head_ratio"):
            require(key not in m, f"flag-off live report carries {key}")
    return {
        "live_accepted_motifs": len(flagged["accepted_motifs"]),
        "live_noise_flags": [m["likely_kernel_tactic_noise"] for m in flagged["accepted_motifs"]],
        "live_domain_ratios": [m["domain_head_ratio"] for m in flagged["accepted_motifs"]],
        "live_flag_off_clean": True,
    }


def main() -> int:
    results = {
        "zero_eligible_report": test_zero_eligible_report(),
        "fail_closed_guards": test_fail_closed_guards(),
        "classify_kernel_heads": test_classify_kernel_heads(),
        "flag_tactic_noise_wiring": test_flag_tactic_noise_wiring(),
    }
    if shutil.which("lean") is not None and shutil.which("lake") is not None:
        results["live_flag_tactic_noise"] = test_live_flag_tactic_noise()
    else:
        results["live_flag_tactic_noise"] = "skipped (lean/lake not on PATH)"
    print(json.dumps({"verdict": "PASS", **results}, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
