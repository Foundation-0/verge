"""
Reproducible External-Library Verification Benchmark Harness for Verge (`M9` + `M3` + `DI-1` + `leanchecker --fresh`).

Benchmarks arbitrary third-party Lean 4 Lake libraries (`--target Label=ProjectDir:RootModule`)
alongside a built-in self-contained 4-archetype suite (`--include-archetypes`) for:
  1. Full-declaration kernel axiom footprint (`[]` vs `propext`, `Quot.sound`, `Classical.choice`, custom/sorry),
  2. Public + private `sorryAx`-aware unused hypothesis & unused value-binder cleanliness,
  3. Intra-proof DAG sharing, call-site recurrence EF reuse, and built `Expr.beta` hash-consed DAG compression,
  4. Cold `lake env leanchecker --fresh` kernel replay verification & certification throughput (thms/s, DAG-nodes/s).

Zero IEEE-754 floats, zero bare asserts, zero mutations to audited project directories.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from verge.exact import frac_str, require
from verge.lean_axiom_auditor import (
    _frac_decimal,
    audit_lean_library,
    check_di1_axiom_inflation,
)


def _rate_per_sec_decimal(count: int, elapsed_ns: int, places: int = 2) -> str:
    if elapsed_ns <= 0 or count <= 0:
        return _frac_decimal(Fraction(0), places)
    q = Fraction(count * 1_000_000_000, elapsed_ns)
    return _frac_decimal(q, places)


def _summarize_target_report(label: str, report: dict) -> dict:
    s = report["summary"]
    ef = report["ef_compression"]
    tm = report["timings"]
    kr = report["kernel_replay"]

    total_thms = int(s["total_user_theorems"])
    total_dag = int(ef["total_library_dag_nodes_all"])
    audit_ns = int(tm["audit_elapsed_ns"])
    replay_ns = int(tm["kernel_replay_elapsed_ns"])

    return {
        "label": label,
        "root_module": report["root_module"],
        "target_modules_count": report["target_modules_count"],
        "public_theorems": s["public_theorems"],
        "private_theorems": s["private_theorems"],
        "total_user_theorems": total_thms,
        "non_theorem_user_declarations": s["non_theorem_user_declarations"],
        "declared_user_axioms_count": s["declared_user_axioms_count"],
        "user_unsafe_declarations_count": len(s["user_unsafe_declarations"]),
        "all_declarations_pure_empty": s["all_declarations_pure_empty"],
        "all_declarations_axiom_union": s["all_declarations_axiom_union"],
        "verified_unused_prop_hypotheses": s["all_user_unused_prop_hypotheses_count"],
        "verified_unused_value_binders": s["all_user_unused_value_binders_count"],
        "sorry_tainted_unused_prop_hypotheses": s["sorry_tainted_unused_prop_hypotheses_count"],
        "total_library_dag_nodes": total_dag,
        "intra_dag_sharing_x": ef["intra_dag_sharing_ratio_decimal_3dp"],
        "ef_call_recurrence_x": ef["ef_lemma_reuse_ratio_decimal_3dp"],
        "ef_beta_inlined_dag_x": ef["ef_beta_inlined_dag_ratio_decimal_3dp"],
        "ef_beta_inlined_exact": ef["beta_inlined_metrics_exact"],
        "audit_ms": tm["audit_elapsed_ms_decimal"],
        "kernel_replay_requested": kr["requested"],
        "kernel_replay_verified": kr["verified"],
        "kernel_replay_ms": tm["kernel_replay_elapsed_ms_decimal"],
        "audit_theorems_per_sec": _rate_per_sec_decimal(total_thms, audit_ns, 2),
        "replay_theorems_per_sec": _rate_per_sec_decimal(total_thms, replay_ns, 2),
        "replay_dag_nodes_per_sec": _rate_per_sec_decimal(total_dag, replay_ns, 1),
    }


def _write_archetype_projects(base_dir: Path, toolchain: str) -> list[tuple[str, Path, str, bool]]:
    """
    Creates four self-contained external-library benchmark archetypes:
      1. PureConstructiveBench: constructive Peano/list library (`[]` axioms, replay PASS).
      2. StdClassicalBench: quotient + classical choice + propext library (replay PASS).
      3. QuotedPrimeModBench: multi-file library using primed (`M1'`) and guillemet (`«my-mod»`) modules (replay PASS).
      4. AdversarialBypassBench: `debug.skipKernelTC true` + `def` classical smuggling + private dead hyp (replay FAIL).
    Returns `(label, project_dir, root_module, expected_replay_ok)`.
    """
    specs: list[tuple[str, Path, str, bool]] = []

    # 1. PureConstructiveBench
    p1 = base_dir / "pure_constructive"
    p1.mkdir(parents=True)
    (p1 / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (p1 / "lakefile.toml").write_text(
        'name = "PureConstructiveBench"\ndefaultTargets = ["PureConstructiveBench"]\n\n'
        '[[lean_lib]]\nname = "PureConstructiveBench"\n',
        encoding="utf-8",
    )
    (p1 / "PureConstructiveBench.lean").write_text(
        """namespace PureConstructiveBench

private theorem zero_add_left : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add_left n)

private theorem succ_add_left (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (succ_add_left a b)

theorem add_comm_constructive : ∀ a b : Nat, a + b = b + a
  | 0, b => zero_add_left b
  | a + 1, b => (succ_add_left a b).trans (congrArg Nat.succ (add_comm_constructive a b))

theorem double_eq_add_self (n b : Nat) : n + n = b + 0 → n + n = b :=
  fun h => h

theorem chain_comm_involutive (x y : Nat) : (x + y) + 0 = y + x :=
  add_comm_constructive x y

end PureConstructiveBench
""",
        encoding="utf-8",
    )
    specs.append(("PureConstructiveBench", p1, "PureConstructiveBench", True))

    # 2. StdClassicalBench
    p2 = base_dir / "std_classical"
    p2.mkdir(parents=True)
    (p2 / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (p2 / "lakefile.toml").write_text(
        'name = "StdClassicalBench"\ndefaultTargets = ["StdClassicalBench"]\n\n'
        '[[lean_lib]]\nname = "StdClassicalBench"\n',
        encoding="utf-8",
    )
    (p2 / "StdClassicalBench.lean").write_text(
        """namespace StdClassicalBench

def ParityRel (a b : Nat) : Prop := a % 2 = b % 2

theorem quot_parity_sound {a b : Nat} (h : ParityRel a b) :
    Quot.mk ParityRel a = Quot.mk ParityRel b :=
  Quot.sound h

theorem prop_and_idempotent (P : Prop) : (P ∧ P) = P :=
  propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

theorem excluded_middle_double_neg {P : Prop} (h : ¬ ¬ P) : P :=
  match Classical.em P with
  | Or.inl hp => hp
  | Or.inr hnp => False.elim (h hnp)

end StdClassicalBench
""",
        encoding="utf-8",
    )
    specs.append(("StdClassicalBench", p2, "StdClassicalBench", True))

    # 3. QuotedPrimeModBench (`Q`, `Q.M1'`, `Q.«my-mod»`)
    p3 = base_dir / "quoted_prime"
    (p3 / "Q").mkdir(parents=True)
    (p3 / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (p3 / "lakefile.toml").write_text(
        'name = "Q"\ndefaultTargets = ["Q"]\n\n[[lean_lib]]\nname = "Q"\n',
        encoding="utf-8",
    )
    (p3 / "Q" / "M1'.lean").write_text(
        """namespace Q.M1'

theorem refl_nat' (x : Nat) : x = x := rfl

end Q.M1'
""",
        encoding="utf-8",
    )
    (p3 / "Q" / "my-mod.lean").write_text(
        """import Q.M1'

namespace Q.«my-mod»

theorem symm_from_prime {a b : Nat} (h : a = b) : b = a :=
  (Q.M1'.refl_nat' b).trans h.symm

end Q.«my-mod»
""",
        encoding="utf-8",
    )
    (p3 / "Q.lean").write_text(
        """import Q.M1'
import Q.«my-mod»

namespace Q

theorem root_combined {u v : Nat} (h : u = v) : u = v :=
  Q.«my-mod».symm_from_prime (Q.«my-mod».symm_from_prime h)

end Q
""",
        encoding="utf-8",
    )
    specs.append(("QuotedPrimeModBench", p3, "Q", True))

    # 4. AdversarialBypassBench (`skipKernelTC` + `def` classical smuggling + private dead hyp)
    p4 = base_dir / "adversarial_bypass"
    p4.mkdir(parents=True)
    (p4 / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (p4 / "lakefile.toml").write_text(
        'name = "AdversarialBypass"\ndefaultTargets = ["AdversarialBypass"]\n\n'
        '[[lean_lib]]\nname = "AdversarialBypass"\n',
        encoding="utf-8",
    )
    (p4 / "AdversarialBypass.lean").write_text(
        """import Lean

open Lean Elab Tactic

namespace AdversarialBypass

elab "assign_true_intro" : tactic => do
  let g ← getMainGoal
  g.assign (mkConst ``True.intro)
  replaceMainGoal []

def smuggled_em_def (P : Prop) : P ∨ ¬ P := Classical.em P

private theorem priv_dead_hyp (n : Nat) (hUnusedPriv : True) : n = n := rfl

set_option debug.skipKernelTC true in
theorem skipped_kernel_false : False := by
  assign_true_intro

theorem derived_bogus : 1 = 2 :=
  (priv_dead_hyp 1 True.intro).trans skipped_kernel_false.elim

end AdversarialBypass
""",
        encoding="utf-8",
    )
    specs.append(("AdversarialBypassBench", p4, "AdversarialBypass", False))
    return specs


def run_external_benchmark(
    targets: list[tuple[str, Path, str]],
    include_archetypes: bool = True,
    build_targets: bool = False,
    replay_fresh: bool = False,
    toolchain_hint_file: Path | None = None,
    timeout_seconds: int = 300,
) -> dict:
    repo_root = Path(__file__).resolve().parent.parent
    tc_path = toolchain_hint_file or (repo_root / "lean" / "lean-toolchain")
    toolchain = tc_path.read_text(encoding="utf-8").strip() if tc_path.is_file() else "leanprover/lean4:v4.36.0"

    rows: list[dict] = []
    archetype_assertions: dict = {}

    for label, proj_dir, root_mod in targets:
        rep = audit_lean_library(
            proj_dir,
            root_mod,
            build_first=build_targets,
            timeout_seconds=timeout_seconds,
            replay_kernel=True,
            replay_fresh=replay_fresh,
            inline_beta=True,
        )
        require(
            rep["kernel_replay"]["verified"] is True,
            f"External target {label} ({root_mod}) failed leanchecker --fresh: {rep['kernel_replay']}",
        )
        rows.append(_summarize_target_report(label, rep))

    if include_archetypes:
        with tempfile.TemporaryDirectory(prefix="verge_ext_bench_") as tmp_dir:
            arch_specs = _write_archetype_projects(Path(tmp_dir), toolchain)
            arch_reports: dict[str, dict] = {}
            for label, proj_dir, root_mod, expect_replay_ok in arch_specs:
                rep = audit_lean_library(
                    proj_dir,
                    root_mod,
                    build_first=True,
                    timeout_seconds=timeout_seconds,
                    replay_kernel=True,
                    replay_fresh=False,
                    inline_beta=True,
                )
                require(
                    bool(rep["kernel_replay"]["verified"]) is expect_replay_ok,
                    f"Archetype {label} kernel replay expected {expect_replay_ok}, got {rep['kernel_replay']}",
                )
                arch_reports[label] = rep
                rows.append(_summarize_target_report(label, rep))

            pure_rep = arch_reports["PureConstructiveBench"]
            std_rep = arch_reports["StdClassicalBench"]
            quoted_rep = arch_reports["QuotedPrimeModBench"]
            adv_rep = arch_reports["AdversarialBypassBench"]

            require(pure_rep["summary"]["all_declarations_pure_empty"] is True, "PureConstructiveBench must be []")
            require(
                set(std_rep["summary"]["all_declarations_axiom_union"])
                == {"Classical.choice", "Quot.sound", "propext"},
                f"Unexpected StdClassicalBench axioms: {std_rep['summary']['all_declarations_axiom_union']}",
            )
            require(
                quoted_rep["target_modules_count"] == 3 and quoted_rep["summary"]["all_declarations_pure_empty"] is True,
                f"QuotedPrimeModBench expected 3 pure modules, got {quoted_rep}",
            )
            require(
                "Classical.choice" in adv_rep["summary"]["non_theorem_axiom_union"],
                "AdversarialBypassBench failed to catch def classical smuggling",
            )
            require(
                adv_rep["summary"]["private_unused_prop_hypotheses_count"] == 1,
                "AdversarialBypassBench failed to catch private dead hypothesis",
            )
            di1_adv = check_di1_axiom_inflation(pure_rep, adv_rep)
            require(
                di1_adv["admitted"] is False
                and "AXIOM_INFLATION" in di1_adv["rejection_reasons"]
                and "KERNEL_REPLAY_FAILED" in di1_adv["rejection_reasons"],
                f"DI-1 failed to reject AdversarialBypassBench on both smuggling and skipKernelTC: {di1_adv}",
            )
            archetype_assertions = {
                "pure_constructive_verified": True,
                "std_classical_footprint_exact": True,
                "quoted_prime_and_guillemet_modules_verified": True,
                "adversarial_skip_kernel_tc_caught_by_replay": True,
                "adversarial_def_smuggling_caught_by_m9": True,
                "adversarial_private_dead_hyp_caught": True,
                "di1_multi_reason_rejection": di1_adv["verdict"],
            }

    total_checked_thms = sum(int(r["total_user_theorems"]) for r in rows)
    total_checked_dag = sum(int(r["total_library_dag_nodes"]) for r in rows)

    return {
        "schema_version": "verge-external-benchmark-v1",
        "toolchain": toolchain,
        "replay_mode": "fresh" if replay_fresh else "module",
        "libraries_benchmarked": len(rows),
        "total_user_theorems_audited": total_checked_thms,
        "total_dag_nodes_audited": total_checked_dag,
        "archetype_gate_checks": archetype_assertions,
        "results": rows,
    }


def format_benchmark_markdown(bench: dict) -> str:
    replay_col = "`leanchecker --fresh`" if bench.get("replay_mode") == "fresh" else "`leanchecker` Replay"
    lines = [
        f"| Library | Modules | User Thms (Pub+Priv) | Full-Module Axioms | Dead Hyps / Val Binders | Intra-DAG | EF Recurrence / Beta-DAG | Audit (ms) | {replay_col} |",
        "|---|---:|---:|---|---:|---:|---|---:|---|",
    ]
    for r in bench["results"]:
        axs = "`[]`" if not r["all_declarations_axiom_union"] else "`" + ", ".join(r["all_declarations_axiom_union"]) + "`"
        beta_s = f"{r['ef_beta_inlined_dag_x']}x" if r["ef_beta_inlined_exact"] else "capped"
        kr_status = "PASS" if r["kernel_replay_verified"] else "FAIL (caught)"
        lines.append(
            f"| **{r['label']}** (`{r['root_module']}`) | `{r['target_modules_count']}` | "
            f"`{r['total_user_theorems']}` (`{r['public_theorems']}+{r['private_theorems']}`) | "
            f"{axs} | `{r['verified_unused_prop_hypotheses']}` / `{r['verified_unused_value_binders']}` | "
            f"`{r['intra_dag_sharing_x']}x` | `{r['ef_call_recurrence_x']}x` / `{beta_s}` | "
            f"`{r['audit_ms']}` | **{kr_status}** (`{r['kernel_replay_ms']}` ms, `{r['replay_theorems_per_sec']}` thm/s) |"
        )
    return "\n".join(lines) + "\n"


def _parse_target_spec(spec: str) -> tuple[str, Path, str]:
    require("=" in spec and ":" in spec, f"Expected --target Label=ProjectDir:RootModule, got {spec!r}")
    label, rest = spec.split("=", 1)
    proj_str, mod_str = rest.rsplit(":", 1)
    require(len(label) > 0 and len(proj_str) > 0 and len(mod_str) > 0, f"Malformed --target spec: {spec!r}")
    return label, Path(proj_str).resolve(), mod_str


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Reproducible external-library verification benchmark harness for Verge."
    )
    parser.add_argument(
        "--target",
        action="append",
        default=[],
        help="External target in `Label=ProjectDir:RootModule` form (repeatable).",
    )
    parser.add_argument(
        "--no-archetypes",
        action="store_true",
        help="Skip built-in 4-library external archetype benchmark suite.",
    )
    parser.add_argument(
        "--build-targets",
        action="store_true",
        help="Run `LEAN_NUM_THREADS=1 lake build` on each `--target` before auditing.",
    )
    parser.add_argument(
        "--replay-fresh",
        action="store_true",
        help="Run full `leanchecker --fresh` (including Init/upstream) on external `--target` entries.",
    )
    parser.add_argument("--timeout", type=int, default=300, help="Per-command timeout in seconds.")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON benchmark report output path.")
    parser.add_argument("--markdown-out", type=Path, default=None, help="Optional Markdown summary output path.")
    args = parser.parse_args(argv)

    parsed_targets = [_parse_target_spec(s) for s in args.target]
    include_arch = not args.no_archetypes
    require(len(parsed_targets) > 0 or include_arch, "At least one --target or archetypes must be enabled")

    bench = run_external_benchmark(
        targets=parsed_targets,
        include_archetypes=include_arch,
        build_targets=args.build_targets,
        replay_fresh=args.replay_fresh,
        timeout_seconds=args.timeout,
    )
    md = format_benchmark_markdown(bench)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(bench, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if args.markdown_out is not None:
        args.markdown_out.parent.mkdir(parents=True, exist_ok=True)
        args.markdown_out.write_text(md, encoding="utf-8")
    print(md, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
