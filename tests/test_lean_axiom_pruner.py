#!/usr/bin/env python3
"""
Stage-2 Live Lean 4 M9 v2 Transitive Axiom-Pruning Test Suite.

Runs `verge.lean_axiom_pruner` sequentially (`LEAN_NUM_THREADS=1`, zero floats, zero bare asserts) on
temporary Lean 4.36.0 Lake fixtures and checks, per planted theorem, the exact axiom set before and
after pruning and the pass in whose stage the axiom set dropped:
  1. positive fixtures for dead code (P0), reducible helpers (P1), classical reasoning on decidable
     propositions (P2), a planted same-statement pair (P3) and rewriting along `propext` (P4);
  2. negative controls that must not be reported as reduced (excluded middle for an arbitrary
     proposition, a statement that is an equality of propositions, an axiom-free theorem, a
     user-declared axiom, a statement that itself mentions `Classical.propDecidable`, a proposition
     whose only `Decidable` instance is `Classical.propDecidable`, a P2 rewrite whose instance
     carries a user axiom, a same-statement theorem in a module that is not imported);
  3. controls on the gates themselves: a deliberately wrong rewrite rule must be rejected by the
     kernel and yield zero reductions; switching off the scope restriction of P3 must change the
     outcome of the two scope fixtures (so the restriction is shown to be live); each consistency
     check of the Python post-processing and each input check must reject an input violating it;
  4. one known limit, pinned so that a change is noticed: P2 uses a `Decidable` instance that is
     declared after the theorem in the same file (`late_inst_user`), so that suggestion cannot be
     written at the position of the theorem.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from verge.exact import require
from verge.lean_axiom_pruner import SCHEMA_VERSION, check_independent, prune_lean_library, summarize_prune

TRIO = ["Classical.choice", "Quot.sound", "propext"]
PROPEXT = ["propext"]
QUOT_PROPEXT = ["Quot.sound", "propext"]

FIXTURE_MAIN = """namespace PruneFx

-- P0: dead code
theorem dead_have_em (P : Prop) (n : Nat) : n + 0 = n := by
  have _e := Classical.em P
  exact Nat.add_zero n

theorem dead_chain (P : Prop) (n : Nat) : n + 0 = n := by
  have a := Classical.em P
  have b : P ∨ ¬ P := a
  have _c : P ∨ ¬ P := b
  exact Nat.add_zero n

theorem dead_beta (P : Prop) (n : Nat) : n + 0 = n :=
  (fun (_ : P ∨ ¬ P) => Nat.add_zero n) (Classical.em P)

theorem dead_hyp_user (n : Nat) (h : n = n) : n + 0 = n := by
  have _u := h
  exact Nat.add_zero n

-- P1: classical only through a helper that is itself reducible
theorem via_helper (n : Nat) : n + 0 = n := dead_have_em True n

theorem via_helper2 (n : Nat) : 0 + (n + 0) = n := by
  have h := via_helper n
  exact (Nat.zero_add (n + 0)).trans h

-- P2: classical reasoning on decidable propositions
theorem em_dec (n m : Nat) : n = m ∨ ¬ n = m := Classical.em (n = m)
theorem bycontra_dec (n m : Nat) (h : ¬ ¬ n = m) : n = m := Classical.byContradiction h
theorem em_under_binder : ∀ a b : Nat, a = b ∨ ¬ a = b := fun a b => Classical.em (a = b)
theorem bycases_dec (n m : Nat) : n ≤ m ∨ m < n :=
  Classical.byCases (fun h : n ≤ m => Or.inl h) (fun h => Or.inr (Nat.lt_of_not_le h))
theorem notnot_dec (n m : Nat) (h : ¬ ¬ n ≤ m) : n ≤ m := Classical.not_not.mp h
theorem propdec_inst (n : Nat) : n = n ∨ ¬ n = n := @Decidable.em (n = n) (Classical.propDecidable _)
theorem propdec_in_statement (n : Nat) : @ite Nat (n = n) (Classical.propDecidable _) 1 2 = 1 :=
  @if_pos (n = n) (Classical.propDecidable _) rfl Nat 1 2

-- P3: same-type alternative
def fxId (n : Nat) : Nat := n
theorem p3_tainted (a : Nat) : fxId a = a :=
  Or.elim (Classical.em (∀ f : Nat → Nat, f a = a)) (fun _ => rfl) (fun _ => rfl)
theorem p3_clean (a : Nat) : fxId a = a := rfl
theorem p3_user (a : Nat) : fxId (fxId a) = a := (p3_tainted (fxId a)).trans (p3_tainted a)

def fxId2 (n : Nat) : Nat := n
theorem p3_late_tainted (a : Nat) : fxId2 a = a :=
  Or.elim (Classical.em (∀ f : Nat → Nat, f a = a)) (fun _ => rfl) (fun _ => rfl)
theorem p3_late_user (a : Nat) : fxId2 (fxId2 a) = a :=
  (p3_late_tainted (fxId2 a)).trans (p3_late_tainted a)
theorem p3_late_clean (a : Nat) : fxId2 a = a := rfl

theorem leak_tainted {x : Bool} : x = true → x = false → False :=
  fun h₁ h₂ => Or.elim (Classical.em (∀ f : Nat → Nat, f 0 = 0))
    (fun _ => absurd (h₁.symm.trans h₂) (fun h => Bool.noConfusion h))
    (fun _ => absurd (h₁.symm.trans h₂) (fun h => Bool.noConfusion h))
theorem leak_user (x : Bool) (h₁ : x = true) (h₂ : x = false) : 1 = 2 :=
  (leak_tainted h₁ h₂).elim

-- P4: propext through rewriting
theorem rw_goal (p q r : Prop) (h : p ↔ q) (hq : q ∧ r) : p ∧ r := by
  rw [h]; exact hq
theorem rw_hyp (p q r : Prop) (h : p ↔ q) (hp : p ∨ r) : q ∨ r := by
  rw [h] at hp; exact hp
theorem simp_only_close (p : Prop) (hp : p) : p ∧ True := by
  simp only [and_true]; exact hp
theorem simp_close (a b : Nat) (h : a = b) : b = a ∧ True := by
  simp [h]
theorem subst_tri (p q : Prop) (h : p ↔ q) (hp : p) : q := propext h ▸ hp
theorem under_forall (p q : Nat → Prop) (h : ∀ n, p n ↔ q n) (hq : ∀ n, q n) : ∀ n, p n := by
  simp only [h]; exact hq
theorem under_exists (p q : Nat → Prop) (h : ∀ n, p n ↔ q n) (hq : ∃ n, q n) : ∃ n, p n := by
  simp only [h]; exact hq
theorem eq_lemma (p : Prop) : (p ∧ True) = p := propext ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
theorem uses_eq_lemma (p : Prop) (hp : p) : p ∧ True := by
  rw [eq_lemma]; exact hp
theorem nat_simp (a b : Nat) : a + b = b + a := by
  simp [Nat.add_comm]
theorem imp_simp (p q : Prop) (h : p ↔ q) (hq : q → q) : p → p := by
  simp only [h]; exact hq
theorem ite_simp (a : Nat) (h : a = 0) : (if a = 0 then 1 else 2) = 1 := by simp [h]
theorem not_rw (p q : Prop) (h : p ↔ q) (hq : ¬ q) : ¬ p := by
  rw [h]; exact hq
theorem iff_rw (p q r : Prop) (h : p ↔ q) (hq : q ↔ r) : p ↔ r := by
  rw [h]; exact hq
theorem decide_simp (a b : Nat) (h : a ≤ b) : decide (a ≤ b ∧ True) = true := by
  simp [h]

-- known limit: propext through the support lemmas of a decision procedure
theorem omega_limit (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

-- negative controls
theorem lem (P : Prop) : P ∨ ¬ P := Classical.em P
theorem prop_eq_stmt : (True ∧ True) = True := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
theorem axiom_free (n : Nat) : n + 0 = n := Nat.add_zero n
axiom userAx : ∀ n : Nat, n * 1 = n
theorem uses_user_axiom (n : Nat) : n * 1 = n := userAx n

-- discarded candidate: the only Decidable instance carries a user axiom, so the P2 rewrite is
-- accepted by the kernel but its axiom set is not a subset of the original one
def axP (n : Nat) : Prop := ∀ f : Nat → Nat, f n = n
axiom axDec (n : Nat) : Decidable (axP n)
noncomputable instance axInst (n : Nat) : Decidable (axP n) := axDec n
theorem ax_inst_user (n : Nat) : axP n ∨ ¬ axP n := Classical.em _

-- h0 is unused before and after dead-code elimination, h1 only after
theorem pre_unused (n : Nat) (h0 : n = n) (h1 : n = n) : n + 0 = n := by
  have _u := h1
  exact Nat.add_zero n

-- the statement is an equality of propositions: P4 must not be attempted at all
theorem prop_eq_rw (p q : Prop) (h : p ↔ q) : (p ∧ True) = (q ∧ True) := by
  rw [h]

-- known limit: P2 uses an instance that is declared after the theorem in the same file
def lateP (n : Nat) : Prop := n = n
theorem late_inst_user (n : Nat) : lateP n ∨ ¬ lateP n := Classical.em _
instance lateInst (n : Nat) : Decidable (lateP n) := inferInstanceAs (Decidable (n = n))

end PruneFx
"""

FIXTURE_INST = """attribute [instance low] Classical.propDecidable

namespace PruneFxInst

theorem em_only_classical_instance (f : Nat → Nat) : (∀ n, f n = n) ∨ ¬ (∀ n, f n = n) :=
  Classical.em _
theorem em_real_instance (n m : Nat) : n = m ∨ ¬ n = m := Classical.em (n = m)
theorem propdec_only_classical_instance (f : Nat → Nat) : (∀ n, f n = n) ∨ ¬ (∀ n, f n = n) :=
  @Decidable.em _ (Classical.propDecidable _)

end PruneFxInst
"""

# P3 visibility across modules: `clean` lives in a module that `User` does not import
FIXTURE_P3_MODULES = {
    "PruneFxP3Base": """namespace PruneFxP3
def idf (n : Nat) : Nat := n
theorem tainted (a : Nat) : idf a = a :=
  Or.elim (Classical.em (∀ f : Nat → Nat, f a = a)) (fun _ => rfl) (fun _ => rfl)
end PruneFxP3
""",
    "PruneFxP3Sib": """import PruneFxP3Base
namespace PruneFxP3
theorem clean (a : Nat) : idf a = a := rfl
end PruneFxP3
""",
    "PruneFxP3User": """import PruneFxP3Base
namespace PruneFxP3
theorem user_no_sib (a : Nat) : idf (idf a) = a := (tainted (idf a)).trans (tainted a)
end PruneFxP3
""",
    "PruneFxP3UserSib": """import PruneFxP3Sib
namespace PruneFxP3
theorem user_with_sib (a : Nat) : idf (idf a) = a := (tainted (idf a)).trans (tainted a)
end PruneFxP3
""",
    "PruneFxP3": """import PruneFxP3Base
import PruneFxP3Sib
import PruneFxP3User
import PruneFxP3UserSib
""",
}
P3_PREFIXES = ["PruneFxP3Base", "PruneFxP3Sib", "PruneFxP3User", "PruneFxP3UserSib"]

# name -> (axioms before, axioms after, passes at which the axiom set strictly dropped)
EXPECTED_REDUCED = {
    "dead_have_em": (TRIO, [], ["P0"]),
    "dead_chain": (TRIO, [], ["P0"]),
    "dead_beta": (TRIO, [], ["P0"]),
    "via_helper": (TRIO, [], ["P1"]),
    "via_helper2": (TRIO, [], ["P1"]),
    "em_dec": (TRIO, [], ["P2"]),
    "bycontra_dec": (TRIO, [], ["P2"]),
    "em_under_binder": (TRIO, [], ["P2"]),
    "bycases_dec": (TRIO, [], ["P2"]),
    "notnot_dec": (TRIO, [], ["P2"]),
    "propdec_inst": (TRIO, [], ["P2"]),
    "p3_user": (TRIO, [], ["P3"]),
    "rw_goal": (PROPEXT, [], ["P4"]),
    "rw_hyp": (PROPEXT, [], ["P4"]),
    "simp_only_close": (PROPEXT, [], ["P4"]),
    "simp_close": (PROPEXT, [], ["P4"]),
    "subst_tri": (PROPEXT, [], ["P4"]),
    "under_forall": (QUOT_PROPEXT, [], ["P4"]),
    "under_exists": (QUOT_PROPEXT, [], ["P4"]),
    "uses_eq_lemma": (PROPEXT, [], ["P4"]),
    "nat_simp": (PROPEXT, [], ["P4"]),
    "imp_simp": (PROPEXT, [], ["P4"]),
    "ite_simp": (PROPEXT, [], ["P4"]),
    "not_rw": (PROPEXT, [], ["P4"]),
    "iff_rw": (PROPEXT, [], ["P4"]),
    "decide_simp": (PROPEXT, [], ["P4"]),
    "late_inst_user": (TRIO, [], ["P2"]),
}

# name -> axiom set that must be reported unchanged
EXPECTED_UNCHANGED = {
    "lem": TRIO,
    "prop_eq_stmt": PROPEXT,
    "eq_lemma": PROPEXT,
    "axiom_free": [],
    "uses_user_axiom": ["PruneFx.userAx"],
    "propdec_in_statement": TRIO,
    "p3_tainted": TRIO,
    "p3_clean": [],
    "p3_late_tainted": TRIO,
    "p3_late_user": TRIO,
    "p3_late_clean": [],
    "leak_tainted": TRIO,
    "leak_user": TRIO,
    "omega_limit": QUOT_PROPEXT,
    "dead_hyp_user": [],
    "ax_inst_user": TRIO,
    "pre_unused": [],
    "prop_eq_rw": PROPEXT,
}


def _write_temp_lake_project(root: Path, toolchain: str, modules: dict[str, str]) -> None:
    names = sorted(modules)
    (root / "lean-toolchain").write_text(toolchain.strip() + "\n", encoding="utf-8")
    targets = ", ".join(f'"{n}"' for n in names)
    libs = "".join(f'\n[[lean_lib]]\nname = "{n}"\n' for n in names)
    (root / "lakefile.toml").write_text(
        f'name = "{names[0]}"\ndefaultTargets = [{targets}]\n{libs}',
        encoding="utf-8",
    )
    for n in names:
        (root / f"{n}.lean").write_text(modules[n], encoding="utf-8")


def _by_name(report: dict, namespace: str) -> dict:
    return {t["name"][len(namespace) + 1 :]: t for t in report["theorems"] if t["name"].startswith(namespace + ".")}


def _unchanged(rec: dict) -> bool:
    return (
        sorted(rec["axioms_after"]) == sorted(rec["axioms_before"])
        and rec["certified"] is False
        and rec["reductions"] == []
    )


def check_main_fixture(report: dict) -> dict:
    require(report["schema_version"] == SCHEMA_VERSION, f"Unexpected schema {report['schema_version']}")
    require(report["unsound_test_rule"] is False, "Main run must not use the unsound test rule")
    require(report["p3_scope_disabled_for_test"] is False, "Main run must keep the P3 scope restriction")
    recs = _by_name(report, "PruneFx")
    planted = set(EXPECTED_REDUCED) | set(EXPECTED_UNCHANGED)
    with_range = {n for n, t in recs.items() if t["has_source_range"]}
    require(with_range == planted, f"Fixture theorem set mismatch: {sorted(with_range ^ planted)}")

    table = {}
    for name, (before, after, passes) in sorted(EXPECTED_REDUCED.items()):
        rec = recs[name]
        require(sorted(rec["axioms_before"]) == before, f"{name}: axioms_before {rec['axioms_before']}")
        require(sorted(rec["axioms_after"]) == after, f"{name}: axioms_after {rec['axioms_after']}")
        require(rec["certified"] is True, f"{name}: expected a certified reduction")
        got = [r["pass"] for r in rec["reductions"]]
        require(got == passes, f"{name}: reduction attributed to {got}, expected {passes}")
        require(rec["kernel_rejected"] == [], f"{name}: unexpected kernel rejection")
        table[name] = {"before": before, "after": after, "pass": passes}

    for name, axioms in sorted(EXPECTED_UNCHANGED.items()):
        rec = recs[name]
        require(sorted(rec["axioms_before"]) == axioms, f"{name}: axioms_before {rec['axioms_before']}")
        require(_unchanged(rec), f"{name}: negative control was reported as reduced")
        table[name] = {"before": axioms, "after": axioms, "pass": []}

    # dead hypothesis exposed by dead-code elimination
    dead = recs["dead_hyp_user"]
    require(dead["dead_after_dce"] == ["h"], f"dead_after_dce: {dead['dead_after_dce']}")
    require(dead["passes_applied"] == ["P0"], f"dead_hyp_user passes: {dead['passes_applied']}")
    # h0 of pre_unused was unused before dead-code elimination as well, so only h1 is reported
    require(recs["pre_unused"]["dead_after_dce"] == ["h1"], f"pre_unused: {recs['pre_unused']['dead_after_dce']}")
    others_dead = sorted(
        n for n, t in recs.items() if t["dead_after_dce"] and n not in ("dead_hyp_user", "pre_unused")
    )
    require(others_dead == [], f"Unexpected dead_after_dce entries: {others_dead}")

    # a candidate the kernel accepts but whose axiom set is not a subset of the original one is
    # discarded, not kept
    axu = recs["ax_inst_user"]
    require(
        axu["discarded"] == [{"pass": "P2", "axioms": ["PruneFx.axDec"]}] and axu["kernel_rejected"] == [],
        f"ax_inst_user: discarded {axu['discarded']}, rejected {axu['kernel_rejected']}",
    )
    require(axu["passes_applied"] == [], f"ax_inst_user passes: {axu['passes_applied']}")

    # statement-level propext: P4 is not attempted on the theorem itself. Its one rewriting site is
    # visited once, by the attempt to build an Iff companion, which gives up at the `Eq` context;
    # attempting P4 on the theorem as well would visit it a second time.
    pe = recs["prop_eq_rw"]
    require(pe["passes_applied"] == [] and pe["p4_give_up"] == ["ctx:Eq"], f"prop_eq_rw: {pe}")

    # a naturally wrong candidate: the statement mentions Classical.propDecidable, the rewritten
    # proof no longer has that type, and the kernel refuses it
    rej = recs["propdec_in_statement"]["kernel_rejected"]
    require(
        [(r["pass"], r["reason"]) for r in rej] == [("P2", "declTypeMismatch")],
        f"propdec_in_statement: expected one P2 kernel rejection, got {rej}",
    )

    # suggested replacements, at the level of constants
    expected_subs = {
        "via_helper": [{"pass": "P1", "from": "PruneFx.dead_have_em", "to": "PruneFx.dead_have_em"}],
        "em_dec": [{"pass": "P2", "from": "Classical.em", "to": "Decidable.em"}],
        "bycontra_dec": [{"pass": "P2", "from": "Classical.byContradiction", "to": "Decidable.byContradiction"}],
        "propdec_inst": [{"pass": "P2", "from": "Classical.propDecidable", "to": "instDecidableEqNat"}],
        "p3_user": [{"pass": "P3", "from": "PruneFx.p3_tainted", "to": "PruneFx.p3_clean"}],
        "late_inst_user": [{"pass": "P2", "from": "Classical.em", "to": "Decidable.em"}],
        "dead_have_em": [],
        "lem": [],
    }
    for name, subs in sorted(expected_subs.items()):
        require(recs[name]["substitutions"] == subs, f"{name}: substitutions {recs[name]['substitutions']}")

    # blame lists
    lem_blame = recs["lem"]["blame"]
    require(sorted(lem_blame) == TRIO, f"lem blame keys: {sorted(lem_blame)}")
    for ax in TRIO:
        require(
            lem_blame[ax] == [{"name": "Classical.em", "scope": "external"}],
            f"lem blame for {ax}: {lem_blame[ax]}",
        )
    require(
        recs["uses_user_axiom"]["blame"] == {"PruneFx.userAx": [{"name": "PruneFx.userAx", "scope": "local"}]},
        f"uses_user_axiom blame: {recs['uses_user_axiom']['blame']}",
    )
    require(
        recs["p3_late_user"]["blame"]["propext"] == [{"name": "PruneFx.p3_late_tainted", "scope": "local"}],
        f"p3_late_user blame: {recs['p3_late_user']['blame']}",
    )
    require(recs["p3_late_user"]["passes_applied"] == [], "p3_late_user: a later declaration was used")
    require(recs["leak_user"]["passes_applied"] == [], "leak_user: a candidate outside the import closure was used")

    s = report["summary"]
    require(s["certified_reductions_total"] == len(EXPECTED_REDUCED), f"total {s['certified_reductions_total']}")
    require(s["became_axiom_free"] == len(EXPECTED_REDUCED), f"axiom-free {s['became_axiom_free']}")
    steps = {"P0": 3, "P1": 2, "P2": 7, "P3": 1, "P4": 14}
    require(s["certified_reduction_steps_by_pass"] == steps, f"steps {s['certified_reduction_steps_by_pass']}")
    require(s["kernel_rejected_candidates"] == 1, f"kernel rejections {s['kernel_rejected_candidates']}")
    require(s["discarded_candidates"] == 1, f"discarded {s['discarded_candidates']}")
    require(s["p4_give_up_histogram"] == {"ctx:Eq": 1}, f"give-ups {s['p4_give_up_histogram']}")
    require(
        s["dead_after_dce"]
        == [
            {"name": "PruneFx.dead_hyp_user", "hypotheses": ["h"]},
            {"name": "PruneFx.pre_unused", "hypotheses": ["h1"]},
        ],
        f"summary dead_after_dce {s['dead_after_dce']}",
    )
    require(s["independent_check_mismatches"] == 0, "independent re-check disagrees")
    require(
        s["independent_check_covered"] == s["certified_reductions_total"] + s["external_helpers_certified"],
        "independent re-check coverage",
    )
    return {
        "fixtures": table,
        "planted_theorems": len(planted),
        "certified_reductions": s["certified_reductions_total"],
        "became_axiom_free": s["became_axiom_free"],
        "certified_reduction_steps_by_pass": s["certified_reduction_steps_by_pass"],
        "negative_controls_unchanged": len(EXPECTED_UNCHANGED),
        "kernel_rejected_candidates": s["kernel_rejected_candidates"],
        "discarded_candidates": s["discarded_candidates"],
        "independent_check_covered": s["independent_check_covered"],
        "dead_after_dce": s["dead_after_dce"],
        "classical_decidable_pairs_in_environment": report["classical_decidable_pairs"],
        "known_limit_p2_instance_declared_later": {
            "theorem": "PruneFx.late_inst_user",
            "reduced_by": [r["pass"] for r in recs["late_inst_user"]["reductions"]],
        },
    }


def check_unsound_rule_control(report: dict) -> dict:
    """The wrong rule `Classical.em p -> Decidable.em p instDecidableTrue` claims an empty axiom set."""
    require(report["unsound_test_rule"] is True, "Unsound run must echo the switch")
    recs = _by_name(report, "PruneFx")
    rejected = {}
    for name, rec in sorted(recs.items()):
        require(_unchanged(rec), f"{name}: reduction reported under the unsound rule")
        for r in rec["kernel_rejected"]:
            require(r["pass"] == "UNSOUND", f"{name}: rejection from unexpected pass {r['pass']}")
            require(r["claimed_axioms"] == [], f"{name}: unsound rule claimed {r['claimed_axioms']}")
            require(len(rec["axioms_before"]) > 0, f"{name}: rule fired on an axiom-free theorem")
            rejected[name] = r["reason"]
    require("lem" in rejected, "The unsound rule did not fire on lem")
    require("em_dec" in rejected, "The unsound rule did not fire on em_dec")
    s = report["summary"]
    require(s["certified_reductions_total"] == 0, f"unsound run reported {s['certified_reductions_total']} reductions")
    require(s["kernel_rejected_candidates"] == len(rejected), "kernel rejection count mismatch")
    require(len(rejected) == 11, f"Expected 11 kernel rejections, got {len(rejected)}")
    return {
        "wrong_candidates_claiming_empty_axiom_set": len(rejected),
        "kernel_rejected": len(rejected),
        "kernel_rejection_reasons": sorted(set(rejected.values())),
        "certified_reductions": s["certified_reductions_total"],
    }


def check_p3_scope_control(report: dict) -> dict:
    require(report["p3_scope_disabled_for_test"] is True, "Scope-off run must echo the switch")
    recs = _by_name(report, "PruneFx")
    out = {}
    for name in ("leak_user", "p3_late_user", "p3_user"):
        rec = recs[name]
        require(
            rec["certified"] is True and rec["axioms_after"] == [] and [r["pass"] for r in rec["reductions"]] == ["P3"],
            f"{name}: expected a P3 reduction once the scope restriction is off, got {rec['reductions']}",
        )
        out[name] = {"reduced_by": "P3", "substitutions": rec["substitutions"]}
    require(
        recs["p3_late_user"]["substitutions"]
        == [{"pass": "P3", "from": "PruneFx.p3_late_tainted", "to": "PruneFx.p3_late_clean"}],
        f"p3_late_user: {recs['p3_late_user']['substitutions']}",
    )
    leak = recs["leak_user"]["substitutions"]
    require(
        len(leak) == 1 and leak[0]["from"] == "PruneFx.leak_tainted" and not leak[0]["to"].startswith("PruneFx."),
        f"leak_user: expected a replacement from outside the fixture, got {leak}",
    )
    return out


def check_instance_fixture(report: dict) -> dict:
    recs = _by_name(report, "PruneFxInst")
    guarded = recs["em_only_classical_instance"]
    require(sorted(guarded["axioms_before"]) == TRIO, f"guarded before: {guarded['axioms_before']}")
    require(_unchanged(guarded), "Classical.propDecidable instance was accepted as a Decidable instance")
    require(guarded["passes_applied"] == [], f"guarded passes: {guarded['passes_applied']}")
    require(guarded["kernel_rejected"] == [] and guarded["discarded"] == [], "guard must act before the kernel")
    real = recs["em_real_instance"]
    require(sorted(real["axioms_before"]) == TRIO and real["axioms_after"] == [], "em_real_instance not reduced")
    require([r["pass"] for r in real["reductions"]] == ["P2"], f"em_real_instance: {real['reductions']}")
    # an explicit `Classical.propDecidable p` whose only synthesizable instance is again
    # `Classical.propDecidable p` must not be rewritten at all
    explicit = recs["propdec_only_classical_instance"]
    require(sorted(explicit["axioms_before"]) == TRIO and _unchanged(explicit), "propdec_only_classical_instance changed")
    require(explicit["passes_applied"] == [], f"propdec_only_classical_instance passes: {explicit['passes_applied']}")
    return {
        "em_only_classical_instance": "unchanged",
        "em_real_instance": "reduced_by_P2",
        "propdec_only_classical_instance": "unchanged",
    }


def check_p3_module_fixture(report: dict) -> dict:
    """A same-statement theorem in a sibling module is used only where that module is imported."""
    recs = _by_name(report, "PruneFxP3")
    require(sorted(recs) == ["clean", "tainted", "user_no_sib", "user_with_sib"], f"P3 module fixture: {sorted(recs)}")
    with_sib = recs["user_with_sib"]
    require(
        with_sib["axioms_after"] == [] and [r["pass"] for r in with_sib["reductions"]] == ["P3"],
        f"user_with_sib: {with_sib['reductions']}",
    )
    require(
        with_sib["substitutions"] == [{"pass": "P3", "from": "PruneFxP3.tainted", "to": "PruneFxP3.clean"}],
        f"user_with_sib substitutions: {with_sib['substitutions']}",
    )
    no_sib = recs["user_no_sib"]
    require(sorted(no_sib["axioms_before"]) == TRIO and _unchanged(no_sib), "user_no_sib used a module it does not import")
    require(no_sib["passes_applied"] == [], f"user_no_sib passes: {no_sib['passes_applied']}")
    return {"user_with_sib": "reduced_by_P3", "user_no_sib": "unchanged"}


def _expect_rejected(label: str, action, fragment: str) -> str:
    try:
        action()
    except RuntimeError as exc:
        require(fragment in str(exc), f"{label}: rejected for another reason: {exc}")
        return "rejected"
    raise RuntimeError(f"{label}: was not rejected")


def _record(**changes) -> dict:
    rec = {
        "name": "Fx.t",
        "kind": "theorem",
        "has_source_range": True,
        "axioms_before": ["propext"],
        "axioms_after": [],
        "certified": True,
        "reductions": [{"pass": "P4", "from": ["propext"], "to": []}],
        "passes_applied": ["P4"],
        "kernel_rejected": [],
        "discarded": [],
        "statement_axioms": [],
        "statement_is_prop_eq": False,
        "dead_after_dce": [],
        "blame": {},
        "p4_give_up": [],
    }
    rec.update(changes)
    return rec


def _parsed(rec: dict) -> dict:
    return {
        "theorems": [rec],
        "p4_give_up": {},
        "p4_companion_give_up": {},
        "iff_companions": 0,
        "external_visited": 0,
        "external_certified": [],
    }


def check_python_gates(repo_root: Path) -> dict:
    """Every consistency check of the Python post-processing and every input check rejects a
    violating input, for the reason it exists (checked by the message). No Lean process is run."""
    ok = summarize_prune(_parsed(_record()))
    require(ok["certified_reductions_total"] == 1 and ok["became_axiom_free"] == 1, "valid record not accepted")
    chain = [{"pass": "P4", "from": ["propext"], "to": []}]
    cases = {
        "axiom_set_grew": (_record(axioms_after=["Quot.sound", "propext"], certified=False, reductions=[]), "axiom set grew"),
        "certified_flag": (_record(certified=False), "certified flag inconsistent"),
        "chain_broken": (_record(reductions=[{"pass": "P4", "from": ["Quot.sound"], "to": []}]), "reduction chain broken"),
        "chain_not_strict": (
            _record(reductions=[{"pass": "P4", "from": ["propext"], "to": ["propext"]}] + chain),
            "non-strict reduction",
        ),
        "chain_end": (_record(reductions=[]), "does not end at axioms_after"),
    }
    out = {}
    for label, (rec, fragment) in sorted(cases.items()):
        out[label] = _expect_rejected(label, lambda rec=rec: summarize_prune(_parsed(rec)), fragment)
    good = {"certified_reductions_total": 1}
    out["independent_mismatch"] = _expect_rejected(
        "independent_mismatch", lambda: check_independent({"checked": 1, "mismatches": ["x"]}, good, 0), "disagrees"
    )
    out["independent_coverage"] = _expect_rejected(
        "independent_coverage", lambda: check_independent({"checked": 0, "mismatches": []}, good, 0), "covered"
    )
    require(check_independent({"checked": 2, "mismatches": []}, good, 1)["independent_check_covered"] == 2, "coverage")
    lean_dir = repo_root / "lean"
    inputs = {
        "missing_project": (lambda: prune_lean_library(repo_root / "no_such_dir", "VergeCore"), "does not exist"),
        "bad_module": (lambda: prune_lean_library(lean_dir, "Verge Core"), "Invalid Lean module identifier"),
        "bad_prefix": (lambda: prune_lean_library(lean_dir, "VergeCore", ["a b"]), "Invalid Lean module prefix"),
        "unknown_pass": (lambda: prune_lean_library(lean_dir, "VergeCore", passes=["P9"]), "Unknown pass"),
        "bad_timeout": (lambda: prune_lean_library(lean_dir, "VergeCore", timeout_seconds=0), "positive int"),
    }
    for label, (action, fragment) in sorted(inputs.items()):
        out[label] = _expect_rejected(label, action, fragment)
    return out


def test_planted_fixtures(repo_root: Path) -> dict:
    toolchain = (repo_root / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    with tempfile.TemporaryDirectory(prefix="verge_m9v2_fixture_") as td:
        root = Path(td)
        modules = {"PruneFx": FIXTURE_MAIN, "PruneFxInst": FIXTURE_INST}
        modules.update(FIXTURE_P3_MODULES)
        _write_temp_lake_project(root, toolchain, modules)
        main_report = prune_lean_library(root, "PruneFx", build_first=True)
        unsound_report = prune_lean_library(root, "PruneFx", passes=[], _unsound_test_rule=True)
        scope_report = prune_lean_library(root, "PruneFx", passes=["P3"], _disable_p3_scope_for_test=True)
        inst_report = prune_lean_library(root, "PruneFxInst", build_first=True)
        p3_report = prune_lean_library(root, "PruneFxP3", module_prefixes=P3_PREFIXES, build_first=True)
        no_target = _expect_rejected(
            "prefix_matching_no_module",
            lambda: prune_lean_library(root, "PruneFx", module_prefixes=["PruneFxTypo"]),
            "No module of the import closure",
        )
        build_fails = _expect_rejected(
            "build_fails",
            lambda: prune_lean_library(root, "PruneFxMissing", build_first=True),
            "lake build PruneFxMissing failed",
        )
        lean_fails = _expect_rejected(
            "metaprogram_fails",
            lambda: prune_lean_library(root, "PruneFxMissing"),
            "pruning metaprogram failed",
        )
    return {
        "python_gates": check_python_gates(repo_root),
        "build_fails": build_fails,
        "metaprogram_fails": lean_fails,
        "prefix_matching_no_module": no_target,
        "p3_module_control": check_p3_module_fixture(p3_report),
        "main": check_main_fixture(main_report),
        "unsound_rule_control": check_unsound_rule_control(unsound_report),
        "p3_scope_control": check_p3_scope_control(scope_report),
        "classical_instance_control": check_instance_fixture(inst_report),
    }


def main() -> int:
    res = test_planted_fixtures(REPO_ROOT)
    print(json.dumps({"verdict": "PASS", "planted_fixtures": res}, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
