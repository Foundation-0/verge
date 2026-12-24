#!/usr/bin/env python3
"""
Negative controls and mutation tests for Suite C.

Checks verge/reverse_math.py (term parser, step checker, footprints, finite structures,
tight control, DI-1 rule, public API) and verify_suite_c in tests/test_verge_independent.py,
which must reject every mutation of the Suite C certificate listed in
verifier_mutations(), including the ten semantic mutations and four generator mutations
used in the 2026-12-11 audit (issue #6). Prints a deterministic JSON summary; exits 1 with
CHECK_FAILED on the first failure.
"""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
from typing import Any

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))

import verge.reverse_math as rm  # noqa: E402


class CheckFailed(RuntimeError):
    """Raised on any failed check (never stripped under python -O)."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CheckFailed(msg)


def raises(exc_types: tuple, fn: Any, *args: Any) -> str:
    try:
        fn(*args)
    except exc_types as exc:
        return str(exc)
    raise CheckFailed(f"{getattr(fn, '__name__', fn)} did not raise on {args!r}")


def load_independent_verifier() -> Any:
    spec = importlib.util.spec_from_file_location("suite_c_indep", REPO / "tests" / "test_verge_independent.py")
    require(spec is not None and spec.loader is not None, "cannot load tests/test_verge_independent.py")
    module = importlib.util.module_from_spec(spec)  # type: ignore[arg-type]
    spec.loader.exec_module(module)  # type: ignore[union-attr]
    return module


class Lcg:
    """Deterministic pseudo-random integers (64-bit LCG), independent of the random module."""

    def __init__(self, seed: int) -> None:
        self.state = seed

    def below(self, n: int) -> int:
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.state >> 33) % n


def random_term(rng: Lcg, depth: int) -> tuple:
    k = rng.below(7) if depth > 0 else rng.below(4)
    if k == 0:
        return rm.ZERO
    if k == 1:
        return rm.ONE
    if k in (2, 3):
        return rm.var("xyz"[rng.below(3)])
    if k == 4:
        return rm.neg(random_term(rng, depth - 1))
    op = rm.add if k == 5 else rm.mul
    return op(random_term(rng, depth - 1), random_term(rng, depth - 1))


def positions(t: tuple, here: tuple = ()) -> list[tuple]:
    out = [here]
    if t[0] in ("add", "mul", "neg"):
        for i in range(1, len(t)):
            out.extend(positions(t[i], here + (i,)))
    return out


def random_instance_pair(rng: Lcg, label: str) -> tuple[tuple, tuple]:
    """(lhs, rhs) where rhs is lhs with one instance of label replaced at a random position."""
    left, right = rm.AXIOM_SCHEMAS[label].split("=")
    left_t, right_t = rm.parse_expr(left), rm.parse_expr(right)
    if rng.below(2):
        left_t, right_t = right_t, left_t
    sigma = {name: random_term(rng, 2) for name in ("a", "b", "c")}
    host = random_term(rng, 3)
    p = positions(host)[rng.below(len(positions(host)))]
    lhs = rm._put(host, p, rm._subst(left_t, sigma))
    rhs = rm._put(host, p, rm._subst(right_t, sigma))
    return lhs, rhs


def full_term(name: str, goal_lhs: str, goal_rhs: str, steps: list[tuple[str, str, str]]) -> dict:
    return {"name": name, "goal_lhs": goal_lhs, "goal_rhs": goal_rhs, "steps": [{"lhs": a, "rhs": b, "axiom": c} for a, b, c in steps]}


_SHIPPED: dict[str, tuple[dict, list[str]]] = {}


def shipped() -> dict[str, tuple[dict, list[str]]]:
    """The shipped proof terms (built once; callers must not modify them)."""
    if not _SHIPPED:
        _SHIPPED.update({t["name"]: (t, amb) for t, amb in rm.shipped_proof_terms()})
    return _SHIPPED


# --------------------------------------------------------------------------------------
# 1. Term language
# --------------------------------------------------------------------------------------


def test_parser() -> dict:
    p = rm.parse_expr
    x, y, z = rm.var("x"), rm.var("y"), rm.var("z")
    require(p("-y*x") == rm.mul(rm.neg(y), x), "unary minus must bind tighter than *")
    require(p("x + y + z") == rm.add(rm.add(x, y), z), "+ must group to the left")
    require(p("x*y*z") == rm.mul(rm.mul(x, y), z), "* must group to the left")
    require(p("x + y*z") == rm.add(x, rm.mul(y, z)), "* must bind tighter than +")
    require(p("--x") == rm.neg(rm.neg(x)), "double unary minus")
    spaced = [p("x+y*z"), p("  x +  y * z "), p("x\t+\ny*z\r")]
    require(spaced[0] == spaced[1] == spaced[2], "whitespace must not matter")
    bad = ["", "   ", "((((", "banana)", "2", "10", "x - y", "x^2", "x y", "x +", "*x", "(x", "x)", "0 1", "x + \u00e9", "x;y", "x\u00a0+ y"]
    for text in bad:
        raises((rm.ExprError,), p, text)
    for junk in (None, 7, ["x"], b"x"):
        raises((rm.ExprError,), p, junk)
    raises((rm.ExprError,), p, "(" * (rm.MAX_NESTING + 1) + "x" + ")" * (rm.MAX_NESTING + 1))
    raises((rm.ExprError,), p, "-" * (rm.MAX_NESTING + 1) + "x")
    require(p("(" * rm.MAX_NESTING + "x" + ")" * rm.MAX_NESTING) == x, "nesting up to the limit is accepted")
    raises((rm.ExprError,), p, " + ".join(["x"] * (rm.MAX_DEPTH + 1)))
    require(rm.term_depth(p(" + ".join(["x"] * rm.MAX_DEPTH))) == rm.MAX_DEPTH, "a chain of height MAX_DEPTH is accepted")
    raises((rm.ExprError,), rm.parse_equation, "x = y = z")
    raises((rm.ExprError,), rm.parse_equation, "x + y")
    require(rm.parse_equation("0 = 1") == (rm.ZERO, rm.ONE), "0 = 1 is an equation of the language (it is not provable)")
    pn = rm.parse_notation
    require(pn("2*x") == rm.mul(rm.add(rm.ONE, rm.ONE), x), "numeral 2 is 1 + 1")
    require(pn("x^2") == rm.mul(x, x), "x^2 is x*x")
    require(pn("x - y - z") == rm.add(rm.add(x, rm.neg(y)), rm.neg(z)), "binary minus")
    require(pn("3") == rm.add(rm.add(rm.ONE, rm.ONE), rm.ONE), "numeral 3 grouped to the left")
    rng = Lcg(20261219)
    round_trips = 0
    for _ in range(3000):
        t = random_term(rng, 5)
        require(p(rm.format_expr(t)) == t, f"round trip failed for {rm.format_expr(t)}")
        round_trips += 1
    for term, _amb in shipped().values():
        for st in term["steps"][:200]:
            require(rm.format_expr(p(st["lhs"])) == st["lhs"], "shipped strings are printed in canonical form")
    return {"rejected_non_expressions": len(bad) + 4 + 3, "random_round_trips": round_trips}


# --------------------------------------------------------------------------------------
# 2. Step checker (decision items 1 and 2) and public API (item 6)
# --------------------------------------------------------------------------------------


def audit_generator_mutations(term: dict) -> dict[str, dict]:
    """The four generator mutations G1-G4 of the audit, applied to a full-string proof term."""
    out = {}
    g1 = copy.deepcopy(term)
    g1["goal_rhs"] = "0"
    g1["steps"][-1]["rhs"] = "0"
    out["G1_goal_made_false"] = g1
    g2 = copy.deepcopy(term)
    for i in range(len(g2["steps"]) - 1):
        g2["steps"][i]["rhs"] = f"garbage{i}"
        g2["steps"][i + 1]["lhs"] = f"garbage{i}"
    out["G2_intermediates_garbage"] = g2
    g3 = copy.deepcopy(term)
    labels = [st["axiom"] for st in g3["steps"]]
    for st, label in zip(g3["steps"], labels[1:] + labels[:1]):
        st["axiom"] = label
    out["G3_labels_rotated"] = g3
    g4 = copy.deepcopy(term)
    n = len(g4["steps"])
    for i, st in enumerate(g4["steps"]):
        st["lhs"] = g4["goal_lhs"] if i == 0 else f"h{i - 1}"
        st["rhs"] = g4["goal_rhs"] if i == n - 1 else f"h{i}"
    out["G4_opaque_hops"] = g4
    return out


def test_checker(tvi: Any) -> dict:
    check = rm.check_proof_term
    terms = shipped()
    expected_footprints = {
        "P1_SquareBinomial": ["ADD_ASSOC", "DISTRIB", "MUL_COMM"],
        "P2_DiffSquares": ["ADD_ASSOC", "ADD_INV", "ADD_ZERO", "DISTRIB", "MUL_COMM"],
        "P3_SchurIdentity": ["ADD_ASSOC", "ADD_COMM", "ADD_INV", "ADD_ZERO", "DISTRIB", "MUL_COMM", "MUL_ONE"],
        "P4_TightControl_Null": ["ADD_COMM", "ADD_ZERO"],
    }
    for name, (term, amb) in terms.items():
        require(check(amb, term) == (True, "OK"), f"{name} must be accepted")
        require(rm.extract_footprint(amb, term)["footprint"] == expected_footprints[name], f"{name}: footprint changed")
    rejected = 0

    def reject(amb: Any, term: Any, what: str, reason: str | None = None) -> None:
        nonlocal rejected
        ok, why = check(amb, term)
        require(not ok, f"{what} was accepted")
        require(reason is None or why == reason, f"{what}: reason {why!r}, expected {reason!r}")
        rejected += 1

    one = lambda lhs, rhs, label: full_term("t", lhs, rhs, [(lhs, rhs, label)])  # noqa: E731
    # Audit F-revmath-1 / F-revmath-5 / F-claims-12 attacks.
    for label in rm.ALL_AXIOMS:
        reject(rm.ALL_AXIOMS, one("0", "1", label), f"0 = 1 by {label}", f"STEP_0_NOT_ONE_INSTANCE_OF:{label}")
        reject(rm.ALL_AXIOMS, one("x", "y", label), f"x = y by {label}")
    reject([], one("0", "1", "REFL"), "0 = 1 by REFL", "REFL_SIDES_DIFFER_AT_0")
    reject(["MUL_ONE"], one("((((", "banana", "MUL_ONE"), "'((((' = 'banana'")
    for name, (term, amb) in terms.items():
        for label in rm.ALL_AXIOMS:
            reject(rm.ALL_AXIOMS, one(term["goal_lhs"], term["goal_rhs"], label), f"{name} as one step by {label}")
        for label in rm.ALL_AXIOMS:
            relabelled = copy.deepcopy(term)
            for st in relabelled["steps"]:
                st["axiom"] = label
            reject(rm.ALL_AXIOMS, relabelled, f"{name} with every label {label}")
        for mut_name, mutated in audit_generator_mutations(term).items():
            reject(rm.ALL_AXIOMS, mutated, f"{name} {mut_name}")
        if len(term["steps"]) < 100:
            for i in range(len(term["steps"]) - 1):
                merged = copy.deepcopy(term)
                a, b = merged["steps"][i], merged["steps"][i + 1]
                merged["steps"][i:i + 2] = [{"lhs": a["lhs"], "rhs": b["rhs"], "axiom": a["axiom"]}]
                if a["lhs"] != b["rhs"]:
                    reject(rm.ALL_AXIOMS, merged, f"{name} steps {i} and {i + 1} merged")
    # Ambient lists, labels, chain.
    p4, p4_amb = terms["P4_TightControl_Null"]
    reject(["REFL", "ADD_COMM", "ADD_ZERO"], p4, "REFL in ambient", "REFL_IN_AMBIENT")
    reject(["ADD_COMM", "ADD_ZERO", "ADD_COMM"], p4, "duplicate ambient", "DUPLICATE_AMBIENT_LABEL:ADD_COMM")
    reject(["ADD_COMM", "ADD_ZERO", "CLASSICAL_CHOICE"], p4, "unknown ambient label", "UNKNOWN_AMBIENT_LABEL:'CLASSICAL_CHOICE'")
    reject("ADD_COMM", p4, "ambient given as a string", "AMBIENT_NOT_A_LIST:str")
    reject(None, p4, "ambient None", "AMBIENT_NOT_A_LIST:NoneType")
    reject(["ADD_COMM"], p4, "P4 without ADD_ZERO", "MISSING_AXIOM:ADD_ZERO")
    mis = copy.deepcopy(p4)
    mis["steps"][0]["axiom"] = "ADD_COMM"
    reject(["ADD_COMM"], mis, "P4 step 1 mislabelled ADD_COMM (audit M-e)", "STEP_0_NOT_ONE_INSTANCE_OF:ADD_COMM")
    unk = copy.deepcopy(p4)
    unk["steps"][0]["axiom"] = "MUL_INV"
    reject(rm.ALL_AXIOMS, unk, "unknown step label", "UNKNOWN_LABEL_AT_0:'MUL_INV'")
    brk = copy.deepcopy(p4)
    brk["steps"][1]["lhs"] = "b + a"
    reject(p4_amb, brk, "chain break", "CHAIN_BREAK_AT_1")
    st0 = copy.deepcopy(p4)
    st0["goal_lhs"] = "a + b"
    reject(p4_amb, st0, "start mismatch", "START_MISMATCH")
    end = copy.deepcopy(p4)
    end["goal_rhs"] = "a + b"
    reject(p4_amb, end, "end mismatch", "END_MISMATCH")
    # Malformed input never raises.
    junk_terms: list[Any] = [None, [], {}, {"goal_lhs": "x", "goal_rhs": "x"}, {"goal_lhs": "x", "goal_rhs": "x", "steps": None},
                             {"goal_lhs": "x", "goal_rhs": "x", "steps": [7]}, {"goal_lhs": "x", "goal_rhs": "x", "steps": [{"lhs": "x"}]},
                             {"goal_lhs": 1, "goal_rhs": "x", "steps": [{"lhs": "x", "rhs": "x", "axiom": "REFL"}]},
                             {"goal_lhs": "x", "goal_rhs": "x", "steps": [{"lhs": 1, "rhs": "x", "axiom": "REFL"}]},
                             {"goal_lhs": "x", "goal_rhs": "x", "steps": [{"lhs": "x", "rhs": "x", "axiom": ["REFL"]}]}]
    deep = " + ".join(["x"] * 3000)
    junk_terms.append({"goal_lhs": deep, "goal_rhs": deep, "steps": [{"lhs": deep, "rhs": deep, "axiom": "ADD_COMM"}]})
    for junk in junk_terms:
        reject(rm.ALL_AXIOMS, junk, f"malformed term {junk!r}")
    # Accepted variants: spacing, REFL, reversed proof, no name.
    p1, p1_amb = terms["P1_SquareBinomial"]
    squeezed = copy.deepcopy(p1)
    for st in squeezed["steps"]:
        st["lhs"] = st["lhs"].replace(" ", "")
        st["rhs"] = "\n  " + st["rhs"].replace(" + ", "   +\t")
    squeezed["goal_lhs"] = squeezed["goal_lhs"].replace(" ", "")
    require(check(p1_amb, squeezed) == (True, "OK"), "respaced P1 must be accepted")
    refl = copy.deepcopy(p1)
    refl["steps"].insert(2, {"lhs": refl["steps"][2]["lhs"], "rhs": refl["steps"][2]["lhs"], "axiom": "REFL"})
    require(check(p1_amb, refl) == (True, "OK"), "a REFL step with equal sides is accepted")
    require(rm.extract_footprint(p1_amb, refl)["footprint"] == expected_footprints["P1_SquareBinomial"], "REFL is not in the footprint")
    rev = {"goal_lhs": p1["goal_rhs"], "goal_rhs": p1["goal_lhs"], "steps": [{"lhs": s["rhs"], "rhs": s["lhs"], "axiom": s["axiom"]} for s in reversed(p1["steps"])]}
    require(check(p1_amb, rev) == (True, "OK"), "the reversed P1 proof must be accepted")
    require(rm.extract_footprint(p1_amb, rev)["name"] == "<unnamed>", "a term without a name is accepted")
    require(rm.check_proof_term(set(p1_amb), p1) == (True, "OK"), "a set of labels is accepted as ambient")
    raises((ValueError,), rm.extract_footprint, rm.ALL_AXIOMS, one("0", "1", "ADD_COMM"))
    raises((ValueError,), rm.extract_minimal_footprint, rm.ALL_AXIOMS, one("0", "1", "ADD_COMM"))
    # Random single rewrites: accepted by the package checker; the independent checker agrees
    # on every pair, valid or not.
    rng = Lcg(6)
    accepted = agree = 0
    for k in range(1500):
        label = rm.ALL_AXIOMS[k % len(rm.ALL_AXIOMS)]
        lhs, rhs = random_instance_pair(rng, label)
        require(rm.is_single_rewrite(lhs, rhs, label), f"random instance of {label} rejected")
        accepted += 1
        lhs2, rhs2 = random_instance_pair(rng, rm.ALL_AXIOMS[rng.below(len(rm.ALL_AXIOMS))])
        cases = [(lhs, rhs, label), (lhs, rhs, rm.ALL_AXIOMS[rng.below(8)]), (lhs, rhs2, label), (lhs2, rhs, label)]
        for a, b, lab in cases:
            mine = rm.is_single_rewrite(a, b, lab)
            path = rm._rewrite_path(a, b, lab)
            va = tvi.suite_c_parse(rm.format_expr(a))
            vb = tvi.suite_c_parse(rm.format_expr(b))
            path_list = list(path)
            theirs = tvi.suite_c_set(va, path_list, tvi.suite_c_get(vb, path_list)) == vb and tvi.suite_c_instance(
                lab, tvi.suite_c_get(va, path_list), tvi.suite_c_get(vb, path_list)
            )
            require(mine == theirs, f"package and independent checker disagree on {rm.format_expr(a)} -> {rm.format_expr(b)} by {lab}")
            agree += 1
    return {"shipped_accepted": len(terms), "invalid_terms_rejected": rejected, "random_instances_accepted": accepted, "differential_cases_agreeing": agree}


# --------------------------------------------------------------------------------------
# 3. Footprints, necessity and independence (decision item 3)
# --------------------------------------------------------------------------------------


def test_footprints(cert: dict) -> dict:
    reports = {r["name"]: r for r in cert["proof_terms"]}
    models = cert["models"]
    require("CLASSICAL_CHOICE" not in rm.AXIOM_SCHEMAS and "MUL_INV" not in rm.AXIOM_SCHEMAS, "non-equational labels are gone")
    for r in reports.values():
        require("countermodel_for_pruned" not in r and "drop_one_reasons" not in r, "old unchecked fields are gone")
        goal = rm.parse_equation(r["statement"])
        for e in r["necessity"]:
            if e["status"] == "SHOWN":
                m = models[e["model"]]
                require(all(rm.axiom_holds(m, f) for f in r["footprint"] if f != e["axiom"]), "necessity structure: other labels hold")
                require(rm._fails_at(m, goal, e["goal_fails_at"]), "necessity structure: goal fails")
        for e in r["independence"]:
            m = models[e["model"]]
            require(all(rm.axiom_holds(m, f) for f in r["footprint"]), "independence structure: footprint holds")
            require(not rm.axiom_holds(m, e["axiom"]), "independence structure: pruned label fails")
    # The structure of the issue (Z/7, x*y := 2xy): MUL_ONE fails there and so does the P3 goal,
    # and MUL_ONE is now in P3's footprint.
    z7 = dict(rm._named_structures()[0][2])
    require(not rm.axiom_holds(z7, "MUL_ONE"), "Z7_mul_2xy: MUL_ONE must fail")
    require(all(rm.axiom_holds(z7, a) for a in rm.ALL_AXIOMS if a != "MUL_ONE"), "Z7_mul_2xy: the other labels hold")
    p3_goal = rm.parse_equation(reports["P3_SchurIdentity"]["statement"])
    require(rm.first_failure(z7, p3_goal) is not None, "P3 goal fails in Z7_mul_2xy")
    require("MUL_ONE" in reports["P3_SchurIdentity"]["footprint"], "P3 cites MUL_ONE")
    # A detour that cites a label the goal does not need: the label is in the footprint, and
    # the necessity search does not show it necessary (the old drop-one test called it sharp).
    search = rm.ModelSearch()
    detour = rm._p4()
    first = detour["steps"][0]
    detour["steps"][0:0] = [
        {"lhs": first["lhs"], "rhs": f"({first['lhs']})*1", "axiom": "MUL_ONE"},
        {"lhs": f"({first['lhs']})*1", "rhs": first["lhs"], "axiom": "MUL_ONE"},
    ]
    ev = rm.footprint_evidence(detour, rm.ALL_AXIOMS, search, {})
    status = {e["axiom"]: e["status"] for e in ev["necessity"]}
    require(status == {"ADD_COMM": "SHOWN", "ADD_ZERO": "SHOWN", "MUL_ONE": "NOT_SHOWN"}, f"detour statuses {status}")
    require(search.find(["ADD_COMM"], rm._SCHEMA_TERMS["ADD_COMM"]) is None, "no structure can make a label both hold and fail")
    # Random label chains (the audit's drop-one fuzz): none is accepted any more.
    rng = Lcg(1)
    accepted = 0
    for _ in range(2000):
        k = 1 + rng.below(6)
        names = [f"e{i}" for i in range(k + 1)]
        steps = [{"lhs": names[i], "rhs": names[i + 1], "axiom": rm.ALL_AXIOMS[rng.below(8)]} for i in range(k)]
        accepted += rm.check_proof_term(rm.ALL_AXIOMS, {"goal_lhs": names[0], "goal_rhs": names[-1], "steps": steps})[0]
    require(accepted == 0, f"{accepted} random label chains accepted")
    s = cert["summary"]
    return {
        "retained_shown_necessary": f"{s['retained_shown_necessary']}/{s['retained_axioms']}",
        "pruned_shown_independent": f"{s['pruned_shown_independent']}/{s['pruned_axioms']}",
        "detour_label_necessity": status["MUL_ONE"],
        "random_label_chains_accepted": accepted,
    }


# --------------------------------------------------------------------------------------
# 4. Tight control (decision item 4)
# --------------------------------------------------------------------------------------


def test_tight_control(cert: dict) -> dict:
    tc = cert["tight_control"]
    require(tc["pruned_axioms"] == [] and tc["ambient_shown_necessary"] == 2, "P4: nothing pruned, both labels necessary")
    require(tc["planted_variant"]["pruned_axioms"] == [rm.TIGHT_CONTROL_PLANTED_AXIOM], "planted variant prunes the planted label")
    search = rm.ModelSearch()
    planted_ok = 0
    for label in rm.ALL_AXIOMS:
        if label in rm.TIGHT_CONTROL_AMBIENT:
            continue
        ev = rm.footprint_evidence(rm._p4(), rm.TIGHT_CONTROL_AMBIENT + [label], search, {})
        require(ev["pruned_axioms"] == [label], f"planted {label}: pruned {ev['pruned_axioms']}")
        planted_ok += 1
    # With a checker that accepts every step, a one-step proof citing only ADD_COMM would be
    # "accepted" and ADD_ZERO pruned; the soundness cross-check against the necessity
    # structure for ADD_ZERO rejects it.
    bad = full_term("P4_by_ADD_COMM_only", "a + (b + 0)", "b + a", [("a + (b + 0)", "b + a", "ADD_COMM")])
    saved = rm.is_single_rewrite
    try:
        rm.is_single_rewrite = lambda lhs, rhs, label: True  # type: ignore[assignment]
        fp = rm.extract_footprint(["ADD_COMM", "ADD_ZERO"], bad)
        require(fp["pruned_axioms"] == ["ADD_ZERO"], "broken checker prunes ADD_ZERO")
        msg = raises((RuntimeError,), rm.soundness_cross_check, [(bad["name"], bad, fp["footprint"])], cert["models"])
    finally:
        rm.is_single_rewrite = saved  # type: ignore[assignment]
    require("goal fails" in msg, f"unexpected cross-check message {msg}")
    require(not rm.check_proof_term(["ADD_COMM", "ADD_ZERO"], bad)[0], "the real checker rejects it")
    return {"planted_variants_pruning_exactly_the_planted_label": planted_ok, "broken_checker_caught_by_cross_check": True}


# --------------------------------------------------------------------------------------
# 5. DI-1 (decision item 5)
# --------------------------------------------------------------------------------------


def test_di1(cert: dict) -> dict:
    cases = {c["case"]: c for c in cert["di1_axiom_inflation_guard"]["cases"]}
    require(cases["planted_inflation"]["verdict"] == "REJECTED_AXIOM_INFLATION", "planted inflation rejected")
    require(cases["planted_inflation"]["inflated_axioms"] == ["ADD_COMM"], "inflated label")
    require(cases["same_proof_not_smaller"]["verdict"] == "REJECTED_NOT_SMALLER", "equal size without inflation")
    require(cases["clean_compression"]["verdict"] == "ADMITTED", "clean compression admitted")
    for c in cases.values():
        require(c["delta_k"] == c["base_size"] - c["candidate_size"], "delta_k = base - candidate")
    labels = ["ADD_COMM", "ADD_ZERO"]
    subsets = [[], ["ADD_COMM"], ["ADD_ZERO"], ["ADD_COMM", "ADD_ZERO"]]
    table = 0
    for bs in range(4):
        for cs in range(4):
            for bf in subsets:
                for cf in subsets:
                    r = rm.di1_decide(bs, cs, bf, cf)
                    lean = cs < bs and all(a in bf for a in cf)  # VergeCore.DI1Admitted bs cs bf cf
                    require(r["admitted"] == lean and (r["verdict"] == "ADMITTED") == lean, f"DI-1 rule differs from DI1Admitted at {bs},{cs},{bf},{cf}")
                    require(r["delta_k"] == bs - cs and r["inflated_axioms"] == [a for a in labels if a in cf and a not in bf], "DI-1 fields")
                    table += 1
    for args in ((-1, 0, [], []), (True, 0, [], []), ("3", 0, [], []), (3, 0, ["REFL"], []), (3, 0, [], ["MUL_INV"]), (3, 0, ["ADD_COMM", "ADD_COMM"], [])):
        raises((ValueError,), rm.di1_decide, *args)
    p1 = rm._p1()
    raises((ValueError,), rm.di1_compare, rm.ALL_AXIOMS, p1, rm._p4())
    raises((ValueError,), rm.di1_compare, rm.ALL_AXIOMS, full_term("bad", "0", "1", [("0", "1", "ADD_COMM")]), p1)
    return {"rule_table_cases_matching_DI1Admitted": table, "verdicts": sorted({c["verdict"] for c in cases.values()})}


# --------------------------------------------------------------------------------------
# 6. verify_suite_c must reject mutated certificates (decision item 8)
# --------------------------------------------------------------------------------------


def resummarise(cert: dict) -> None:
    """Recompute the summary the way the generator does, so that a mutation is caught by a
    semantic check and not by the summary comparison."""
    try:
        reports = cert["proof_terms"]
        cert["summary"] = {
            "proof_terms": len(reports),
            "proof_steps_checked": sum(r["step_count"] for r in reports),
            "retained_axioms": sum(len(r["footprint"]) for r in reports),
            "retained_shown_necessary": sum(1 for r in reports for e in r["necessity"] if e["status"] == "SHOWN"),
            "retained_necessity_not_shown": sum(1 for r in reports for e in r["necessity"] if e["status"] == "NOT_SHOWN"),
            "pruned_axioms": sum(len(r["pruned_axioms"]) for r in reports),
            "pruned_shown_independent": sum(1 for r in reports for e in r["independence"] if e["status"] == "SHOWN"),
            "pruned_independence_not_shown": sum(1 for r in reports for e in r["independence"] if e["status"] == "NOT_SHOWN"),
            "negative_controls_rejected": len(cert["negative_controls"]),
        }
    except (KeyError, TypeError):
        pass


def term_named(cert: dict, prefix: str) -> dict:
    return [r for r in cert["proof_terms"] if r["name"].startswith(prefix)][0]


def set_footprint(report: dict, footprint: list[str], ambient: list[str] | None = None) -> None:
    """Rewrite a report's footprint with consistent bookkeeping (as the audit's setfp did)."""
    if ambient is not None:
        report["ambient_axioms"] = list(ambient)
    old_nec = {e["axiom"]: e for e in report["necessity"]}
    old_ind = {e["axiom"]: e for e in report["independence"]}
    report["footprint"] = sorted(footprint)
    report["pruned_axioms"] = [a for a in report["ambient_axioms"] if a not in footprint]
    report["pruned_count"] = len(report["pruned_axioms"])
    report["necessity"] = [old_nec.get(a, {"axiom": a, "status": "NOT_SHOWN"}) for a in report["footprint"]]
    report["independence"] = [old_ind.get(a, {"axiom": a, "status": "NOT_SHOWN"}) for a in report["pruned_axioms"]]


def compact(term: dict) -> list[dict]:
    return rm.compact_steps(term)


def verifier_mutations(cert: dict) -> list[tuple[str, Any]]:
    p1 = rm._p1()
    p4 = rm._p4()

    def g_steps(prefix: str, gname: str):
        def mutate(c: dict) -> None:
            term = copy.deepcopy(shipped()[[n for n in shipped() if n.startswith(prefix)][0]][0])
            mutated = audit_generator_mutations(term)[gname]
            r = term_named(c, prefix)
            r["goal_rhs"] = mutated["goal_rhs"]
            steps = []
            for st in mutated["steps"]:
                try:
                    steps.extend(rm.compact_steps({"steps": [st]}))
                except rm.ExprError:
                    steps.append({"axiom": st["axiom"], "at": "", "old": st["lhs"], "new": st["rhs"]})
            r["steps"] = steps
        return mutate

    def swap_fp(c: dict) -> None:
        a, b = term_named(c, "P1"), term_named(c, "P2")
        fa, fb = list(a["footprint"]), list(b["footprint"])
        set_footprint(a, fb)
        set_footprint(b, fa)

    def p4_single_comm_step(c: dict) -> None:
        r = term_named(c, "P4")
        r["steps"] = [{"axiom": "ADD_COMM", "at": "", "old": "a + (b + 0)", "new": "b + a"}]
        r["step_count"] = 1
        set_footprint(r, ["ADD_COMM"])
        c["tight_control"]["pruned_axioms"] = ["ADD_ZERO"]

    def flip_table(c: dict) -> None:
        mid = term_named(c, "P2")["necessity"][0].get("model") or term_named(c, "P1")["necessity"][0]["model"]
        m = c["models"][mid]
        m["add"][0][0] = (m["add"][0][0] + 1) % m["size"]

    def wrong_assignment(c: dict) -> None:
        e = term_named(c, "P1")["necessity"][0]
        e["goal_fails_at"] = {k: 0 for k in e["goal_fails_at"]}
        for v in range(c["models"][e["model"]]["size"]):
            env = {k: v for k in e["goal_fails_at"]}
            if not rm._fails_at(c["models"][e["model"]], rm.parse_equation(term_named(c, "P1")["statement"]), env):
                e["goal_fails_at"] = env
                return

    def not_shown_to_shown(c: dict) -> None:
        for r in c["proof_terms"]:
            for e in r["necessity"]:
                if e["status"] == "NOT_SHOWN":
                    e["status"] = "SHOWN"
                    e["model"] = sorted(c["models"])[0]
                    e["goal_fails_at"] = {}
                    return

    def wrong_model_for_independence(c: dict) -> None:
        e = term_named(c, "P1")["independence"][0]
        e["model"] = term_named(c, "P1")["necessity"][0]["model"]

    def negative_control_made_valid(c: dict) -> None:
        nc = c["negative_controls"][2]
        nc["goal_lhs"], nc["goal_rhs"] = p1["goal_lhs"], p1["goal_rhs"]
        nc["steps"] = compact(p1)

    def planted_already_ambient(c: dict) -> None:
        pv = c["tight_control"]["planted_variant"]
        pv["planted_axiom"] = "ADD_COMM"
        pv["ambient_axioms"] = ["ADD_ZERO", "ADD_COMM", "ADD_COMM"]

    def planted_used_by_proof(c: dict) -> None:
        r = term_named(c, "P4")
        r["steps"] = compact(
            full_term("x", "a + (b + 0)", "b + a", [("a + (b + 0)", "a + b", "ADD_ZERO"), ("a + b", "b + a", "ADD_COMM"), ("b + a", "b + a", "MUL_COMM")])
        )

    def di1_candidate_is_base(c: dict) -> None:
        case = c["di1_axiom_inflation_guard"]["cases"][0]
        case["candidate"] = copy.deepcopy(case["base"])

    def di1_expected_flipped(c: dict) -> None:
        c["di1_axiom_inflation_guard"]["cases"][1]["expected_verdict"] = "ADMITTED"
        c["di1_axiom_inflation_guard"]["cases"][1]["verdict"] = "ADMITTED"
        c["di1_axiom_inflation_guard"]["cases"][1]["admitted"] = True

    def di1_sizes_inconsistent(c: dict) -> None:
        case = c["di1_axiom_inflation_guard"]["cases"][0]
        case["base_size"], case["candidate_size"] = 1, 999

    def schema_weakened(c: dict) -> None:
        c["axiom_schemas"]["ADD_COMM"] = "a = b"

    def p3_goal_old_reading(c: dict) -> None:
        r = term_named(c, "P3")
        r["statement"] = r["statement"].replace("(1 + 1 + 1)*(z*z)", "(1 + 1)*(z*z)")

    def fifth_term(c: dict) -> None:
        c["proof_terms"].append(dict(term_named(c, "P1"), name="P5"))

    def cross_count(c: dict) -> None:
        c["soundness_cross_check"]["pairs_checked"] += 1

    def summary_inflated(c: dict) -> None:
        c["summary"]["retained_shown_necessary"] += 1

    ten = [
        ("S1 every statement := '1 = 2'", lambda c: [r.__setitem__("statement", "1 = 2") for r in c["proof_terms"]]),
        ("S2 every independence structure deleted", lambda c: [r.__setitem__("independence", []) for r in c["proof_terms"]]),
        ("S3 a necessity structure that does not falsify the goal", wrong_assignment),
        ("S4 P1 footprint := [] (everything pruned)", lambda c: set_footprint(term_named(c, "P1"), [])),
        ("S5 P3 footprint := {CLASSICAL_CHOICE, MUL_INV}", lambda c: set_footprint(term_named(c, "P3"), ["CLASSICAL_CHOICE", "MUL_INV"])),
        ("S6 P2 footprint := every label (nothing pruned)", lambda c: set_footprint(term_named(c, "P2"), list(rm.ALL_AXIOMS))),
        ("S7 P4 ambient = footprint = []", lambda c: set_footprint(term_named(c, "P4"), [], ambient=[])),
        ("S8 DI-1 delta_k := -5 in every case", lambda c: [x.__setitem__("delta_k", -5) for x in c["di1_axiom_inflation_guard"]["cases"]]),
        ("S9 DI-1 delta_k deleted in every case", lambda c: [x.pop("delta_k") for x in c["di1_axiom_inflation_guard"]["cases"]]),
        ("S10 footprints of P1 and P2 swapped", swap_fp),
    ]
    generator = [(f"{g} on P{k}", g_steps(f"P{k}", g)) for g in ("G1_goal_made_false", "G2_intermediates_garbage", "G3_labels_rotated", "G4_opaque_hops") for k in (1, 2, 4)]
    further = [
        ("P4 proved by one step citing only ADD_COMM, ADD_ZERO pruned", p4_single_comm_step),
        ("a table entry of a cited structure changed", flip_table),
        ("a NOT_SHOWN necessity entry marked SHOWN", not_shown_to_shown),
        ("an independence entry cites a structure where the footprint fails", wrong_model_for_independence),
        ("a negative control replaced by a valid proof", negative_control_made_valid),
        ("planted label already in the ambient list", planted_already_ambient),
        ("P4 proof also cites the planted label", planted_used_by_proof),
        ("DI-1 candidate replaced by the base proof", di1_candidate_is_base),
        ("DI-1 planted inflation marked ADMITTED", di1_expected_flipped),
        ("DI-1 sizes inconsistent with the proofs", di1_sizes_inconsistent),
        ("ADD_COMM schema weakened to a = b", schema_weakened),
        ("P3 statement changed (3*z^2 -> 2*z^2)", p3_goal_old_reading),
        ("a fifth proof term", fifth_term),
        ("soundness cross-check count changed", cross_count),
        ("summary count changed", summary_inflated),
    ]
    _ = p4
    return [(f"audit {n}", f) for n, f in ten] + [(f"audit {n}", f) for n, f in generator] + further


def test_verifier_mutations(tvi: Any, cert: dict) -> dict:
    frozen = json.dumps(cert)
    base = tvi.verify_suite_c(json.loads(frozen))
    killed: list[str] = []
    for name, mutate in verifier_mutations(cert):
        c = json.loads(frozen)
        mutate(c)
        if not name.startswith("summary"):
            resummarise(c)
        try:
            tvi.verify_suite_c(c)
        except tvi.VerificationError as exc:
            msg = str(exc)
            require(name.startswith("summary") or "summary differs" not in msg, f"{name}: caught only by the summary comparison: {msg}")
            killed.append(name)
            continue
        raise CheckFailed(f"verify_suite_c accepted the mutation: {name}")
    return {"baseline": base, "mutations_rejected": len(killed), "mutations": killed}


def test_determinism(cert_json: str) -> dict:
    """The printed hash lets the three interpreter modes in CI be compared with cmp."""
    return {"suite_c_certificate_sha256": hashlib.sha256(cert_json.encode("utf-8")).hexdigest(), "certificate_bytes": len(cert_json)}


def main() -> int:
    tvi = load_independent_verifier()
    cert_obj = rm.build_suite_c()
    cert_json = json.dumps(cert_obj, sort_keys=True)
    cert = json.loads(cert_json)
    summary = {
        "parser": test_parser(),
        "checker": test_checker(tvi),
        "footprints": test_footprints(cert),
        "tight_control": test_tight_control(cert),
        "di1": test_di1(cert),
        "verifier_mutations": test_verifier_mutations(tvi, cert),
        "determinism": test_determinism(cert_json),
        "verdict": "PASS",
    }
    print(json.dumps(summary, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailed as exc:
        print(f"CHECK_FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
