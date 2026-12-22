"""Copositivity adapter run against the live Verge modules.

Controls: omega=3 witness admitted, omega=4 support sweep, clone orbit quotient, rank-2 omega=2 control
(exact maximum 1/2, nothing admitted), a PSD false alarm, and six firewall tampers. Gate 0 runs on a
native pencil, and the live M9 binding runs through the Lean audit. Run with -I -B.
"""
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verge import meta_firewall as FW
from verge import meta_search as MS
from verge.copositivity import (
    CopositivityProblem, W3, W4, has_clique, manifest, matrices, form, ratio_of, twin_classes,
)
from verge.lakatos import build_suite_a
from verge.meta_benchmarks import Pencil, live_context

out = []


def check(label, ok, detail):
    if ok is not True:
        raise RuntimeError("FAILED " + label + " " + str(detail))
    out.append(f"PASS {label}: {detail}")


def search_cases():
    prob = CopositivityProblem(*W3, 3, levels=4)
    r = MS.search(manifest("omega3_n10", MS.COMBINATORIAL_PRODUCT, 20000), prob)
    check("omega3 product search", r.admitted and ratio_of(r) > Fraction(2, 3),
          f"{r.regime_selected} evals={r.evals_used} p={r.payload['steps'][0]['p'] if r.admitted else None} "
          f"ratio={ratio_of(r) if r.admitted else None} > 2/3")

    layer = list(product((0, 1), repeat=14))
    r4 = MS.search(manifest("omega4_n14", MS.FINITE_LAYER, len(layer)), CopositivityProblem(*W4, 4, layer=layer))
    check("omega4 support sweep", r4.admitted and ratio_of(r4) > Fraction(3, 4),
          f"{r4.regime_selected} layer=16384 evals={r4.evals_used} ratio={ratio_of(r4) if r4.admitted else None} > 3/4")

    # Three vertices of the omega = 3 witness are cloned, so the clone swaps are automorphisms of M.
    src = list(range(10)) + [0, 1, 2]
    adjc = [sum(1 << j for j in range(13) if W3[0][src[i]] >> src[j] & 1) for i in range(13)]
    layc = list(product((0, 1), repeat=13))
    probc = CopositivityProblem(adjc, [W3[1][v] for v in src], 3, layer=layc)
    cl = twin_classes(probc)
    check("clone automorphisms", sorted(map(len, cl)) == [1] * 7 + [2] * 3, "three exact transpositions fix M")
    mc = manifest("omega3_clones", MS.FINITE_LAYER, 4096, lambda i: tuple(sum(layc[i][v] for v in c) for c in cl), 3456)
    rc = MS.search(mc, probc)
    check("omega3 orbit quotient", rc.admitted and rc.regime_selected == "GATE1_HARD_ORBIT" and not rc.flags,
          f"{rc.regime_selected} raw=8192 orbits=3456 evals={rc.evals_used} "
          f"ratio={ratio_of(rc) if rc.admitted else None} > 2/3")


def rank2_control():
    c5 = [18, 5, 10, 20, 9]
    lay5 = list(product(range(3), repeat=5))
    fans = [[[1, 0], [1, 1], [0, 1], [-1, 1], [1, -1]], [[4, 0], [3, 1], [2, 2], [1, 3], [0, 4]],
            [[5, 0], [2, 5], [-4, 3], [-4, -3], [2, -5]], [[3, 1], [3, 2], [1, 1], [2, 3], [1, 3]],
            [[1, 0]] * 5, [[7, 1], [5, 5], [1, 7], [6, 3], [3, 6]]]
    best, total = Fraction(0), 0
    for t, X in enumerate(fans):
        q = CopositivityProblem(c5, X, 2, layer=lay5)
        rr = MS.search(manifest(f"rank2_{t}", MS.FINITE_LAYER, len(lay5)), q)
        if rr.admitted or rr.evals_used != len(lay5):
            raise RuntimeError("FAILED rank 2 control")
        total += rr.evals_used
        best = max([best] + [Fraction(form(q.P, p), form(q.K, p)) for p in lay5 if form(q.K, p)])
    check("rank2 omega2 control", best == Fraction(1, 2), f"{total} exact evaluations, max ratio={best}, none admitted")

    _, _, M = matrices([2, 1, 0], [[1, 0]] * 3, 2)
    check("PSD relaxation false alarm", form(M, (1, 1, -1)) < 0 and min(form(M, p) for p in product(range(5), repeat=3)) >= 0
          and M == [[1, -1, 1], [-1, 1, 1], [1, 1, 1]], "M is copositive but not PSD, so a PSD test would misfire")


def tampers():
    prob = CopositivityProblem(*W3, 3, levels=4)
    man = manifest("omega3_n10", MS.COMBINATORIAL_PRODUCT, 20000)
    good = MS.search(man, prob).payload

    def verdict(mutate):
        bad = deepcopy(good)
        mutate(bad["steps"][0])
        return FW.verify_terminal(man, prob, bad).verdict

    check("firewall accepts original", FW.verify_terminal(man, prob, good).verdict == "ADMITTED", "ADMITTED")

    def k4(s):
        s.update(adj=[14, 13, 11, 7], X=[[1, 0, 0]] * 4, p=[1] * 4, num=12, den=16)

    def extra_edge(s):
        for i, j in combinations(range(10), 2):
            if not s["adj"][i] >> j & 1:
                b = list(s["adj"])
                b[i] |= 1 << j
                b[j] |= 1 << i
                if has_clique(b, 4):
                    q = CopositivityProblem(b, s["X"], 3, levels=4)
                    s.update(adj=b, num=form(q.P, s["p"]), den=form(q.K, s["p"]))
                    return

    replay = "REJECTED:EXACT_REPLAY_FAILED"
    cases = (
        ("K4 with ratio 3/4", k4, replay),
        ("added edge creating K4, ratio recomputed", extra_edge, replay),
        ("numerator off by one", lambda s: s.update(num=s["num"] + 1), replay),
        ("negative weight", lambda s: s["p"].__setitem__(0, -1), replay),
        ("float weight", lambda s: s["p"].__setitem__(0, float(1)), "REJECTED:NON_EXACT_PAYLOAD"),
        ("undeclared rule", lambda s: s.update(rule="FLOAT_EIGENVALUES"), "REJECTED:DI1_AXIOM_INFLATION"),
    )
    for name, fn, want in cases:
        got = verdict(fn)
        check("tamper " + name, got == want, got)
    check("tamper count", len(cases) == 6, "6/6 rejected")


def gate0_and_m9():
    """Gate 0 on a native pencil, then the copositivity witness bound to the live Lean audit."""
    name, family = next(iter(build_suite_a()["families"].items()))
    pm = FW.SearchManifest("pencil", MS.MONOTONE_PENCIL, 12, 0, frozenset({"SHARP_SOS"}), "goal")
    r = MS.search(pm, Pencil(family))
    check("live Gate 0 pencil", r.admitted and r.regime_selected == "GATE0_ANALYTIC_PENCIL", f"{name} {r.regime_selected}")
    prob = CopositivityProblem(*W3, 3, levels=4)
    check("copositivity is not routed to Gate 0", MS.select_regime(
        manifest("omega3_n10", MS.COMBINATORIAL_PRODUCT, 20000), prob)[0] == "GATE3_BEES", "GATE3_BEES")

    goal = "VergeCore.ef_delta_k_pos_iff"
    m9 = manifest("omega3_n10", MS.COMBINATORIAL_PRODUCT, 20000, goal=goal, live_m9=True)
    check("live M9 refused without context", not MS.search(m9, prob).admitted, "no Lean context, no admission")
    ctx = live_context()
    r = MS.search(m9, prob, ctx)
    check("live M9 admits the witness", r.admitted and r.m9_report is not None and ratio_of(r) > Fraction(2, 3),
          "lake build, leanchecker --fresh, per-goal DI-1 all passed; M9 binds the firewall goal, not copositivity")


if __name__ == "__main__":
    search_cases()
    rank2_control()
    tampers()
    gate0_and_m9()
    print("\n".join(out))
