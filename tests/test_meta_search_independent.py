"""Adversarial controls with independent arithmetic and exhaustive finite references."""

from copy import deepcopy
from dataclasses import replace
from fractions import Fraction as Q
from inspect import signature
from itertools import product
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from benchmarks import products
from benchmarks.confirm import Product, sign_flip, holm
from verge.lakatos import build_suite_a
from verge.meta_benchmarks import Pencil, RecipeBank
from verge.meta_search import (
    FINITE_LAYER,
    MONOTONE_PENCIL,
    COMBINATORIAL_PRODUCT,
    OracleFeedback,
    OrbitKeySpec,
    PortRoutingSpec,
    SearchManifest,
    search,
    verify_terminal,
    select_regime,
    triangle_signature,
    BlamedPartialRestartBees,
    _Evaluator,
)
from verge.reverse_math import check_di1_per_goal

counts = {"checks": 0, "tamper_rejected": 0}


def check(ok, message):
    if not ok:
        raise RuntimeError(message)
    counts["checks"] += 1


def manifest(rules, kind=FINITE_LAYER, budget=100):
    return SearchManifest("test", kind, budget, 3, frozenset(rules), "goal")


def attack(m, p, steps, change):
    original = {"goal": m.goal_name, "steps": steps}
    check(verify_terminal(m, p, original).admitted, "invalid positive control")
    trial = deepcopy(original)
    change(trial["steps"])
    check(not verify_terminal(m, p, trial).admitted, f"tamper admitted: {trial}")
    counts["tamper_rejected"] += 1


def pencils():
    m = manifest(["SHARP_SOS"], MONOTONE_PENCIL)
    for name, f in build_suite_a()["families"].items():
        p = Pencil(f)
        r = search(m, p)
        check(r.admitted and r.evals_used == 2, name)
        check(not search(replace(m, budget=1), p).admitted, "budget")
        steps = r.payload["steps"]
        (step,) = steps
        a, ray = step["alpha"], step["ray"]
        check(a == Q(f["expected_alpha_star"]), name)
        for i, j in product(range(f["dim"]), repeat=2):
            check(sum(d * v[i] * v[j] for d, v in step["terms"]) == a * Q(f["A"][i][j]) + Q(f["C"][i][j]), "SOS")
        forms = [
            sum(ray[i] * ray[j] * Q(v) for i, row in enumerate(f[key]) for j, v in enumerate(row))
            for key in ("A", "C")
        ]
        check(forms[0] > 0 and a * forms[0] + forms[1] == 0, "sharpness")
        d, v = step["terms"][0]
        for bad in (float(d), float("nan"), True, str(d), -d, d + Q(1, 10**12)):
            attack(m, p, steps, lambda s: s[0]["terms"].__setitem__(0, (bad, v)))
        attack(m, p, steps, lambda s: s[0].update(ray=[0] * len(ray)))
        attack(m, p, steps, lambda s: s.__setitem__(0, p.steps_at(a + 1, ray)[0]))
        for rule in ("Classical.choice", "sorryAx"):
            attack(m, p, steps, lambda s: s[0].update(rule=rule))
        check(not verify_terminal(replace(m, require_live_m9=True), p, r.payload).admitted, "missing live context")
        step["terms"].clear()
        check(bool(r.payload["steps"][0]["terms"]), "receipt alias")


def products_and_recipes():
    a = products.SOSRounding(2)
    steps = a.certify(a.planted)
    m = manifest(["NONNEG_WEIGHT", "POLY_IDENTITY"])

    def split(s):
        w, f = s[0]["weights"], s[1]["forms"]
        w[0] /= 2
        w.append(w[0])
        f.append(f[0])

    attack(m, Product(a), steps, split)
    b = products.SyzygyPivot(0)
    steps = b.certify(b.planted)
    m = manifest(["LINEAR_SYZYGY"])
    for change in (
        lambda s: s.pop(),
        lambda s: s.append(s[0]),
        lambda s: s[0]["v"].__setitem__(0, s[0]["v"][0] + 1),
        lambda s: s[1].update(v=[2 * v for v in s[0]["v"]]),
        lambda s: s[0].update(v=[1] * 4 + [0] * (b.n - 4)),
    ):
        attack(m, Product(b), steps, change)
    c = products.SchurQuotient(0, N=4, q=2)
    steps = c.certify((0, 1, 1, 0))
    m = manifest(["SUM_FREE_PARTITION"])
    attack(m, Product(c), steps, lambda s: s[0]["classes"][0].pop())

    def move(s):
        a, b = s[0]["classes"]
        b.append(a.pop())

    attack(m, Product(c), steps, move)
    bank = RecipeBank()
    m = manifest(bank.names)
    r = search(m, bank)
    check(r.admitted and bank.compression() == 1512, "EF")
    for change in (
        lambda s: s.pop(),
        lambda s: s.clear(),
        lambda s: s[0].update(rule="invalid"),
        lambda s: s[1].update(variant=1),
        lambda s: s[2].update(rule="Classical.choice"),
    ):
        attack(m, bank, r.payload["steps"], change)
    for i in range(bank.size):
        hit = verify_terminal(m, bank, {"goal": "goal", "steps": bank.certificate(i)})
        check(hit.admitted == (bank.choices[i] == (0, 0, 0, 0)), "branch")
    for g in ("g1", "g2"):
        base = {"g1": [], "g2": ["choice"]} if g == "g1" else {"g1": ["choice"], "g2": []}
        v = check_di1_per_goal(base, dict(base, **{g: ["choice"]}))
        check(v["union_only_admitted"] and not v["admitted"], "borrowed axiom")
        counts["tamper_rejected"] += 1


class Layer:
    def __init__(self, n, liar=False, goal=None):
        self.size, self.liar, self.goal = n, liar, goal
        self.calls = []

    def evaluate(self, i):
        self.calls.append(i)
        return OracleFeedback(int(i != self.goal and not (self.liar and i % 3 == 0)))

    def certificate(self, i):
        return [{"rule": "INDEX", "i": i}]

    def verify_independent(self, payload):
        return payload["steps"] == [{"rule": "INDEX", "i": self.goal}]


def finite():
    m = manifest(["INDEX"], budget=12)
    check(
        tuple(signature(verify_terminal).parameters) == ("manifest", "problem", "payload", "live_m9_ctx"),
        "gate signature",
    )
    for key in product(range(3), repeat=6):
        p = Layer(6)
        r = search(replace(m, orbit_spec=OrbitKeySpec(key.__getitem__, False)), p)
        check(
            sorted(p.calls) == list(range(6)) and r.evals_used == 6 and r.verdict == "INCONCLUSIVE",
            "unsound coverage",
        )
    key = OrbitKeySpec(lambda i: i % 2, False)
    p = Layer(12)
    search(replace(m, orbit_spec=key), p)
    r = search(replace(m, orbit_spec=key), Layer(12, goal=p.calls[-1]))
    check(r.admitted and "UNSOUND_KEY_DETECTED" in r.flags and r.evals_used == 12, "stage 2")
    check(search(replace(m, orbit_spec=replace(key, certified_sound=True)), Layer(12)).evals_used == 2, "hard")
    check(search(replace(m, orbit_spec=replace(key, key_cost_ratio_ok=False)), Layer(12)).evals_used == 12, "raw")
    ports = PortRoutingSpec(tuple(i // 2 for i in range(12)), 1, 2, True)
    soft = replace(m, budget=8, orbit_spec=OrbitKeySpec(lambda i: i // 2, False), port_spec=ports)
    for ps in (
        None,
        replace(ports, hub_is_adversarial=False),
        replace(ports, max_port_mult=1),
        replace(ports, port_ids=tuple(i % 6 for i in range(12))),
        replace(ports, max_keys_per_port=2),
    ):
        check(select_regime(replace(soft, port_spec=ps), Layer(12))[0] == "GATE2_SOFT_ORBIT", "port override")
    check(select_regime(soft, Layer(12))[0].endswith("LEVERAGE"), "positive port")
    for i in range(40):
        p = Layer(12, True)
        r = search(replace(soft, seed=i), p)
        check(
            not r.admitted and r.blocked == sum(j % 3 == 0 for j in p.calls) and len(set(p.calls)) == 8,
            "false zero",
        )
        counts["tamper_rejected"] += r.blocked


class Coupled:
    q = (2, 2, 2)

    def evaluate(self, x):
        return OracleFeedback(int(x != (1, 1, 1)), (False, True, True), (True, False, False), False)

    def certificate(self, x):
        return [{"rule": "BITS", "x": x}]

    def verify_independent(self, payload):
        return payload["steps"][0]["x"] == (1, 1, 1)


def restart():
    m = manifest(["BITS"], COMBINATORIAL_PRODUCT, 200)
    bees = BlamedPartialRestartBees(_Evaluator(m, Coupled(), None), random.Random(7))
    site = bees.probe((0, 0, 0))
    for _ in range(25):
        fresh = bees.scout(site)
        check(fresh.x[0] == 0 and not bees.pinned and fresh.ngh == bees.ngh0 and not fresh.stag, "coupled closure")
    check(search(m, Coupled()).admitted, "coupled escape")
    for seed in range(10):
        p = Coupled()
        p.evaluate = lambda x: OracleFeedback(0)
        p.certificate = lambda x: [{"rule": "BITS", "x": (0, 0, 0)}]
        ev = _Evaluator(replace(m, budget=20), p, None)
        engine = BlamedPartialRestartBees(ev, random.Random(seed))
        engine.archive.update(product(range(2), repeat=3))
        engine.pinned[0] = 0
        from verge.meta_search import _Stop

        try:
            engine.run()
        except _Stop:
            pass
        check(ev.receipt is None and ev.blocked == 20, "poisoned search")
        counts["tamper_rejected"] += ev.blocked


def main():
    pencils()
    products_and_recipes()
    finite()
    restart()
    for ds in product(range(-2, 3), repeat=4):
        expected = sum(
            abs(sum(d * s for d, s in zip(ds, signs))) >= abs(sum(ds)) for signs in product((-1, 1), repeat=4)
        )
        check(sign_flip(ds) == Q(expected, 16), "paired signs")
    check(holm({"a": Q(1, 100), "b": Q(1, 80)}) == {"a": Q(1, 50), "b": Q(1, 50)}, "Holm")
    check(
        triangle_signature(((0, 0), (1, 0), (0, 1))) == triangle_signature(((1, 1), (1, 4), (-2, 1))), "geometry"
    )
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
