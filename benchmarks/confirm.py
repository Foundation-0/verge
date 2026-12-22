"""Run the paired search benchmark. See docs/meta-search.md for scoring and controls."""

from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from itertools import product
import json
from multiprocessing import Pool
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from benchmarks import layers, products
from verge.exact import require
from verge.meta_search import (
    COMBINATORIAL_PRODUCT,
    FINITE_LAYER,
    MONOTONE_PENCIL,
    OracleFeedback,
    OrbitKeySpec,
    SearchManifest,
    search,
)

SEEDS = range(20271222, 20271242)
FINITE = {
    "S1": ("dag4", "dag6", "dag8"),
    "S2": ("ldl",),
    "S3": ("rref",),
    "S4a": ("x_dag4", "x_dag6", "x_ldl", "x_rref"),
    "S4b": ("hub4", "hub6", "hub8"),
}
PRODUCTS = {
    "A": products.SOSRounding,
    "B": products.SyzygyPivot,
    "C": products.SchurQuotient,
    "D": products.ScrambledNull,
    "T(K=1,s=24)": lambda s: products.TrapBlocks(s, 1, 24),
    "T(K=16,s=8)": lambda s: products.TrapBlocks(s, 16, 8),
}
RULES = {"A": {"POLY_IDENTITY", "NONNEG_WEIGHT"}, "B": {"LINEAR_SYZYGY"}, "C": {"SUM_FREE_PARTITION"}, "D": set()}


class Product:
    def __init__(self, raw):
        self.raw, self.q, self.best = raw, raw.q, None
        parts = raw.circuit_components() if isinstance(raw, products.SyzygyPivot) else []
        self.parts = parts if parts and all(len(part) == 4 for part in parts) else []

    def evaluate(self, x):
        d, blame, closed = self.raw.evaluate(x)
        self.best = min(d, self.best) if self.best is not None else d
        separate = isinstance(self.raw, (products.SOSRounding, products.TrapBlocks))
        if self.parts:
            closed = self.raw.closed_mask(x, self.parts)
            blame, separate = tuple(not v for v in closed), True
        return OracleFeedback(d, blame, closed, separate)

    def certificate(self, x):
        return self.raw.certify(x)

    def verify_independent(self, payload):
        return self.raw.verify(payload["steps"])


def combinatorial(suite, seed):
    raw = PRODUCTS[suite](seed)
    problem = Product(raw)
    rng = random.Random(products.seed_int("ref", suite, seed))
    ref = sorted(raw.evaluate(tuple(rng.randrange(q) for q in raw.q))[0] for _ in range(200))[100]
    budget = 4000 if suite in RULES else 6000
    orbit = OrbitKeySpec(raw.canon, True) if suite == "C" else None
    m = SearchManifest(
        suite,
        COMBINATORIAL_PRODUCT,
        budget,
        seed,
        frozenset(RULES.get(suite, {"BLOCK_CERT"})),
        raw.name,
        orbit,
        ordinal_coords=raw.ordinal,
    )
    r = search(m, problem)
    if r.admitted:
        require(raw.verify(r.payload["steps"]), "failed independent product replay")
        return [r.evals_used, 1]
    require(r.evals_used == budget, "unspent product budget")
    return [budget + max(1, budget * min(problem.best, ref) // ref), 0]


class Layer:
    def __init__(self, raw):
        self.raw, self.size = raw, raw.n
        self.base = getattr(raw, "base", raw)
        if isinstance(raw, layers.PencilLayer):
            self.A, self.C, self.alpha0 = raw.A, raw.C, Q(0)
            self.rayleigh = raw.rayleigh

    def evaluate(self, i):
        hit, witness = self.raw.evaluate(i)
        return OracleFeedback(int(not hit), refutation_witness=witness)

    def certificate(self, i):
        _, proof = self.raw.evaluate(i)
        if isinstance(self.base, layers.ProofDagLayer):
            proof = self.base.cand.index(proof)
        return [{"rule": "REPLAY", "index": i, "proof": proof}]

    def verify_independent(self, payload):
        (step,) = payload["steps"]
        i, proof = step["index"], step["proof"]
        if type(i) is not int or not 0 <= i < self.size:
            return False
        j = self.raw.perm[i] if isinstance(self.raw, layers.ScrambledLayer) else i
        if isinstance(self.base, layers.ProofDagLayer):
            return proof == j and self.base.verify(self.base.cand[j])
        expected = tuple(self.base.ray(j)) if isinstance(self.base, layers.PencilLayer) else self.base.cand[j]
        return proof[0] == expected and self.base.verify(proof)


def finite(suite, seed, analytical=True):
    total = solved = 0
    for name in FINITE[suite]:
        group = layers.build(name, seed)
        budget = sum(raw.n for raw in group)
        for k, raw in enumerate(group):
            kind = MONOTONE_PENCIL if analytical and suite == "S2" else FINITE_LAYER
            orbit = OrbitKeySpec(raw.keyid.__getitem__, suite != "S4a", raw.nkeys)
            if suite == "S2" and not analytical:
                # Equal Rayleigh quotients give identical pencils. No ordering by value.
                orbit = OrbitKeySpec(raw.rayleigh, True)
            m = SearchManifest(f"{name}/{k}", kind, budget, seed, frozenset({"REPLAY"}), name, orbit)
            r = search(m, Layer(raw))
            require(r.admitted and r.evals_used <= raw.n, "failed finite replay")
            if kind == MONOTONE_PENCIL:
                require(r.evals_used == 1, "Rayleigh miss")
            total += r.evals_used
            budget -= r.evals_used
        solved += 1
    return [total, solved]


def sign_flip(diffs):
    """Count all signs, including ties, with two half-sums and binary search."""

    def sums(v):
        return [sum(xs) for xs in product(*[(x, -x) for x in v])]

    threshold, mid = abs(sum(diffs)), len(diffs) // 2
    if not threshold:
        return Q(1)
    right = sorted(sums(diffs[mid:]))
    count = sum(
        bisect_right(right, -threshold - x) + len(right) - bisect_left(right, threshold - x)
        for x in sums(diffs[:mid])
    )
    return Q(count, 2 ** len(diffs))


def holm(ps):
    adjusted, high = {}, Q(0)
    for i, key in enumerate(sorted(ps, key=ps.get)):
        high = max(high, min(Q(1), (len(ps) - i) * ps[key]))
        adjusted[key] = high
    return adjusted


def median(rows):
    scores = sorted(r[0] for r in rows)
    return Q(scores[9] + scores[10], 2)


def run(seed):
    row = {s: finite(s, seed) for s in FINITE}
    row["S2-off"] = finite("S2", seed, False)
    row.update({s: combinatorial(s, seed) for s in PRODUCTS})
    return row


def main():
    baseline = json.loads(Path(__file__).with_name("controls.json").read_text())
    with Pool(8) as pool:
        rows = pool.map(run, SEEDS)
    ours = {k: [row[k] for row in rows] for k in rows[0]}
    diffs = {
        (s, a): [x[0] - y[0] for x, y in zip(ours[s], control, strict=True)]
        for s, arms in baseline.items()
        for a, control in arms.items()
    }
    ps = {k: sign_flip(d) for k, d in diffs.items()}
    adj = holm(ps)
    harmful = 0
    for s, sample in ours.items():
        print(s, "solved", sum(x[1] for x in sample), "median score", median(sample))
        for a, ref in baseline.get(s, {}).items():
            k = s, a
            tag = "ns"
            if adj[k] < Q(1, 20):
                tag = "better" if sum(diffs[k]) < 0 else "DESTRUCTIVE_INTERFERENCE"
                harmful += tag == "DESTRUCTIVE_INTERFERENCE"
            print(" ", a, sum(x[1] for x in ref), median(ref), "p", ps[k], "Holm", adj[k], tag)
    print("harmful", harmful, "comparisons", len(ps))
    print(json.dumps(ours, sort_keys=True))
    require(len(ps) == 23 and harmful == 0, "Holm regression")
    require(all(adj[k] >= Q(1, 20) for k in ps if k[0] == "D"), "null signal")
    require(ps["S4a", "verge_aco_full"] < Q(1, 1000) and median(ours["S2-off"]) <= 80, "finite controls")

    def hits(s, arm=None):
        sample = ours[s] if arm is None else baseline[s][arm]
        return sum(x[1] for x in sample)

    for s in ("A", "B"):
        require(hits(s) >= hits(s, "bees_canonical"), s)
    for s in ("B", "T(K=16,s=8)"):
        require(hits(s) > hits(s, "verge_bee_aco_full"), s)
    require(
        hits("T(K=16,s=8)") >= 19 and hits("C") >= max(18, hits("C", "verge_greedy_local")), "product thresholds"
    )


if __name__ == "__main__":
    main()
