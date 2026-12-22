"""Regime-gated exact-oracle search with a single terminal certificate gate.

Gate 0 solves monotone pencils (Rayleigh-first, then multi-mode Lakatos). Gate 1 sweeps
finite layers raw, with hard orbit exclusion (certified key) or two-stage orbit-first plus
an unvisited raw fallback (uncertified key, K <= B/2). Gate 2 handles uncertified keys with
K > B/2 by soft orbit repulsion; port leverage joins only when four predicates are measured
true. Gate 3 runs blamed partial-restart Bees on product spaces. Gate 4, `verify_terminal`,
is the only exit for certificates and never sees search state. Integers and Fractions only.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction
from math import isqrt, lcm
import random
from typing import Any, Hashable

from verge.exact import require
from verge.lakatos import exact_psd_or_refute_all, run_lakatos_loop
from verge.meta_firewall import (
    GateReceipt,
    OracleFeedback,
    OrbitKeySpec,
    PortRoutingSpec,
    SearchManifest,
    derive_seed,
    manifest_sha256,
    verify_terminal,
)

MONOTONE_PENCIL = "MONOTONE_PENCIL"
FINITE_LAYER = "FINITE_LAYER"
COMBINATORIAL_PRODUCT = "COMBINATORIAL_PRODUCT"
SITES, ELITE, SCOUTS, NEP, NSP = 3, 1, 6, 8, 4
ALPHA = Fraction(4, 5)  # neighbourhood shrink factor
STLIM, NEUTRAL_CAP, MIX_DEN = 10, 5, 10


# ---------------------------------------------------------------- budgeted oracle


class _Stop(Exception):
    pass


class _Evaluator:
    """Charges one unit per oracle call (repeats included); zero defects go to the gate."""

    def __init__(self, manifest: SearchManifest, problem: Any, ctx: dict | None) -> None:
        self.m, self.p, self.ctx = manifest, problem, ctx
        self.used, self.blocked, self.receipt, self.admitted_x = 0, 0, None, None
        self.flags: list[str] = []
        self.refuted_keys: set = set()

    def __call__(self, x: Any) -> OracleFeedback:
        if self.used >= self.m.budget:
            raise _Stop
        self.used += 1
        fb = self.p.evaluate(x)
        require(
            type(fb) is OracleFeedback and type(fb.defect) is int and fb.defect >= 0,
            "oracle must return OracleFeedback with a nonnegative int defect",
        )
        if fb.defect == 0:
            self.submit(self.p.certificate(x), 0, x)
            # Discard all purported closure evidence after failed replay.
            return OracleFeedback(1 << 256, refutation_witness=None)
        return fb

    def submit(self, steps: Any, cost: int, x: Any = None) -> None:
        if self.used + cost > self.m.budget:
            self.used = self.m.budget
            raise _Stop
        self.used += cost
        r = verify_terminal(self.m, self.p, {"goal": self.m.goal_name, "steps": steps}, self.ctx)
        if r.admitted:
            self.receipt, self.admitted_x = r, x
            raise _Stop
        self.blocked += 1


# ---------------------------------------------------------------- Gate 0: monotone pencils


def _gate0(ev: _Evaluator, p: Any) -> None:
    """`p` provides A, C, alpha0, size, rayleigh(i), sharp_ray(alpha), steps_at(alpha, ray)."""
    alpha = p.alpha0
    scored = [(r, i) for i in range(p.size) for r in [p.rayleigh(i)] if r is not None]
    if scored:
        r, i = max(scored, key=lambda t: (t[0], -t[1]))  # Rayleigh-first
        ev(i)
        alpha = max(alpha, r)
    remaining = ev.m.budget - ev.used
    if not remaining:
        return
    res = run_lakatos_loop(p.A, p.C, alpha, "multimode_rref", max_steps=min(12, remaining))
    if not res["converged"]:
        ev.used += len(res["trace"])
        return
    star = Fraction(res["alpha_star"])
    ray = p.sharp_ray(star)
    ev.submit(None if ray is None else p.steps_at(star, ray), res["tightening_steps"] + 1)


# ---------------------------------------------------------------- Gates 1 and 2: finite layers


def leverage_predicates(m: SearchManifest, keys: list[Hashable]) -> dict:
    """Gate 2 opt-in: all four predicates are measured from the layer, never trusted."""
    ps, n = m.port_spec, len(keys)
    ratio = max(2, isqrt(n))
    if (
        ps is None
        or len(ps.port_ids) != n
        or n == 0
        or type(ps.max_keys_per_port) is not int
        or type(ps.max_port_mult) is not int
        or any(type(i) is not int for i in ps.port_ids)
    ):
        return {"port_spec": False, "active": False}
    kp: dict[int, set] = {}
    for port, k in zip(ps.port_ids, keys):
        kp.setdefault(port, set()).add(k)
    mult = Counter(ps.port_ids)
    mk, mm = max(len(s) for s in kp.values()), max(mult.values())
    pred = {
        "port_spec": True,
        "unquotiented": bool(m.orbit_spec and not m.orbit_spec.certified_sound and len(set(keys)) > m.budget // 2),
        "max_keys_per_port_is_1": mk == 1 == ps.max_keys_per_port,
        "max_port_mult_le_ratio": mm == ps.max_port_mult and mm <= ratio,
        "hub_is_adversarial": ps.hub_is_adversarial is True,
    }
    pred["active"] = all(pred.values())
    return pred


def _gate1(ev: _Evaluator, p: Any, rng: random.Random, regime: str, keys: list) -> None:
    if regime == "GATE1_RAW_SWEEP" and p.size > 4 * ev.m.budget:
        for i in rng.sample(range(p.size), ev.m.budget):
            ev(i)
        return
    order = list(range(p.size))
    rng.shuffle(order)
    seen, visited = set(), set()
    for i in order:  # stage 1: one representative per key
        k = keys[i] if keys else i
        if k not in seen:
            seen.add(k)
            visited.add(i)
            if ev(i).defect > 0:
                ev.refuted_keys.add(k)
    if regime != "GATE1_TWO_STAGE" or len(visited) == len(order):
        return
    ev.flags.append("STAGE2_FIRED")
    for i in order:  # stage 2: unvisited raw, no replacement
        if i not in visited:
            ev(i)


def _gate2(ev: _Evaluator, m: SearchManifest, p: Any, rng: random.Random, keys: list, lev: bool) -> None:
    n = p.size
    ratio = max(2, isqrt(n))
    rep = {k: 1 for k in keys}
    left = set(range(n))
    while left:
        # Purity means g_e is constant within each port. Thus g_e^2 / sum(g)
        # is exactly g_e / multiplicity. Clear denominators before sampling.
        mult = Counter(m.port_spec.port_ids[i] for i in left) if lev else {}
        den = {i: rep[keys[i]] * (mult[m.port_spec.port_ids[i]] if lev else 1) for i in left}
        scale = lcm(*set(den.values()))
        r = rng.randrange(sum(scale // d for d in den.values()))
        for i in sorted(left):
            r -= scale // den[i]
            if r < 0:
                break
        left.discard(i)
        if ev(i).defect > 0:
            rep[keys[i]] = ratio  # negative-only update on an exact refutation


# ---------------------------------------------------------------- Gate 3: blamed partial-restart Bees


@dataclass
class _Site:
    x: tuple
    fb: OracleFeedback
    ngh: Fraction
    tried: set
    stag: int = 0
    neutral: int = 0
    dead: bool = False


class BlamedPartialRestartBees:
    """Keep exact closed coordinates. Never accumulate scores for unverified moves."""

    def __init__(self, ev: _Evaluator, rng: random.Random):
        self.ev, self.m, self.rng = ev, ev.m, rng
        self.q = tuple(ev.p.q)
        self.n = len(self.q)
        require(self.n and all(type(v) is int and v >= 1 for v in self.q), "invalid product")
        self.ngh0 = Fraction(max(2, self.n // 4))
        spec = self.m.orbit_spec
        self.canon = spec.key_fn if spec and spec.certified_sound and spec.key_cost_ratio_ok else tuple
        self.archive = set()
        self.pinned = {}

    def probe(self, x):
        x = tuple(self.pinned.get(i, v) for i, v in enumerate(x))
        fb = self.ev(x)
        blame, closed = fb.blame or (True,) * self.n, fb.closed or (False,) * self.n
        require(
            len(blame) == len(closed) == self.n
            and type(fb.separable_cert) is bool
            and all(type(b) is bool for b in (*blame, *closed)),
            "invalid feedback masks",
        )
        if fb.separable_cert:
            for i, c in enumerate(closed):
                if c:
                    self.pinned.setdefault(i, x[i])
        return _Site(x, replace(fb, blame=blame, closed=closed), self.ngh0, set())

    def scout(self, keep=None):
        fixed = dict(self.pinned)
        if keep:
            for i, c in enumerate(keep.fb.closed):
                if c:
                    fixed.setdefault(i, keep.x[i])
        for _ in range(20):
            x = tuple(fixed[i] if i in fixed else self.rng.randrange(v) for i, v in enumerate(self.q))
            if self.canon(x) not in self.archive:
                break
        if not fixed:
            candidate = self.canon(x)
            if (
                type(candidate) is tuple
                and len(candidate) == self.n
                and all(type(v) is int and 0 <= v < q for v, q in zip(candidate, self.q))
            ):
                x = candidate
        return self.probe(x)

    def options(self, site, i, exhaustive=False):
        c, q = site.x[i], self.q[i]
        w = q
        if self.m.ordinal_coords and not exhaustive:
            w = max(1, int(q * site.ngh / (2 * self.ngh0)))
        return [v for v in range(max(0, c - w), min(q, c + w + 1)) if v != c]

    def forage(self, site):
        free = [i for i, q in enumerate(self.q) if i not in self.pinned and q > 1]
        pos = [i for i in free if site.fb.blame[i]]
        if not pos or self.rng.randrange(MIX_DEN) == 0:
            pos = [i for i in free if not site.fb.closed[i]] or free
        y = list(site.x)
        small = not any(site.fb.closed) and len(pos) <= 2 * self.m.avg_constraint_arity
        r = 1 if small or site.ngh == 1 else min(len(pos), self.rng.randint(1, int(site.ngh)))
        if r == 1:
            left = [
                (i, v)
                for i in pos
                for v in self.options(site, i, small or site.ngh == 1)
                if (i, v) not in site.tried
            ]
            if left:
                i, v = self.rng.choice(left)
                site.tried.add((i, v))
                y[i] = v
                return self.probe(y)
            # Exhaustion of a narrow ordinal window alone does not prove local optimality.
            site.dead = all(
                (i, v) in site.tried for i in free if site.fb.blame[i] for v in self.options(site, i, True)
            )
            r = min(2, len(free))
            if len(pos) < r:
                pos = free
        for i in self.rng.sample(pos, r):
            y[i] = self.rng.choice(self.options(site, i))
        return self.probe(y)

    def recruit(self, site, count):
        # Re-evaluate stale sites after a closure elsewhere. A new block starts at full radius.
        if any(site.x[i] != v for i, v in self.pinned.items()):
            site = self.probe(site.x)
        best = None
        for _ in range(count):
            before = len(self.pinned)
            other = self.forage(site)
            if len(self.pinned) > before:
                return self.probe(site.x)
            if best is None or other.fb.defect < best.fb.defect:
                best = other
            # Move immediately on a strict quotient descent, then rebuild its neighbourhood.
            if site.dead or (self.canon is not tuple and best.fb.defect < site.fb.defect):
                break
        grew = any(a and not b for a, b in zip(best.fb.closed, site.fb.closed))
        if best.fb.defect < site.fb.defect:
            best.ngh = self.ngh0 if grew else site.ngh
            return best
        site.stag += 1
        site.ngh = max(Fraction(1), ALPHA * site.ngh)
        if not site.dead and best.fb.defect == site.fb.defect and site.neutral < NEUTRAL_CAP:
            best.neutral, best.stag = site.neutral + 1, site.stag
            best.ngh = self.ngh0 if grew else site.ngh
            return best
        return site

    def run(self):
        sites = [self.scout() for _ in range(SITES)]
        while True:
            sites.sort(key=lambda s: s.fb.defect)
            sites = [self.recruit(s, NEP if rank < ELITE else NSP) for rank, s in enumerate(sites)]
            scouts = sorted((self.scout() for _ in range(SCOUTS - SITES)), key=lambda s: s.fb.defect)
            for i, site in enumerate(sites):
                if site.stag >= STLIM or site.dead:
                    self.archive.add(self.canon(site.x))
                    sites[i] = self.scout(site) if any(site.fb.closed) or self.pinned else scouts.pop(0)
            worst = max(range(SITES), key=lambda i: sites[i].fb.defect)
            if scouts and scouts[0].fb.defect < sites[worst].fb.defect:
                sites[worst] = scouts[0]


# ---------------------------------------------------------------- dispatcher


def select_regime(m: SearchManifest, p: Any) -> tuple[str, dict]:
    """Strict priority order; returns the regime and the measured predicates."""
    require(type(m.budget) is int and m.budget >= 0, "budget must be a nonnegative int")
    require(
        type(m.seed) is int
        and type(m.avg_constraint_arity) is int
        and m.avg_constraint_arity > 0
        and type(m.ordinal_coords) is bool
        and type(m.require_live_m9) is bool,
        "invalid manifest",
    )
    kind = m.domain_kind
    if kind == MONOTONE_PENCIL:
        if exact_psd_or_refute_all(p.A)[0] == "CERTIFIED":
            return "GATE0_ANALYTIC_PENCIL", {"A_psd": True}
        if p.size == 0:
            return "NO_APPLICABLE_GATE", {"A_psd": False}
        kind = FINITE_LAYER
    if m.orbit_spec:
        require(
            type(m.orbit_spec.certified_sound) is bool and type(m.orbit_spec.key_cost_ratio_ok) is bool,
            "invalid key flags",
        )
    if kind == COMBINATORIAL_PRODUCT:
        return "GATE3_BEES", {}
    require(kind == FINITE_LAYER, f"unknown domain_kind {m.domain_kind!r}")
    if p.size > 4 * m.budget:
        if hasattr(p, "q"):
            return "GATE3_BEES", {}
        return "GATE1_RAW_SWEEP", {"lazy": True}
    spec = m.orbit_spec
    if spec is None or not spec.key_cost_ratio_ok:
        return "GATE1_RAW_SWEEP", {"orbit_spec": spec is not None}
    keys = [spec.key_fn(i) for i in range(p.size)]
    K, n, B = len(set(keys)), p.size, m.budget
    pred = {"keys": keys, "K": K, "n": n, "B": B, "K_matches_estimate": spec.estimated_quotient_size in (None, K)}
    if spec.certified_sound:
        return "GATE1_HARD_ORBIT", pred
    if K <= B // 2:
        return "GATE1_TWO_STAGE", pred
    pred["leverage"] = leverage_predicates(m, keys)
    return ("GATE2_SOFT_ORBIT_LEVERAGE" if pred["leverage"]["active"] else "GATE2_SOFT_ORBIT"), pred


class RegimeDispatcher:
    select = staticmethod(select_regime)


def search(manifest: SearchManifest, problem: Any, live_m9_ctx: dict | None = None) -> GateReceipt:
    regime, pred = RegimeDispatcher.select(manifest, problem)
    rng = random.Random(derive_seed("verge-meta-search", manifest.problem_id, manifest.seed))
    ev = _Evaluator(manifest, problem, live_m9_ctx)
    try:
        if not manifest.budget:
            raise _Stop
        if regime == "GATE0_ANALYTIC_PENCIL":
            _gate0(ev, problem)
        elif regime.startswith("GATE1"):
            _gate1(ev, problem, rng, regime, pred.get("keys", []))
        elif regime.startswith("GATE2"):
            _gate2(ev, manifest, problem, rng, pred["keys"], regime.endswith("LEVERAGE"))
        elif regime == "GATE3_BEES":
            BlamedPartialRestartBees(ev, rng).run()
    except _Stop:
        pass
    flags = list(ev.flags)
    if not pred.get("K_matches_estimate", True):
        flags.append("QUOTIENT_ESTIMATE_MISMATCH")
    r = ev.receipt
    if r is None:
        r = GateReceipt(False, "INCONCLUSIVE", "", manifest_sha256(manifest), "NOT_REACHED")
    elif "STAGE2_FIRED" in flags and pred["keys"][ev.admitted_x] in ev.refuted_keys:
        flags.append("UNSOUND_KEY_DETECTED")
    return replace(r, evals_used=ev.used, regime_selected=regime, flags=tuple(flags), blocked=ev.blocked)


def triangle_signature(points):
    """Opt-in geometry prefilter. Normalised squared sides and Cayley-Menger area.

    Rotation, translation and uniform scaling preserve this signature. A match
    alone cannot certify equivalence or authorise hard exclusion.
    """
    require(len(points) == 3 and len(set(map(len, points))) == 1, "expected three matching dimensions")
    require(all(type(x) in (int, Fraction) for p in points for x in p), "non-rational point")
    a, b, c = sorted(sum((u - v) ** 2 for u, v in zip(points[i - 1], points[i])) for i in range(3))
    scale = a + b + c
    require(scale > 0, "coincident triple")
    area16 = 2 * (a * b + b * c + c * a) - a * a - b * b - c * c
    return tuple(Fraction(x, scale) for x in (a, b, c)) + (Fraction(area16, scale**2),)
