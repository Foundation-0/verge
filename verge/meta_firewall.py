"""Exact payload encoding and independent terminal admission for search proposals."""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
from copy import deepcopy
from typing import Any, Callable, Hashable

from verge.exact import frac_str, require
from verge.reverse_math import check_di1_per_goal


@dataclass(frozen=True)
class OrbitKeySpec:
    key_fn: Callable[[Any], Hashable]
    certified_sound: bool
    estimated_quotient_size: int | None = None
    key_cost_ratio_ok: bool = True


@dataclass(frozen=True)
class OracleFeedback:
    defect: int
    blame: tuple[bool, ...] = ()
    closed: tuple[bool, ...] = ()
    separable_cert: bool = False
    refutation_witness: Any = None


@dataclass(frozen=True)
class PortRoutingSpec:
    port_ids: tuple[int, ...]
    max_keys_per_port: int
    max_port_mult: int
    hub_is_adversarial: bool = False


@dataclass(frozen=True)
class SearchManifest:
    problem_id: str
    domain_kind: str
    budget: int
    seed: int
    allowed_axioms: frozenset[str]
    goal_name: str
    orbit_spec: OrbitKeySpec | None = None
    port_spec: PortRoutingSpec | None = None
    ordinal_coords: bool = False
    avg_constraint_arity: int = 3
    require_live_m9: bool = False


@dataclass(frozen=True)
class GateReceipt:
    admitted: bool
    verdict: str
    payload_sha256: str
    manifest_sha256: str
    di1_verdict: str
    _m9: Any = field(default=None, repr=False)
    evals_used: int = 0
    regime_selected: str = ""
    flags: tuple[str, ...] = ()
    blocked: int = 0
    _payload: Any = field(default=None, repr=False)

    @property
    def payload(self):
        return deepcopy(self._payload)

    @property
    def m9_report(self):
        return deepcopy(self._m9)


def derive_seed(*parts: Any) -> int:
    return int.from_bytes(hashlib.sha256("|".join(map(str, parts)).encode()).digest()[:8], "big")


def _canon_json(obj: Any) -> Any:
    if isinstance(obj, (list, tuple)):
        return [_canon_json(v) for v in obj]
    if isinstance(obj, dict):
        return {str(k): _canon_json(v) for k, v in obj.items()}
    return {"q": frac_str(obj)} if type(obj) is Fraction else obj


def sha256_of(obj: Any) -> str:
    text = json.dumps(_canon_json(obj), sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def manifest_sha256(m: SearchManifest) -> str:
    o, p = m.orbit_spec, m.port_spec
    return sha256_of(
        {
            "problem_id": m.problem_id,
            "domain_kind": m.domain_kind,
            "budget": m.budget,
            "seed": m.seed,
            "allowed_axioms": sorted(m.allowed_axioms),
            "goal_name": m.goal_name,
            "ordinal_coords": int(m.ordinal_coords),
            "avg_constraint_arity": m.avg_constraint_arity,
            "require_live_m9": int(m.require_live_m9),
            "orbit_spec": None
            if o is None
            else [
                getattr(o.key_fn, "__qualname__", "key"),
                int(o.certified_sound),
                o.estimated_quotient_size,
                int(o.key_cost_ratio_ok),
            ],
            "port_spec": None
            if p is None
            else [list(p.port_ids), p.max_keys_per_port, p.max_port_mult, int(p.hub_is_adversarial)],
        }
    )


def exact_payload(obj: Any, *, labels=True) -> bool:
    """True iff every scalar is an int (not bool), a Fraction or a str."""
    t = type(obj)
    if t in (list, tuple):
        return all(exact_payload(v, labels=labels) for v in obj)
    if t is dict:
        return all(type(k) is str and exact_payload(v, labels=labels) for k, v in obj.items())
    return t in (int, Fraction) or (labels and t is str)


# ---------------------------------------------------------------- Gate 4: terminal firewall


def verify_terminal(
    manifest: SearchManifest, problem: Any, payload: Any, live_m9_ctx: dict | None = None
) -> GateReceipt:
    """The only path that admits a certificate. No search state can be passed in."""
    m_sha, p_sha = manifest_sha256(manifest), ""

    def out(verdict: str, di1: str = "NOT_REACHED", m9: Any = None) -> GateReceipt:
        ok = verdict == "ADMITTED"
        return GateReceipt(ok, verdict, p_sha, m_sha, di1, m9, _payload=deepcopy(payload) if ok else None)

    try:
        if type(manifest.require_live_m9) is not bool or not exact_payload(payload):
            return out("REJECTED:NON_EXACT_PAYLOAD")
        p_sha = sha256_of(payload)
    except (ValueError, RecursionError):
        return out("REJECTED:NON_EXACT_PAYLOAD")
    if type(payload) is not dict or set(payload) != {"goal", "steps"} or payload["goal"] != manifest.goal_name:
        return out("REJECTED:MALFORMED_PAYLOAD")
    steps = payload["steps"]
    if (
        type(steps) is not list
        or not steps
        or not all(type(s) is dict and type(s.get("rule")) is str for s in steps)
    ):
        return out("REJECTED:MALFORMED_STEPS")
    if any(not exact_payload(v, labels=False) for s in steps for k, v in s.items() if k != "rule"):
        return out("REJECTED:NON_EXACT_DATA")
    footprint = sorted({s["rule"] for s in steps})  # derived from the steps, never declared
    di1 = check_di1_per_goal(
        {manifest.goal_name: sorted(manifest.allowed_axioms)}, {manifest.goal_name: footprint}
    )
    if not di1["admitted"]:
        return out("REJECTED:DI1_AXIOM_INFLATION", di1["verdict"])
    try:
        replay_ok = problem.verify_independent(deepcopy(payload)) is True
    except (ArithmeticError, LookupError, RuntimeError, TypeError, ValueError):
        replay_ok = False
    if not replay_ok:
        return out("REJECTED:EXACT_REPLAY_FAILED", di1["verdict"])
    m9 = None
    if manifest.require_live_m9:
        from verge.lean_axiom_auditor import live_m9_goal_gate

        try:
            m9 = live_m9_goal_gate(manifest.goal_name, live_m9_ctx)
        except (RuntimeError, OSError, LookupError, ValueError, TypeError):
            return out("REJECTED:LIVE_M9", di1["verdict"])
    return out("ADMITTED" if m9 is None or m9["admitted"] else "REJECTED:LIVE_M9", di1["verdict"], m9)
