"""Exact, order-independent evidence checks for the offline pencil study (#38)."""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from fractions import Fraction as Q
from hashlib import sha256

from verge.lakatos import verify_sos_exact
from verge.stability import Pencil, certify, rational


def encode(record: dict) -> str:
    return json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False)


def digest(record: dict) -> str:
    return sha256(encode(record).encode()).hexdigest()


@dataclass(frozen=True)
class Bracket:
    lo: Q
    hi: Q

    def __post_init__(self):
        object.__setattr__(self, "lo", rational(self.lo))
        object.__setattr__(self, "hi", rational(self.hi))
        if self.lo > self.hi:
            raise RuntimeError("conflicting certificates or problem scope")

    @property
    def width(self) -> Q:
        return self.hi - self.lo

    def tighten(self, kind: str, value: Q) -> Bracket:
        if kind == "lower":
            new = Bracket(max(value, self.lo), self.hi)
        elif kind == "upper":
            new = Bracket(self.lo, min(value, self.hi))
        else:
            raise ValueError("unknown bound")
        return new

    def status(self, tolerance: Q) -> str:
        if not self.width:
            return "exact"
        return "tolerance" if self.width <= tolerance else "open"


@dataclass(frozen=True)
class Problem:
    pencil: Pencil
    initial: Bracket
    tolerance: Q

    def __post_init__(self):
        p, b = self.pencil, self.initial
        if b.lo >= b.hi or rational(self.tolerance) <= 0:
            raise ValueError("expected positive initial width and tolerance")
        # A separate inertia implementation checks setup. No search answers
        # or directions from these three checks are exposed to the workers.
        if certify(p.material).inertia[2]:
            raise ValueError("nonmonotone pencil")
        if not p.certify(b.lo).inertia[2] or p.certify(b.hi).inertia[2]:
            raise ValueError("initial bracket needs a failed probe and a PSD upper")

    def context(self) -> dict:
        return {
            "version": 1,
            "A": [list(map(str, row)) for row in self.pencil.material],
            "C": [list(map(str, row)) for row in self.pencil.geometric],
            "lo": str(self.initial.lo), "hi": str(self.initial.hi),
            "tolerance": str(self.tolerance),
        }


def event(problem: str, role: str, seq: int, tick: int, parents: list[str],
          kind: str, **data) -> dict:
    record = dict(problem=problem, role=role, seq=seq, tick=tick, parents=parents,
                  kind=kind, data=data)
    return dict(record, id=digest(record))


def _scalar(value) -> Q:
    if not isinstance(value, str) or not re.fullmatch(r"-?[0-9]+(/[1-9][0-9]*)?", value):
        raise ValueError("expected an exact rational string")
    q = Q(value)
    if str(q) != value:
        raise ValueError("expected a reduced rational")
    return q


def _check(p: Pencil, kind: str, data: dict) -> Q:
    """Derive a cut or reconstruct the entire matrix, ignoring sender verdicts."""
    def vector(v):
        if not isinstance(v, list) or len(v) != len(p.material):
            raise ValueError("wrong vector dimension")
        return [_scalar(x) for x in v]

    if kind == "lower" and data.keys() == {"alpha", "vector"}:
        alpha, v = _scalar(data["alpha"]), vector(data["vector"])

        def energy(matrix):
            return sum(x * a * y for x, row in zip(v, matrix) for a, y in zip(row, v))

        slope, intercept = energy(p.material), energy(p.geometric)
        if slope > 0 and alpha * slope + intercept < 0:
            return -intercept / slope
    if kind == "upper" and data.keys() == {"alpha", "sos"}:
        alpha, terms = _scalar(data["alpha"]), data["sos"]
        if isinstance(terms, list) and all(isinstance(t, list) and len(t) == 2 for t in terms):
            sos = [(_scalar(d), vector(v)) for d, v in terms]
            if verify_sos_exact(p.at(alpha), sos):
                return alpha
    raise ValueError("invalid pencil evidence")


class Verifier:
    """Only a checked lower/upper record can change the certified bracket."""

    def __init__(self, problem: Problem):
        self.problem = problem
        self.pin = digest(problem.context())
        self.bounds = problem.initial
        self.seen = {}

    def accept(self, record: dict) -> Q | None:
        if not isinstance(record, dict) or record.get("problem") != self.pin:
            raise ValueError("stale or missing problem")
        fields = {"problem", "role", "seq", "tick", "parents", "kind", "data", "id"}
        if (record.keys() != fields or record["role"] not in ("refuter", "prover", "verifier")
                or record["kind"] not in ("candidate", "waiting", "lower", "upper",
                                         "receipt", "terminated")
                or any(type(record[k]) is not int or record[k] < 0 for k in ("seq", "tick"))
                or not isinstance(record["parents"], list)
                or not all(isinstance(x, str) for x in record["parents"])
                or not isinstance(record["data"], dict)
                or record["id"] != digest({k: v for k, v in record.items() if k != "id"})):
            raise ValueError("malformed or damaged event")
        key = record["role"], record["seq"]
        if key in self.seen:
            if self.seen[key] != record["id"]:
                raise ValueError("conflicting sender sequence")
            return None
        kind = record["kind"]
        cut = None
        if kind in ("lower", "upper"):
            cut = _check(self.problem.pencil, kind, record["data"])
            self.bounds = self.bounds.tighten(kind, cut)
        self.seen[key] = record["id"]
        return cut


def replay(problem: Problem, lines, *, observe=None) -> Bracket:
    """Check canonical JSONL against an external pin, even in reverse order."""
    verifier = Verifier(problem)
    for line in lines:
        record = json.loads(line)
        # Also rejects duplicate object keys and noncanonical serializations.
        if encode(record) != line.removesuffix("\n"):
            raise ValueError("noncanonical event")
        cut = verifier.accept(record)
        if observe is not None:
            observe(record, cut, verifier.bounds)
    return verifier.bounds
