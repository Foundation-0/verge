"""Compile and check exact ray covers and finite halting witnesses."""

from fractions import Fraction
from typing import NamedTuple

if __package__:
    from .stacks import State
else:
    from stacks import State

Program = tuple[State, ...]
Point = tuple[int, int]
CLOSED, RANKED, TRACE = 1, 2, 3


class Ray(NamedTuple):
    state: int
    base: int
    stride: int = 1
    first: int = 0
    first_step: int = 0
    second: int = 0
    second_step: int = 0


class Edge(NamedTuple):
    target: int  # zero-based ray index, or -1 at a halt
    base: int
    stride: int


class Cover(NamedTuple):
    mode: int
    rays: tuple[Ray, ...]
    edges: tuple[Edge, ...]


class Trace(NamedTuple):
    points: tuple[Point, ...]


def _naturals(values):
    return all(type(v) is int and v >= 0 for v in values)


def _validate(program, start):
    def point(p):
        return len(p) == 2 and _naturals(p) and p[0] <= len(program)

    if not program or not point(start):
        raise ValueError("invalid machine or start")
    for zero, rules in program:
        d = len(rules)
        if not point(zero) or not d:
            raise ValueError("missing zero or positive branch")
        for r, (dst, a, b) in enumerate(rules):
            if not _naturals((dst, a)) or dst > len(program) or type(b) is not int:
                raise ValueError("invalid rule")
            # Subsequent positive representatives increase the quotient by a.
            y, remainder = divmod(a * (r or d) + b, d)
            if y < 0 or remainder:
                raise ValueError("rule is not total on its residue")


def step(program: Program, p: Point) -> Point:
    """One transition of a validated table."""
    q, n = p
    if not 1 <= q <= len(program) or n < 0:
        raise ValueError("no step")
    zero, rules = program[q - 1]
    if n == 0:
        return zero
    d = len(rules)
    dst, a, b = rules[n % d]
    y, rem = divmod(a * n + b, d)
    if rem or y < 0:
        raise ValueError("inexact step")
    return dst, y


def replay(program: Program, start: Point, limit: int) -> Trace:
    _validate(program, start)
    path = [start]
    for _ in range(limit):
        if path[-1][0] == 0:
            break
        path.append(step(program, path[-1]))
    if path[-1][0]:
        raise ValueError("horizon exhausted, outcome unknown")
    return Trace(tuple(path))


def _parameter(ray, q, base, stride):
    """Solve base + stride*t = ray.base + ray.stride*(u + v*t) over N."""
    if q != ray.state or base < ray.base:
        return None
    if ray.stride == 0:
        return (0, 0) if base == ray.base and stride == 0 else None
    u, rem = divmod(base - ray.base, ray.stride)
    v, extra = divmod(stride, ray.stride)
    return None if rem or extra else (u, v)


def _rank(ray, parameter):
    u, v = parameter
    return (ray.first + ray.first_step * u, ray.first_step * v,
            ray.second + ray.second_step * u, ray.second_step * v)


def _decreases(src, k, dst, j):
    # A tie of the leading components may occur just at t = 0.
    a, b, c, d = _rank(src, k)
    e, f, g, h = _rank(dst, j)
    return b >= f and (a > e or (a == e and c > g and (b > f or d >= h)))


def _validate_cover(program, start, mode, rays):
    _validate(program, start)
    if type(mode) is not int or mode not in (CLOSED, RANKED):
        raise ValueError("unknown proof kind")
    for r in rays:
        if not _naturals(r) or not 1 <= r.state <= len(program):
            raise ValueError("invalid ray")
        if mode == CLOSED and any(r[3:]):
            raise ValueError("unexpected rank")
        if not r.stride and (r.first_step or r.second_step):
            raise ValueError("ambiguous singleton rank")
    if not any(_parameter(r, *start, 0) is not None for r in rays):
        raise ValueError("start is outside the cover")


def _slices(program, rays):
    """Yield the source ray and k = u + v*t. Isolate zero before splitting."""
    for r in rays:
        if not r.stride or not r.base:
            yield r, (0, 0)
        if r.stride:
            d = len(program[r.state - 1].rules)
            for j in range(d):
                yield r, (int(r.base == 0) + j, d)


def _matches(mode, src, k, dst, q, base, stride):
    j = _parameter(dst, q, base, stride)
    return j is not None and (mode == CLOSED or _decreases(src, k, dst, j))


def compile_cover(program: Program, start: Point, rays: tuple[Ray, ...],
                  *, ranked: bool = False) -> Cover:
    """Choose an image ray for each guard from user-supplied ray/rank templates."""
    mode = RANKED if ranked else CLOSED
    _validate_cover(program, start, mode, rays)
    edges = []
    for src, k in _slices(program, rays):
        # Both points select the same rule, so the difference is the exact slope.
        n = src.base + src.stride * k[0]
        q, base = step(program, (src.state, n))
        _, following = step(program, (src.state, n + src.stride * k[1]))
        stride = following - base
        if q == 0 and ranked:
            target = -1
        else:
            target = next((i for i, r in enumerate(rays)
                           if _matches(mode, src, k, r, q, base, stride)), None)
            if target is None:
                raise ValueError(f"unproved slice of state {src.state} at k={k}")
        edges.append(Edge(target, base, stride))
    return Cover(mode, rays, tuple(edges))


def _check_cover(program, start, proof):
    mode, rays, edges = proof
    _validate_cover(program, start, mode, rays)
    for (src, k), edge in zip(_slices(program, rays), edges, strict=True):
        if not all(type(v) is int for v in edge):
            return False
        target, base, stride = edge
        zero, rules = program[src.state - 1]
        n = src.base + src.stride * k[0]
        if n == 0:
            q, y = zero
            if (base, stride) != (y, 0):
                return False
        else:
            d = len(rules)
            q, a, b = rules[n % d]
            # Recheck the rational affine identity coefficient by coefficient.
            if (Fraction(a * n + b, d) != base or
                    Fraction(a * src.stride * k[1], d) != stride):
                return False
        if q == 0:
            if mode != RANKED or target != -1:
                return False
        elif not 0 <= target < len(rays) or not _matches(
                mode, src, k, rays[target], q, base, stride):
            return False
    return True


def verify(program: Program, start: Point, proof: Cover | Trace) -> bool:
    """The caller fixes the table and start independently of the proof."""
    try:
        if isinstance(proof, Trace):
            _validate(program, start)
            path = proof.points
            if not path or path[0] != start or path[-1][0] != 0:
                return False
            prev = None
            for p in path:
                if not _naturals(p) or (prev is not None and step(program, prev) != p):
                    return False
                prev = p
            return True
        return isinstance(proof, Cover) and _check_cover(program, start, proof)
    except (AttributeError, IndexError, TypeError, ValueError):
        return False


def words(program: Program, start: Point, proof: Cover | Trace) -> list[int]:
    """Serialise a case for independent C verification, including invalid proofs."""
    data = [TRACE if isinstance(proof, Trace) else proof.mode, len(program), *start]
    for zero, rules in program:
        data.extend((*zero, len(rules)))
        for rule in rules:
            data.extend(rule)
    if isinstance(proof, Trace):
        data.append(len(proof.points))
        for p in proof.points:
            data.extend(p)
    else:
        data.append(len(proof.rays))
        for row in (*proof.rays, *proof.edges):
            data.extend(row)
    return data
