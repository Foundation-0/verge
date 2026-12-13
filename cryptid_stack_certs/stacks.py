"""Two head-first stacks. Each sweep replaces 1^n above a marker on one
side by 1^m above the opposite marker and reverses the scan direction.
The finite control and active length suffice to predict the next sweep.
"""

from itertools import groupby
from typing import NamedTuple

Stack = tuple[tuple[str, int], ...]
MARKER = (("#", 1),)


class Config(NamedTuple):
    state: tuple[int, bool]  # control (0 halts), reading from the right
    left: Stack
    right: Stack


class Branch(NamedTuple):
    dst: int
    block: int  # ones written for each non-final block of width D
    last: int   # ones written for the final 1..D symbols


class Sweep(NamedTuple):
    zero: tuple[int, int]
    branches: tuple[Branch, ...]  # indexed by n % D


class Rule(NamedTuple):
    dst: int
    a: int
    b: int


class State(NamedTuple):
    zero: tuple[int, int]
    rules: tuple[Rule, ...]


def _natural(n: int) -> bool:
    return type(n) is int and n >= 0


def lower(machine: tuple[Sweep, ...]) -> tuple[State, ...]:
    """For n = D*t + size with 1 <= size <= D, output = block*t + last."""
    if not machine:
        raise ValueError("empty machine")
    states = []
    for sweep in machine:
        width = len(sweep.branches)
        dst, count = sweep.zero
        if not width or not _natural(dst) or dst > len(machine) or not _natural(count):
            raise ValueError("invalid width or zero edge")
        rules = []
        for residue, branch in enumerate(sweep.branches):
            dst, block, last = branch
            if not all(map(_natural, branch)) or dst > len(machine):
                raise ValueError("invalid block rewrite")
            size = residue or width  # a positive multiple ends in a full block
            rules.append(Rule(dst, block, width * last - size * block))
        states.append(State(sweep.zero, tuple(rules)))
    return tuple(states)


def _arrange(q: int, right: bool, source: Stack, target: Stack) -> Config:
    left_stack, right_stack = (target, source) if right else (source, target)
    return Config((q, right), left_stack, right_stack)


def _push(n: int, tail: Stack) -> Stack:
    return (("1", n),) + tail if n else tail


def encode(q: int, n: int, from_right: bool = False) -> Config:
    if not _natural(q) or not _natural(n) or type(from_right) is not bool:
        raise ValueError("invalid configuration")
    return _arrange(q, from_right, _push(n, MARKER), MARKER)


def _sides(c: Config) -> tuple[Stack, Stack]:
    return (c.right, c.left) if c.state[1] else (c.left, c.right)


def project(c: Config) -> tuple[int, int]:
    q, right = c.state
    if not _natural(q) or type(right) is not bool:
        raise ValueError("invalid control")
    source, target = _sides(c)
    for stack in (source, target):
        previous = None
        for symbol, length in stack:
            if (not isinstance(symbol, str) or not symbol or symbol == previous
                    or not _natural(length) or not length):
                raise ValueError("invalid run")
            previous = symbol
    n = source[0][1] if source and source[0][0] == "1" else 0
    top = int(n > 0)
    if source[top:top + 1] != MARKER or target[:1] != MARKER:
        raise ValueError("missing marker or occupied output")
    return q, n


def macro(machine: tuple[Sweep, ...], c: Config) -> Config:
    """Bulk reduction after lower validates the machine. Never expand a run."""
    q, n = project(c)
    if not 1 <= q <= len(machine):
        raise ValueError("no sweep from this control")
    source, target = _sides(c)
    sweep = machine[q - 1]
    if n:
        width = len(sweep.branches)
        dst, block, last = sweep.branches[n % width]
        out = ((n - 1) // width) * block + last
        source = source[1:]
    else:
        dst, out = sweep.zero
    return _arrange(dst, not c.state[1], _push(out, target), source)


def blocks(machine: tuple[Sweep, ...], c: Config) -> Config:
    """Reference reduction for small inputs. Expand the two stacks, top at end."""
    q, n = project(c)
    if not 1 <= q <= len(machine):
        raise ValueError("no sweep from this control")
    source, target = ([s for s, count in reversed(stack) for _ in range(count)]
                      for stack in _sides(c))
    sweep = machine[q - 1]
    if source[-1] == "#":
        dst, last = sweep.zero
    else:
        width = len(sweep.branches)
        dst, block, last = sweep.branches[n % width]
        while source[-width - 1:] == ["1"] * (width + 1):
            del source[-width:]
            target.extend(["1"] * block)
        while source[-1] == "1":
            source.pop()
    target.extend(["1"] * last)

    def pack(stack: list[str]) -> Stack:
        return tuple((s, len(list(run))) for s, run in groupby(reversed(stack)))

    return _arrange(dst, not c.state[1], pack(target), pack(source))


# Halve to zero, reset the other phase to seven, then count down to zero.
HALVE_RESET = (
    Sweep((2, 7), (Branch(1, 1, 1), Branch(1, 1, 0))),
    Sweep((0, 0), (Branch(2, 1, 0),)),
)


def self_check() -> None:
    varied = (Sweep((1, 2), (Branch(1, 3, 1), Branch(0, 0, 2), Branch(1, 2, 0))),)
    for machine in (HALVE_RESET, varied):
        for q, state in enumerate(lower(machine), 1):
            for right in (False, True):
                for n in (*range(65), 2**521, 2**521 + 1):
                    src = _push(n, MARKER + (("A", 3), ("1", 2)))
                    c = _arrange(q, right, src, MARKER + (("B", 5),))
                    result = macro(machine, c)
                    if n <= 64 and result != blocks(machine, c):
                        raise ValueError("block replay differs from bulk reduction")
                    dst, out = state.zero
                    if n:
                        d = len(state.rules)
                        dst, a, b = state.rules[n % d]
                        out, remainder = divmod(a * n + b, d)
                        if remainder:
                            raise ValueError("inexact quotient")
                    active, empty = _sides(result)
                    if (empty != MARKER + (("A", 3), ("1", 2))
                            or active[int(out > 0):] != MARKER + (("B", 5),)):
                        raise ValueError("sweep changed the protected tails")
                    if project(result) != (dst, out) or result.state[1] == right:
                        raise ValueError("lowered rule disagrees with sweep")
