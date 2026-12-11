"""Exact rational helpers (zero floats, zero bare asserts)."""

from __future__ import annotations

from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def frac_str(q: Fraction) -> str:
    q = Fraction(q)
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def frac_bits(q: Fraction) -> int:
    q = Fraction(q)
    return q.numerator.bit_length() + q.denominator.bit_length()
