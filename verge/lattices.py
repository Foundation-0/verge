"""Rational pin-jointed motifs for the finite-period prestress study.

Each has one internal mechanism with fixed periods. In the triangulated
frames a tensioned chord has a midpoint hinge, free to move transversely
to first order. Kagome and the re-entrant cell have native mechanisms.
"""

from fractions import Fraction as Q
from typing import Iterator

from verge.periodic import Bar, Cell


def kagome(h: Q, c: Q) -> Cell:
    """Affine Kagome with compressed horizontal bars and two tensile families."""
    return Cell(
        ((0, 0), (2, 0), (1, h)), ((4, 0), (2, 2 * h)),
        (
            Bar(0, 1, (0, 0), -c), Bar(0, 1, (-1, 0), -c),
            Bar(0, 2, (0, 0), 1), Bar(0, 2, (0, -1), 1),
            Bar(1, 2, (0, 0), 1), Bar(1, 2, (1, -1), 1),
        ),
    )


def triangular(h: Q, c: Q) -> Cell:
    """Triangular net of rise h, compressed along one oblique direction."""
    return Cell(
        ((0, 0), (1, 0)), ((2, 0), (1, h)),
        (
            Bar(0, 1, (0, 0), 1), Bar(0, 1, (-1, 0), 1),
            Bar(0, 0, (0, 1), -c), Bar(0, 0, (1, -1), 0),
        ),
    )


def warren(h: Q, c: Q) -> Cell:
    """Mirrored rows of Warren trusses sharing alternate upper and lower chords."""
    return Cell(
        ((0, 0), (1, h), (1, 0)), ((2, 0), (0, 2 * h)),
        (
            Bar(0, 2, (0, 0), 1), Bar(0, 2, (-1, 0), 1),
            Bar(1, 1, (1, 0), -c),
            *(Bar(0, 1, (a, b), Q(1, 4)) for a in (0, -1) for b in (0, -1)),
        ),
    )


def square_diagonal(h: Q, c: Q) -> Cell:
    """Square frame with unjoined crossing braces, one tensioned by h/10."""
    return Cell(
        ((0, 0), (0, 1)), ((2, 0), (0, 2)),
        (
            Bar(0, 1, (0, 0), 1), Bar(0, 1, (0, -1), 1),
            Bar(0, 0, (1, 0), -c),
            Bar(0, 0, (1, -1), h * Q(1, 10)), Bar(0, 0, (1, 1), 0),
        ),
    )


def reentrant(h: Q, c: Q) -> Cell:
    """Re-entrant honeycomb with vertical ties across the gaps between posts."""
    r = Q(1, 2)
    tie = Q(3, 4)
    # At a lower joint both inclined ribs point up. Their vertical forces
    # and the post force balance the downward pull across the gap.
    post = (tie * (h - 2 * r) - 2 * r * c) / h
    return Cell(
        ((0, 0), (0, h), (1, r - h), (1, r)), ((2, 0), (0, 2 * (h - r))),
        (
            Bar(0, 1, (0, 0), post), Bar(2, 3, (0, 0), post),
            Bar(0, 1, (0, -1), tie), Bar(2, 3, (0, -1), tie),
            Bar(0, 3, (0, 0), c), Bar(0, 3, (-1, 0), c),
            Bar(1, 2, (0, 1), c), Bar(1, 2, (-1, 1), c),
        ),
    )


def study_cases() -> Iterator[tuple[str, int, Cell, Q]]:
    """Cross ten shape or brace settings with ten stress levels per motif.

    The stiffness schedule visits all ten values in every row and column.
    """
    for build in (kagome, triangular, warren, square_diagonal, reentrant):
        for sample in range(100):
            i, j = divmod(sample, 10)
            h, c = Q(30 + i, 20), Q(j + 1, 7)
            k = Q(3 + (i + 3 * j) % 10, 13)
            yield build.__name__, sample, build(h, c), k
