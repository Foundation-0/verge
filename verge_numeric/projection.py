"""Numerical search for a candidate rational Gram lift."""

from fractions import Fraction as Q
from itertools import product

from verge.gram import Gram, _groups


def _project(origin, n, blocks, degree, epsilon, scale):
    """Alternate a clipped eigendecomposition with affine coefficient projection."""
    import numpy as np

    groups = _groups(origin, degree, n)
    size = n * (degree + 1)**len(origin)
    # Each entry belongs to exactly one sum. Correct its residual uniformly.
    ids = np.empty((size, size), dtype=int)
    targets = []
    for r, pairs in groups.items():
        labels = len(targets) + np.arange(n*n).reshape(n, n)
        for p, q in pairs:
            ids[p:p+n, q:q+n] = labels
        for i, j in product(range(n), repeat=2):
            value = blocks[r][i][j] if r in blocks else Q(0)
            targets.append(value - epsilon if r == origin and i == j else value)
    index = ids.ravel()
    counts = np.bincount(index)
    goal = np.asarray([float(x / scale) for x in targets])
    matrix = (goal / counts)[ids]
    for step in range(480):
        values, vectors = np.linalg.eigh(matrix)
        if values[0] > 0:
            # Round first, then enforce every sum in Q, including implicit zeros.
            grid = 1 << 40
            rounded = [scale * Q(round(float(x)*grid), grid) for x in matrix.ravel()]
            residual = targets.copy()
            for i, x in zip(index, rounded):
                residual[i] -= x
            shift = [x/int(count) for x, count in zip(residual, counts)]
            exact = [x + shift[i] for i, x in zip(index, rounded)]
            return Gram(degree, epsilon, tuple(tuple(exact[i:i+size])
                                               for i in range(0, len(exact), size)))
        floor = 2**(-6 - 4*(step//80))
        matrix = (vectors * np.maximum(values, floor)) @ vectors.T
        sums = np.bincount(index, weights=matrix.ravel())
        matrix += ((goal - sums) / counts)[ids]
        matrix = (matrix + matrix.T)/2
    return None
