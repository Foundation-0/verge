"""Independent dense evaluation in radians, including the cut at +/-pi."""

import numpy as np

from verge.exact import require


def check_dense(blocks, chart, center, half, matrix, delta):
    grid = np.linspace(-1, 1, 101)
    u, v = np.meshgrid(grid, grid)
    x = np.pi/2 + 2*np.arctan(float(center[0])+u*float(half[0]))
    y = chart*np.pi + 2*np.arctan(float(center[1])+v*float(half[1]))
    values = sum(np.exp(1j*(i*x+j*y))[..., None, None]*np.array(block, float)
                 for (i, j), block in blocks.items())
    exact = np.array(matrix, float)
    difference = values - (exact[:2, :2] + 1j*exact[2:, :2])
    require(np.max(np.abs(np.linalg.eigvalsh(difference))) <= float(delta), "dense bound")
