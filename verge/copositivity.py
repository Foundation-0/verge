"""Exact copositivity adapter for the Verge search and firewall primitives.

For integer directions x_i and a graph G with clique number <= omega put
    K_ij = <x_i,x_j>^2,  K+_ij = max(<x_i,x_j>,0)^2,  M = (1-1/omega) K - A_G o K+.
A vector p >= 0 with p^T M p < 0 is an exact violation of the weighted rank-l spectral
Turan inequality. Search state never reaches the certificate: `verify_independent`
rebuilds everything from the payload, and `verify_terminal` is the only exit.

This module imports the live Verge modules (`verge.meta_firewall`, `verge.meta_search`).
Gate 0, the per-goal DI-1 check and the live M9 binding are therefore the real ones.
"""
from fractions import Fraction
from itertools import combinations, product

from verge import meta_firewall as FW

RULE = "EXACT_COPOSITIVE_WITNESS"


def has_clique(adj, k):
    n = len(adj)

    def go(cand, need):
        if need == 0:
            return True
        while cand:
            v = cand.bit_length() - 1
            cand &= ~(1 << v)
            if go(cand & adj[v], need - 1):
                return True
        return False

    return go((1 << n) - 1, k)


def valid_graph(adj):
    n = len(adj)
    return all(type(a) is int and 0 <= a < 1 << n and not a >> i & 1 for i, a in enumerate(adj)) and all(
        (adj[i] >> j & 1) == (adj[j] >> i & 1) for i in range(n) for j in range(i)
    )


def gram(X):
    return [[sum(a * b for a, b in zip(u, v)) for v in X] for u in X]


def matrices(adj, X, omega):
    """Integer matrices (K, A o K+, omega*M)."""
    G, R = gram(X), range(len(adj))
    K = [[G[i][j] ** 2 for j in R] for i in R]
    P = [[K[i][j] if adj[i] >> j & 1 and G[i][j] > 0 else 0 for j in R] for i in R]
    return K, P, [[(omega - 1) * K[i][j] - omega * P[i][j] for j in R] for i in R]


def form(M, p):
    s = [i for i, v in enumerate(p) if v]
    return sum(p[i] * p[j] * M[i][j] for i in s for j in s)


class CopositivityProblem:
    """Finite layer or product of nonnegative integer weights p against one (X, G, omega)."""

    def __init__(self, adj, X, omega, layer=None, levels=None):
        self.adj, self.X, self.omega = list(adj), [list(x) for x in X], omega
        self.K, self.P, self.M = matrices(adj, X, omega)
        self.layer = layer
        if levels is not None:
            self.q = (levels,) * len(adj)
        self.size = len(layer) if layer is not None else levels ** len(adj)

    def weights(self, x):
        return tuple(self.layer[x]) if type(x) is int else tuple(x)

    def evaluate(self, x):
        p = self.weights(x)
        d = form(self.K, p)
        if d == 0:
            return FW.OracleFeedback(10**9 + 1)
        v = form(self.M, p)
        return FW.OracleFeedback(0 if v < 0 else 1 + 10**9 * v // (self.omega * d))

    def certificate(self, x):
        p = self.weights(x)
        return [{"rule": RULE, "omega": self.omega, "adj": list(self.adj), "X": [list(r) for r in self.X],
                 "p": list(p), "num": form(self.P, p), "den": form(self.K, p)}]

    @staticmethod
    def verify_independent(payload):
        (s,) = payload["steps"]
        adj, X, p, w = s["adj"], s["X"], s["p"], s["omega"]
        n = len(adj)
        if type(w) is not int or w < 2 or not n == len(X) == len(p) or len({len(x) for x in X}) != 1:
            return False
        if len(X[0]) > max(w, 3) or not valid_graph(adj) or has_clique(adj, w + 1):
            return False
        if any(type(v) is not int or v < 0 for v in p) or any(type(c) is not int for x in X for c in x):
            return False
        N = D = 0
        for i, j in product(range(n), repeat=2):
            g = sum(a * b for a, b in zip(X[i], X[j]))
            t = p[i] * p[j] * g * g
            D += t
            if g > 0 and adj[i] >> j & 1:
                N += t
        return (N, D) == (s["num"], s["den"]) and w * N > (w - 1) * D


def manifest(name, kind, budget, key=None, K=None, seed=0, goal=None, live_m9=False):
    """Manifest for one problem. `goal` defaults to a local name; pass a Lean goal and live_m9=True to
    bind the run to the live M9 audit."""
    spec = None if key is None else FW.OrbitKeySpec(key, True, K)
    return FW.SearchManifest(name, kind, budget, seed, frozenset({RULE}), goal or "violate_" + name, spec,
                             require_live_m9=live_m9)


def twin_classes(prob):
    """Classes of indices whose transpositions are exact automorphisms of M."""
    n, M, classes = len(prob.adj), prob.M, []
    for i in range(n):
        for c in classes:
            j = c[0]
            if M[i][i] == M[j][j] and all(M[i][k] == M[j][k] for k in range(n) if k not in (i, j)):
                c.append(i)
                break
        else:
            classes.append([i])
    return classes


# omega = 3, ten vertices; omega = 4, fourteen vertices (seven doubled directions in Z^3)
W3 = ([124, 908, 619, 407, 489, 917, 917, 634, 634, 486],
      [[-1, 5, 6], [1, -4, 7], [-3, 1, 8], [-2, -1, 8], [5, 6, 3], [8, -1, 2], [2, 7, 4], [7, 4, 2], [5, -5, 5],
       [7, -4, 4]])
W4 = ([15934, 11645, 8139, 13287, 14275, 8139, 15550, 12156, 15550, 11453, 5111, 13287, 11645, 7131],
      [[5, 1, -2], [5, 3, 1], [2, -1, 5], [4, -3, -3], [5, 3, 1], [3, -5, 0], [2, -4, 3], [3, -5, 0], [4, 2, 4],
       [4, -3, -3], [4, 2, 4], [2, -4, 3], [2, -1, 5], [5, 1, -2]])


def ratio_of(receipt):
    s = receipt.payload["steps"][0]
    return Fraction(s["num"], s["den"])
