"""Exact column-generation pricing for union-closed local fibre LPs.

Base set {1..n} (bit i-1), L = list of member sets (bitmasks) with union {1..n}.
A FIBRE is a nonempty union-closed G in 2^[n] with G + L inside G.
  v*(L) = max over weights w >= 0, |w| = 1, of min over fibres G of sum_{A in G} w(A) / |G|.
Oracle   : minimise sum_{A in G} (w(A) - v) over ALL fibres, exactly, by branch and bound.
           Relaxation = minimum-weight closure of the implications A -> A|g (g in the span of L
           and of the sets already included), solved exactly as a bipartite max flow in integers.
Master   : exact Fraction simplex on the matrix game (weight orbits) x (retained fibres).
Retention: after each strict drop of v only the tight fibres (the solved block) are kept.
The two are independent. The oracle decides how many fibres are ever generated; retention only
decides how many of them stay in the master pool (`solve_lp(..., retain="tight" | "all")`).
int / Fraction only. No floats enter any bound. Standard library only.
"""
from fractions import Fraction as Fr
from itertools import permutations, combinations
from math import lcm, gcd
import sys


def must(cond, msg="internal check"):
    """An assert that survives python -O."""
    if not cond: raise RuntimeError("CHECK FAILED: " + msg)


class Cube:
    """Subsets of [n] as ints 0..2^n-1; families of subsets as 2^n-bit ints."""
    _c = {}
    def __new__(cls, n):
        if n not in cls._c:
            o = super().__new__(cls); N = 1 << n
            o.n, o.N, o.full = n, N, (1 << N) - 1
            o.has = [sum(1 << A for A in range(N) if A >> i & 1) for i in range(n)]
            o.no = [o.full ^ h for h in o.has]
            o.bits = [[i for i in range(n) if A >> i & 1] for A in range(N)]
            cls._c[n] = o
        return cls._c[n]
    def orw(self, M, X):
        """{g | X : g in M}"""
        for i in self.bits[X]:
            M = (M & self.has[i]) | ((M & self.no[i]) << (1 << i))
        return M
    def span(self, M):
        """union closure of the family M"""
        todo = mem(M)
        for g in todo:
            M |= self.orw(M, g)
        return M
    def freqs(self, G):
        return [(G & h).bit_count() for h in self.has]


def mem(M):
    r = []
    while M:
        b = M & -M; r.append(b.bit_length() - 1); M ^= b
    return r


def is_fibre(G, L, n):
    """Direct definition check, independent of the oracle's propagation."""
    ms = mem(G); s = set(ms)
    return bool(ms) and ms[-1] < 1 << n and all(a | b in s for a in ms for b in ms) \
        and all(a | l in s for a in ms for l in L)


def count_fibres(L, n):
    """Number of fibres by exhaustive recursion over the 2^n sets. The baseline that pricing avoids."""
    N = 1 << n; count = [0]
    def rec(m, G, mem):
        if m < 0:
            count[0] += bool(G); return
        rec(m - 1, G, mem)
        for g in mem:
            if not G >> (m | g) & 1: return
        for l in L:
            if m | l != m and not G >> (m | l) & 1: return
        rec(m - 1, G | 1 << m, mem + [m])
    rec(N - 1, 0, [])
    return count[0]


def automorphisms(L, n):
    S = set(L); out = []
    for p in permutations(range(n)):
        if {sum(1 << p[i] for i in range(n) if l >> i & 1) for l in L} == S:
            out.append(p)
    return out


def point_orbits(auts, n):
    return sorted({tuple(sorted({p[i] for p in auts})) for i in range(n)})


class Oracle:
    """min over fibres of sum val(A), val(A) = (scaled integer) w(A) - v. Exact."""
    def __init__(self, L, n):
        self.C = Cube(n); self.L, self.n = tuple(L), n
        self.auts = automorphisms(L, n); self.orbits = point_orbits(self.auts, n)
        self.sp = [tuple(sum(1 << p[i] for i in self.C.bits[A]) for A in range(1 << n)) for p in self.auts]
        self.spanL = self.C.span(sum(1 << l for l in L))
        self.nodes = 0

    def act(self, s, M):
        return sum(1 << s[a] for a in mem(M))

    def solve(self, w, v, incumbent=0, collect=False, node_cap=None, stop_at=None, record=None, sym=False):
        """Return (min value or incumbent, argmin or None). Prunes a node only when its exact
        integer relaxation is >= incumbent (collect: > 0, listing every fibre of value 0 up to
        symmetry). All weights must be constant on the point orbits (checked).
        record: a list that receives the search tree (symmetry off), see certificate()."""
        C, N = self.C, self.C.N
        must(all(len({w[i] for i in o}) == 1 for o in self.orbits))
        D = lcm(*[Fr(x).denominator for x in list(w) + [v]])
        W = [int(x * D) for x in w]; V = int(v * D)
        val = [sum(W[i] for i in C.bits[A]) - V for A in range(N)]
        neg = sum(1 << A for A in range(N) if val[A] < 0)
        self.D, self.val = D, val
        best = [incumbent, None]; self.zero = set(); self.found = []
        top = 1 << (N - 1)
        self.nodes = 0
        def total(M): return sum(val[a] for a in mem(M))
        def offer(G):
            t = total(G)
            if t < best[0]:
                best[0], best[1] = t, G; self.found.append(G)
            return t
        # stack entries: span (family of included sets, union closed), exc, flow, group
        # flow: dict cost_item -> dict profit_item -> amount
        stack = [(top, 0, {}, self.sp if record is None or sym else self.sp[:1], None)]
        while stack:
            I, exc, flow, H, slot = stack.pop()
            if record is not None:
                here = []; (record if slot is None else slot).append(here); exc0 = exc
            self.nodes += 1
            if node_cap and self.nodes > node_cap: return None, None
            K = I | self.spanL | 1            # A -> A|g for g in K
            fixed = total(I)
            free = C.full & ~I & ~exc
            # reach sets and exclusion propagation
            reach = {}; dead = 0
            for A in mem(free):
                r = C.orw(K, A)
                if r & exc: dead |= 1 << A
                else: reach[A] = r & ~I
            free &= ~dead; exc |= dead
            prof = free & neg
            # warm start
            nf = {}; sup = {A: -val[A] for A in mem(prof)}; cap = {}
            for B, d in flow.items():
                if free >> B & 1:
                    e = {A: q for A, q in d.items() if prof >> A & 1}
                    if e:
                        nf[B] = e; cap[B] = val[B] - sum(e.values())
                        for A, q in e.items(): sup[A] -= q
            # augment
            costs = free & ~neg
            slackB = sum(1 << B for B in mem(costs) if cap.get(B, val[B]) > 0)
            left = [A for A in sup if sup[A] > 0]
            S = 0; vis = 0
            for A0 in left:
                while sup[A0] > 0:
                    # BFS from A0 over nodes not already known to be saturated
                    par = {}; q = [A0]; seenP = 1 << A0; seenB = S; hit = None
                    for A in q:
                        new = reach[A] & costs & ~seenB
                        h = new & slackB
                        if h:
                            hit = (h & -h).bit_length() - 1; par[~hit] = A; break
                        seenB |= new
                        for B in mem(new):
                            par[~B] = A
                            for A2 in nf.get(B, ()):
                                if not (seenP | S) >> A2 & 1:
                                    seenP |= 1 << A2; par[A2] = B; q.append(A2)
                    if hit is None:
                        for A in q: S |= reach[A]
                        break
                    path = []; B = hit; amt = cap.get(hit, val[hit])
                    while True:
                        A = par[~B]; path.append((A, B))
                        if A == A0: break
                        B2 = par[A]; amt = min(amt, nf[B2][A]); path.append((A, ~B2)); B = B2
                    amt = min(amt, sup[A0])
                    for A, B in path:
                        if B >= 0:
                            d = nf.setdefault(B, {}); d[A] = d.get(A, 0) + amt
                        else:
                            d = nf[~B]; d[A] -= amt
                            if not d[A]: del d[A]
                    cap[hit] = cap.get(hit, val[hit]) - amt
                    if cap[hit] == 0: slackB &= ~(1 << hit)
                    sup[A0] -= amt
            lb = fixed - sum(sup.values())
            if (lb > 0) if collect else (lb >= best[0]):
                if record is not None:
                    fl = [(A, B, q) for B in nf for A, q in nf[B].items()]
                    fl += [(A, (C.orw(K, A) & exc0).bit_length() - 1, -val[A]) for A in mem(dead & neg)]
                    here += ["leaf", fl]
                continue
            if collect and not free:
                if record is not None: here += ["fibre", I]
                if lb == 0: self.zero.add(I)
                continue
            G = I | S
            # violated unions inside S
            pick, score = None, 0
            for A in mem(S):
                miss = C.orw(S, A) & ~G
                if miss:
                    sc = sum(val[b] for b in mem(miss)) + (N if val[A] < 0 else 0) + 1
                    if pick is None or sc > score: pick, score = A, sc
            if collect and pick is None:      # keep splitting until every set is decided
                pick = mem(S & neg or S or free)[0]
            offer(C.span(G))
            if stop_at is not None and best[0] <= stop_at: return best[0], best[1]
            if pick is None: continue         # relaxation optimum is a fibre: node solved exactly
            orb = 1 << pick; Hs = H
            if len(H) > 1:
                orb = 0
                for s in H: orb |= 1 << s[pick]
                Hs = [s for s in H if s[pick] == pick]
            J = C.span(I | reach[pick] | 1 << pick)
            must(not J & exc)
            ex = exc | orb if record is None else exc0 | orb
            if record is not None: here += ["split", pick, a := [], b := []]
            stack.append((I, ex, nf, H, b if record is not None else None))
            stack.append((J, exc if record is None else exc0, nf, Hs, a if record is not None else None))
        return best[0], best[1]

    def certificate(self, w, v, collect=False, sym=False):
        """Proof tree that every fibre has value >= 0. Nested tuples:
          (0, [(P, B, q), ...])  leaf: implications P -> B = P|g with multipliers q >= 0
          (1, A, t_in, t_out)    split on A in G / A not in G
          (2, G)                 (collect only) the node contains no fibre but G
        sym=False: a checker needs nothing but the definition of a fibre.
        sym=True : the second branch excludes the whole orbit of A under the automorphisms fixing
                   the path so far (some set of the orbit is in G, without loss of generality A)."""
        rec = []
        r = self.solve(w, v, collect=collect, record=rec, sym=sym)
        must(r[1] is None and r[0] == 0)
        def conv(x):
            if x[0] == "leaf": return (0, x[1])
            if x[0] == "fibre": return (2, x[1])
            return (1, x[1], conv(x[2][0]), conv(x[3][0]))
        sys.setrecursionlimit(10000)
        return conv(rec[0])

    def tight_face(self, w, v):
        """Every fibre with sum w(A) = v|G|, assuming the minimum is 0 (checked)."""
        m, _ = self.solve(w, v, collect=True)
        must(m == 0, "not a valid lower bound")
        return sorted({self.act(s, G) for G in self.zero for s in self.sp})


def solve_square(M, b):
    """Exact solution of M x = b (M nonsingular, rows of Fractions)."""
    k = len(M); T = [list(r) + [y] for r, y in zip(M, b)]
    for c in range(k):
        p = next(r for r in range(c, k) if T[r][c]); T[c], T[p] = T[p], T[c]
        d = T[c][c]; T[c] = [x / d for x in T[c]]
        for r in range(k):
            if r != c and T[r][c]:
                f = T[r][c]; T[r] = [x - f * y for x, y in zip(T[r], T[c])]
    return [r[k] for r in T]


def game(cols):
    """min t with sum(lam)=1, lam>=0, sum lam_j cols[j][i] <= t for all i. Exact primal simplex,
    Bland's rule. Returns t, optimal row weights w (sum 1, >= 0), lam as {j: value}."""
    k = len(cols[0]); m = len(cols)
    one = Fr(1); zero = Fr(0)
    def column(j):                                  # 0..m-1 lam, m..m+k-1 slack, m+k = t
        if j < m: return [Fr(x) for x in cols[j]] + [one]
        if j < m + k: return [one if i == j - m else zero for i in range(k)] + [zero]
        return [-one] * k + [zero]
    r = max(range(k), key=lambda i: cols[0][i])
    basis = [0, m + k] + [m + i for i in range(k) if i != r]
    rhs = [zero] * k + [one]
    while True:
        B = [column(j) for j in basis]              # rows here are columns of the basis matrix
        x = solve_square([list(c) for c in zip(*B)], rhs)
        y = solve_square(B, [one if j == m + k else zero for j in basis])
        ent = None
        for j in range(m + k):
            if j not in basis and -sum(a * b for a, b in zip(y, column(j))) < 0: ent = j; break
        if ent is None:
            w = [-y[i] for i in range(k)]
            must(min(w) >= 0 and sum(w) == 1)
            t = x[basis.index(m + k)]
            must(all(sum(a * b for a, b in zip(w, c)) >= t for c in cols))
            return t, w, {j: q for j, q in zip(basis, x) if j < m and q}
        d = solve_square([list(c) for c in zip(*B)], column(ent))
        # t is free: it never leaves the basis (its value is positive, frequencies are >= 0)
        rat = [(x[i] / d[i], basis[i], i) for i in range(k + 1) if d[i] > 0 and basis[i] != m + k]
        basis[min(rat)[2]] = ent


def solve_lp(L, n, retain="tight", log=None):
    """Column generation. Returns the exact value, weights, optimal dual and statistics.
    retain="tight" keeps only tight fibres after a strict drop of v, retain="all" keeps every
    generated fibre. Both give the same value, generated fibres and oracle nodes."""
    must(retain in ("tight", "all"), "retain is tight or all")
    O = Oracle(L, n); C = O.C; orb = O.orbits
    def col(G):
        f = C.freqs(G); g = G.bit_count()
        return [Fr(sum(f[i] for i in o), g * len(o)) for o in orb]
    pool = [C.full]                                 # the full cube: every frequency is 1/2
    gen = {C.full}; rounds = nodes = maxpool = 0; last = None
    while True:
        v, wo, lam = game([col(G) for G in pool])
        w = [None] * n
        for o, x in zip(orb, wo):
            for i in o: w[i] = x / len(o)
        if last is not None and v < last and retain == "tight":
            # solved-block retention: tight fibres stay, slack ones go. v strictly fell, so no cycling
            sup = [pool[j] for j in lam]
            pool = [G for G in pool if sum(a * b for a, b in zip(w, C.freqs(G))) == v * G.bit_count()]
            lam = {pool.index(G): q for G, q in zip(sup, lam.values())}
        last = v; maxpool = max(maxpool, len(pool))
        mn, G = O.solve(w, v); rounds += 1; nodes += O.nodes
        if log: log("  round %d v=%s violation=%s nodes=%d pool=%d" % (rounds, v, Fr(mn, O.D), O.nodes, len(pool)))
        if G is None: break
        must(G not in gen and is_fibre(G, L, n))
        gen.add(G); pool.append(G)
    return dict(L=tuple(L), n=n, v=v, w=w, dual={pool[j]: q for j, q in lam.items()}, orbits=orb,
                generated=len(gen), rounds=rounds, nodes=nodes, final_nodes=O.nodes, maxpool=maxpool, oracle=O)


def period(res):
    """Integer multiplicities c(G) of fibres with every base frequency <= v * total (balanced up to
    symmetry): the recipe for F_m. Returns [(G, copies)], total."""
    O = res["oracle"]; r = {}
    for G, q in res["dual"].items():
        im = sorted({O.act(s, G) for s in O.sp})
        for H in im: r[H] = r.get(H, 0) + q / (G.bit_count() * len(im))
    D = lcm(*[x.denominator for x in r.values()]); g = gcd(*[int(x * D) for x in r.values()])
    P = [(G, int(x * D) // g) for G, x in sorted(r.items())]
    return P, sum(G.bit_count() * c for G, c in P)


def build_family(L, n, P, m):
    """F_m: exterior U with q = m * (number of fibres in the period) points; fibre P_j over U - {j};
    the full cube over U; the span of L and the empty set over the empty trace. As a set of ints."""
    seq = [G for G, c in P for _ in range(c)] * m; q = len(seq); U = (1 << q) - 1
    C = Cube(n); F = {A | U << n for A in range(1 << n)}
    for j, G in enumerate(seq): F |= {A | (U ^ 1 << j) << n for A in mem(G)}
    return F | set(mem(C.span(sum(1 << l for l in L) | 1)))


def strictness(res, tight=None):
    """True if no family can attain equality: for each tight W taken as the fibre over the full
    exterior, the tight fibres G with G + W inside W have restricted game value > v."""
    O = res["oracle"]; C = O.C; v = res["v"]
    T = O.tight_face(res["w"], v) if tight is None else tight
    seen = set(); worst = None
    for W in T:
        if W in seen: continue
        seen |= {O.act(s, W) for s in O.sp}
        sub = [G for G in T if all(C.orw(W, A) & ~W == 0 for A in mem(G))]
        t = game([[Fr(f, G.bit_count()) for f in C.freqs(G)] for G in sub])[0]
        worst = t if worst is None else min(worst, t)
        if t <= v: return False, T, worst
    return True, T, worst


def canon(L, n):
    return min(tuple(sorted(sum(1 << p[i] for i in range(n) if l >> i & 1) for l in L)) for p in permutations(range(n)))


def all_systems(k, r=3):
    """Every system of k distinct r-sets up to isomorphism, with its union as ground set."""
    cur = {((1 << r) - 1,)}
    for _ in range(k - 1):
        nxt = {}
        for L in cur:
            u = 0
            for l in L: u |= l
            n = u.bit_length()
            for new in range(r + 1):
                fresh = ((1 << new) - 1) << n
                for c in combinations(range(n), r - new):
                    X = fresh | sum(1 << i for i in c)
                    if X not in L: nxt[invariant(L + (X,))] = L + (X,)
        cur = {tuple(sorted(L)) for L in nxt.values()}
    return sorted(cur, key=lambda L: (max(L).bit_length(), L))


def invariant(L):
    """Complete isomorphism invariant: sizes of all Venn regions, minimised over member order."""
    n = max(L).bit_length(); best = None
    for p in permutations(range(len(L))):
        t = tuple(sorted(sum(1 << j for j, k in enumerate(p) if L[k] >> i & 1) for i in range(n)))
        if best is None or t < best: best = t
    return best


def show(L):
    return "{" + ",".join("".join(str(i + 1) for i in range(12) if l >> i & 1) for l in L) + "}"


def parse(text):
    return [sum(1 << int(c) - 1 for c in s) for s in text.split(",")]
